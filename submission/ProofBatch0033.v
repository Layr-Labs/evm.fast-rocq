From Candidate Require Import ProofBatch0026 ProofBatch0030 ProofBatch0004 ProofBatch0000 ProofBatch0003 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0011 ProofBatch0022 ProofBatch0014 ProofBatch0009 ProofBatch0028 ProofBatch0007 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0016 ProofBatch0018 ProofBatch0031 ProofBatch0021 ProofBatch0015 ProofBatch0013 ProofBatch0019 ProofBatch0024 ProofBatch0012 ProofBatch0032 ProofBatch0025.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz420.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Definition absorb_lane rhs:prog 64:=Seq(panLang.Store(Op Add[local_arg "stp";local_arg "i"])(Op Xor rhs))
(Assign Local(strlit "i")(increment(strlit "i")(n2w 8))).
Definition lane_operands (p:prog 64):=match p with Seq(panLang.Store _(Op Xor rhs))_=>rhs|_=>[] end.
Example absorb_writes_checked:aligned_step=absorb_lane(lane_operands aligned_step) /\unaligned_step=absorb_lane(lane_operands unaligned_step).
Proof. split;reflexivity. Qed.
Lemma absorb_lane_effect {F} rhs (s t:state 64 F) base i:
has_word s(strlit "stp")base ->has_word s(strlit "i")i ->
evaluate(absorb_lane rhs,s)=(None,t) ->has_word t(strlit "stp")base /\
has_word t(strlit "i")(i+n2w 8)%w /\forall a,a<>(base+i)%w ->memory t a=memory s a.
Proof.
intros B I E;destruct(seq_done _ _ _ _ E) as (u & W & Next).
destruct(stored_value _ _ _ _ W) as (v & V);destruct(op_returns_word _ _ _ _ V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (indexed_pointer s "stp" base i B I) V W) as (_ & _ & Clean).
pose proof(proj1(store_keeps_bindings _ _ _ _ W)) as Lu.
assert(Iu:has_word u(strlit "i")i) by (unfold has_word;rewrite Lu;exact I).
destruct(assignment_state _ _ _ _ Next) as (x & A & ->);rewrite(increment_eval _ _ _ _ Iu) in A;injection A as <-.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lu;auto.
Qed.
Lemma absorb_loop_frame {F} rhs fuel:forall i (s t:state 64 F) base,
(i+fuel=17)%nat ->has_word s(strlit "stp")base ->has_word s(strlit "i")(n2w(8*N.of_nat i)) ->
evaluate(While absorb_guard(absorb_lane rhs),s)=(None,t) ->
has_word t(strlit "stp")base /\writes_within(keccak_lanes base)(memory s)(memory t).
Proof.
induction fuel as [|fuel IH];intros i s t base Count B I E.
- assert(i=17%nat) by lia;subst i;rewrite evaluate_eqn in E;cbn [evaluate_body absorb_guard eval local_arg] in E;rewrite I in E.
change((@None(result 64),s)=(None,t)) in E;injection E as <-;split;[exact B|intros a _;reflexivity].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s absorb_guard) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[|injection E as <-;split;[exact B|intros a _;reflexivity]].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(absorb_lane rhs,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_code_sound (absorb_lane rhs) eq_refl (dec_clock s) u _ Body) as Flow;destruct r;contradiction || discriminate E. }
destruct(absorb_lane_effect rhs (dec_clock s) u base _ B I Body) as (Bu & Iu & Clean).
rewrite word_add_n2w in Iu;replace(8*N.of_nat i+8) with (8*N.of_nat(S i)) in Iu by (rewrite Nat2N.inj_succ;lia).
destruct(IH (S i) u t base ltac:(lia) Bu Iu E) as (Bt & Later).
split;[exact Bt|intros a Out;rewrite(Later a Out);apply Clean;intro Eq;apply Out].
exists(8*N.of_nat i);split;[unfold keccak_lane_offsets;apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia]|exact Eq].
Qed.

Import Qz343 Qzc7.
Theorem absorb_block_frame {F} (s t:state 64 F) base ret:
code s=guest_table ->has_word s(strlit "stp")base ->evaluate(absorb,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame D Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
set(branch:=If absorb_test (While absorb_guard aligned_step)(While absorb_guard unaligned_step)).
change(evaluate(Seq branch absorb_end,entry)=(Some(panSem.Return ret),last)) in Body.
destruct(seq_return_after branch absorb_end entry last ret (fun a b rv R=>ordinary_or_raise_sound branch eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(P:has_word entry(strlit "stp")base) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:has_word u(strlit "stp")base /\writes_within(keccak_lanes base)(memory entry)(memory u)).
{ unfold branch in Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;destruct(eval entry absorb_test) as [[[w]| |]|];try discriminate Loop.
destruct(negb _) in Loop;[rewrite(proj1 absorb_writes_checked) in Loop|rewrite(proj2 absorb_writes_checked) in Loop];
exact(absorb_loop_frame _ 17 0 entry u base eq_refl P I Loop). }
destruct A as (Pu & W).
destruct(call_then_return _ _ _ _ _ _ Tail) as (args & pc & ls & sh & val & mid & Args & L & Perm & End).
cbn [extra.OPT_MMAP eval] in Args;rewrite Pu in Args;injection Args as <-.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop) C).
assert(Fn:FLOOKUP guest_table(strlit "keccak_f1600")=Some([(strlit "stp",One)],(function_body guestFn_keccak_f1600,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
eapply(permutation_frame (set_locals (FEMPTY |++ [(strlit "stp",ValWord base)])(dec_clock u)) mid base val);[unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Perm|exact D|].
exact(heap_frame frame _ _ _ W D Own).
Qed.
End Qz420.

Module Qz421.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Lemma sponge_call_frame {F} (s t:state 64 F) e1 e2 base:
code s=guest_table ->eval s e1=Some(ValWord base) ->
evaluate(discard "keccak_absorb_block"[e1;e2],s)=(None,t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C B E frame Sep Own;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in A;rewrite B in A;destruct(eval s e2) as [blk|];[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak_absorb_block")=Some([(strlit "stp",One);(strlit "blk",One)],(absorb,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>refine(absorb_block_frame st mid base rv C _ Run frame Sep Own) end.
Unshelve. unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma sponge_guard {F} (s:state 64 F) n i:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n+136<dimword 64 ->
eval s (fst(fst hash_parts))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower (local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if i+136<=?n then n2w 1 else n2w 0))).
cbn [eval];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w;cbn [word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n (i+136)),(N.leb_spec (i+136)n);try lia;reflexivity.
Qed.

Theorem complete_sponge_blocks {F} (s t:state 64 F) base n i:
code s=guest_table ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "stp")base ->i<=n ->n+136<dimword 64 ->evaluate(full_block_loop,s)=(None,t) ->
exists blocks,let end_:=i+136*blocks in
has_word t(strlit "i")(n2w end_) /\end_<=n /\n-end_<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(n-i) as remaining eqn:Rank;revert s t i Rank.
induction remaining as [remaining IH] using (well_founded_induction N.lt_wf_0).
intros s t i -> C Nw I B Le Fit E;unfold full_block_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(sponge_guard s n i Nw I Le Fit) in E;destruct(N.leb_spec(i+136)n) as [More|Done].
2:{ injection E as <-;exists 0;cbn zeta;replace(i+136*0) with i by lia;split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_or_raise_sound hash_step eq_refl _ _ _ Body) as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";hash_ptr])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u)) in Body.
destruct(seq_done _ _ _ _ Body) as (v & Call & Next).
pose proof(discard_call_locals _ _ _ _ Call) as Lv.
assert(Iv:has_word v(strlit "i")(n2w i)) by (unfold has_word;rewrite Lv;exact I).
destruct(assignment_state _ _ _ _ Next) as (w & V & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136))) v) in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:has_word next(strlit "i")(n2w(i+136))) by (unfold next,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(IH (n-(i+136)) ltac:(lia) next t (i+136) eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Body) C)
ltac:(unfold has_word;rewrite Names by discriminate;exact Nw) Inext
ltac:(unfold has_word;rewrite Names by discriminate;exact B) More Fit E) as (k & Id & Bound & Small & Later & Keep).
exists(1+k);cbn zeta;replace(i+136*(1+k)) with (i+136+136*k) by lia.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(sponge_call_frame (dec_clock s) v (local_arg "stp") hash_ptr base C B Call frame D Own).
Qed.
End Qz421.

Module Qz422.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421 Qz13b Qzd5 Qz1df Qz2c0.
Definition overlaps_bytes (base size:N):footprint:=fun a=>w2n a<base+size /\ base<w2n a+8.
Lemma frame_byte_range {F} (s t:state 64 F) base size:
unchanged_around_bytes s t base size ->forall frame,
disjoint_cells(cells frame)(overlaps_bytes base size) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros W frame;apply heap_frame;intros a Outside;apply W;unfold overlaps_bytes in Outside;lia.
Qed.
Lemma copy_call_range {F} (s t:state 64 F) dst src len base n :
code s=guest_table ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 ->w2n base+n<=dimword 64 ->
evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->unchanged_around_bytes s t (w2n base) n.
Proof.
intros C D N Fit Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D,N in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>refine(copied_range st mid base n rv _ _ Fit Room R) end.
all:unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Fixpoint digest_store_check (p:prog 64):bool:=match p with
|panLang.Store a (panLang.Load One _)=>match fixed_offset(strlit "out")a with Some k=>k<=?24|_=>false end
|Seq a b=>digest_store_check a && digest_store_check b
|_=>false end.
Lemma digest_store_sound {F} p:digest_store_check p=true ->forall(s t:state 64 F) out,
has_word s(strlit "out")out -> w2n out+32<=dimword 64 ->evaluate(p,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t (w2n out) 32.
Proof.
induction p;cbn [digest_store_check];intro Ch;try discriminate Ch;intros s t out D Fit E.
- destruct e0;try discriminate Ch;destruct s0;try discriminate Ch.
destruct(fixed_offset _ _) as [off|] eqn:A;[|discriminate Ch];apply N.leb_le in Ch.
destruct(stored_value _ _ _ _ E) as (v & V);destruct(scalar_load_word _ _ _ V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (fixed_address _ _ _ _ _ A D) V E) as (_ & _ & Keep).
split;[exact(proj1(store_keeps_bindings _ _ _ _ E))|intros a Outside;apply Keep;intro Eq;subst a;rewrite frame_slot_offset in Outside by lia;lia].
- apply andb_true_iff in Ch as (Left & Right);destruct(seq_done _ _ _ _ E) as (u & Part & Tail).
destruct(IHp1 Left _ _ _ D Fit Part) as (Lu & A).
destruct(IHp2 Right _ _ out ltac:(unfold has_word;rewrite Lu;exact D) Fit Tail) as (Lt & B).
split;[congruence|intros a Outside;rewrite(B a Outside);exact(A a Outside)].
Qed.
Definition digest_write:=match hash_tail with Seq _ (Seq _ (Seq _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition digest_aligned:=match digest_write with If _ a _=>a|_=>panLang.Skip end.
Example digest_store_sites:digest_store_check digest_aligned=true.
Proof. vm_compute;reflexivity. Qed.
Theorem digest_write_frame {F} (s t:state 64 F) out:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(digest_write,s)=(None,t) ->forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n out)32) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C D Room E;apply frame_byte_range.
change(evaluate(If (match digest_write with If g _ _=>g|_=>panLang.Const(n2w 0) end) digest_aligned
(discard "memcpy"[local_arg "out";local_arg "stp";panLang.Const(n2w 32)]),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[exact(proj2(digest_store_sound _ digest_store_sites s t out D Room E))|].
apply(copy_call_range _ _ (local_arg "out")(local_arg "stp")(panLang.Const(n2w 32)) out 32 C D eq_refl ltac:(vm_compute;reflexivity) Room E).
Qed.
End Qz422.

Module Qz423.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Import Qz3e3 Qz3f2 Qz2c0.
Import Qz3e0.
Import Qz1f Qz22 Qz2fc Qz3f3 Qzcb.
Import Qz13 Qz2c1 Qz11.
Import Qzcc Qz3e5.
Fixpoint ends_in_return (p:prog 64):bool:=match p with panLang.Return _=>true|Seq _ b=>ends_in_return b|_=>false end.
Lemma return_never_normal {F} p:ends_in_return p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intros Q st t E;try discriminate Q.
- destruct(seq_done _ _ _ _ E) as (u & _ & Tail);exact(IHp2 Q u t Tail).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma guarded_returns {F} (s t:state 64 F) g early later val:
ends_in_return early=true ->evaluate(Seq(If g early panLang.Skip)later,s)=(Some(panSem.Return val),t) ->
exists w,eval s g=Some(ValWord w) /\
(if bool_decide(w=n2w 0) then evaluate(later,s) else evaluate(early,s))=(Some(panSem.Return val),t).
Proof.
intros Ends Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;
cbn [evaluate_body] in Run;destruct(eval s g) as [[[w]| |]|] eqn:G;try discriminate Run.
exists w;split;[reflexivity|];destruct(bool_decide(w=n2w 0));cbn [negb] in Run.
- rewrite(evaluate_eqn panLang.Skip) in Run;exact Run.
- destruct(evaluate(early,s)) as [[r|] u] eqn:A;[exact Run|exfalso;exact(return_never_normal _ Ends s u A)].
Qed.
Definition reference_word (tag len:word 64):word 64:=
if bool_decide(tag=n2w 0) then n2w 33 else if (len<+n2w 32)%w then len else n2w 33.
Definition ref_model (child tag len:word 64):word 64:=if bool_decide(child=n2w 0) then n2w 1 else reference_word tag len.
Lemma zero_guard_local {F} (s:state 64 F) key a w:
has_word s key a ->eval s(Cmp Equal(Var Local key)(panLang.Const(n2w 0)))=Some(ValWord w) ->
bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros A;cbn [eval];rewrite A;cbn [ValWord word_cmp];destruct(bool_decide(a=n2w 0));intros [= <-];reflexivity.
Qed.
Lemma zero_guard_field {F} (s:state 64 F) key base off a w:
has_word s key base ->memory s(base+n2w off)%w=panSem.Word a ->
eval s(Cmp Equal(panLang.Load One(increment key(n2w off)))(panLang.Const(n2w 0)))=Some(ValWord w) ->
bool_decide(w=n2w 0)=negb(bool_decide(a=n2w 0)).
Proof.
intros Base Cell G;change(match eval s(panLang.Load One(increment key(n2w off))) with
|Some(Val(Word x))=>Some(ValWord(if word_cmp Equal x(n2w 0) then n2w 1 else n2w 0))|_=>None end=Some(ValWord w)) in G.
destruct(eval s(panLang.Load One(increment key(n2w off)))) as [[[v]| |]|] eqn:Read;try discriminate G.
rewrite(finish_field_word s key base off a v Base Cell Read) in G;cbn [word_cmp] in G;destruct(bool_decide(a=n2w 0));injection G as <-;reflexivity.
Qed.

Ltac reference_prefix C Child Tag Run Rest :=
let w1 := fresh "w1" in let G1 := fresh "G1" in let R1 := fresh "R1" in let w2 := fresh "w2" in let G2 := fresh "G2" in let R2 := fresh "R2" in let Tag0 := fresh "Tag0" in let mid := fresh "mid" in let Guard := fresh "Guard" in
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,?st)=_ =>
destruct(guarded_returns st _ g p q _ eq_refl Run) as (w1 & G1 & R1) end;
rewrite(zero_guard_local _ _ _ _ Child G1) in R1;
unfold ref_model;
lazymatch type of Child with has_word _ _ ?c=>destruct(bool_decide(c=n2w 0)) eqn:IsZero end;
[lazymatch type of R1 with context[evaluate(?p,_)]=>let E:=fresh in
pose proof R1 as E;cbn [negb] in E;lazymatch type of E with evaluate(?a,_)=_=>exact(returns_literal_sound(n2w 1) a eq_refl _ _ _ E) end end|];
cbn [negb] in R1;
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,?st)=_ =>
destruct(guarded_returns st _ g p q _ eq_refl R1) as (w2 & G2 & R2) end;
lazymatch type of Tag with memory ?st ?c=panSem.Word ?tag =>
assert(Tag0:memory st(c+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag);
rewrite(zero_guard_field st _ c 0 tag w2 Child Tag0 G2) in R2;
unfold reference_word;destruct(bool_decide(tag=n2w 0)) eqn:IsHash end;
cbn [negb] in R2;
[lazymatch type of R2 with evaluate(?p,_)=_=>exact(returns_literal_sound(n2w 33) p eq_refl _ _ _ R2) end|];
lazymatch type of R2 with evaluate(Seq ?p ?q,?st)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end;
apply mpt_fail_guard in Guard;[subst mid|exact C].
Theorem measured_reference_model {F} (s t:state 64 F) child tag len ret:code s=guest_table ->
has_word s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
evaluate(function_body guestFn_node_ref_len,s)=(Some(panSem.Return ret),t) ->ret=ValWord(ref_model child tag len).
Proof.
intros Code Child Tag Len Run;cbv [function_body guestFn_node_ref_len body] in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (v & last & Read & Check & _).
destruct(scalar_load_word _ _ _ Read) as (w & ->);pose proof(finish_field_word s _ child 16 len w Child Len Read) as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Check) as (result & G & Out) end.
assert(W:has_word entry(strlit "rl")len) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval] in G;rewrite W in G;cbn [ValWord word_cmp] in G;destruct((len<+n2w 32)%w);injection G as <-.
- change(evaluate(panLang.Return(Var Local(strlit "rl")),entry)=(Some(panSem.Return ret),last)) in Out.
apply returned_expression in Out;change(FLOOKUP(locals entry)(strlit "rl")=Some ret) in Out;rewrite W in Out;now injection Out.
- change(evaluate(panLang.Return(panLang.Const(n2w 33)),entry)=(Some(panSem.Return ret),last)) in Out;apply returned_expression in Out;now injection Out.
Qed.

Theorem written_reference_model {F} (s t:state 64 F) child tag len ret:code s=guest_table ->
has_word s(strlit "child")child ->memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->ret=ValWord(ref_model child tag len).
Proof.
intros Code Child Tag Len Run;cbv [function_body guestFn_node_write_ref body] in Run;let Rest:=fresh "Rest" in reference_prefix Code Child Tag Run Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (ptr & after & _ & Next & _).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Check & _).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ptr:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (w & ->);pose proof(finish_field_word saved _ child 16 len w Ptr Len Read) as ->.
lazymatch type of Check with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Check) as (result & G & Out) end.
assert(W:has_word entry(strlit "rl")len) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval] in G;rewrite W in G;cbn [ValWord word_cmp] in G;destruct((len<+n2w 32)%w);injection G as <-.
- cbn [bool_decide] in Out || idtac.
lazymatch type of Out with context[evaluate(Seq ?p (panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p (panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last)) in Out;
destruct(returning_sequence p _ _ _ _ eq_refl Out) as (u & Copy & Ret);
pose proof(framed_sound(strlit "rl") p eq_refl _ _ _ Copy I) as Kept end.
apply returned_expression in Ret;change(FLOOKUP(locals u)(strlit "rl")=Some ret) in Ret;rewrite Kept,W in Ret;now injection Ret.
- lazymatch type of Out with context[evaluate(DecCall ?k ?sh ?f ?es ?p,_)] =>
change(evaluate(DecCall k sh f es p,entry)=(Some(panSem.Return ret),last)) in Out end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Out) as (args & pc & ls & sh & h & u1 & u2 & _ & _ & _ & Tail & _).
lazymatch type of Tail with evaluate(?p,_)=_=>exact(returns_literal_sound(n2w 33)p eq_refl _ _ _ Tail) end.
Qed.
End Qz423.

Module Qz424.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421 Qz13b Qzd5 Qz1df Qz2c0.
Import Qz422 Qz2bb Qz2bd Qz2bc ProtectedGlobal Qz258 Qzd4 Qzc4 Qz9d Qz96.
Import alignment.
Definition hash_permissions frame (st pad out:word64) :=
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\
disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
disjoint_cells(cells frame)(overlaps_bytes(w2n out)32).
Lemma lane_separation frame st:
w2n st+200<=dimword 64 -> disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->
disjoint_cells(cells frame)(keccak_lanes st).
Proof.
intros Room D a H (off & In & ->);apply(D _ H);unfold keccak_lane_offsets in In;apply in_map_iff in In as (i & <- & Inside).
apply in_seq in Inside;unfold overlaps_bytes;rewrite frame_slot_offset by lia;lia.
Qed.
Definition byte_tag e v:=panLang.StoreByte e v:prog 64.
Lemma tag_frame {F} (s t:state 64 F) e v addr (pad:word64):
eval s e=Some(ValWord addr) ->w2n pad<=w2n addr<w2n pad+136 ->evaluate(byte_tag e v,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
holds frame(memory s) ->holds frame(memory t).
Proof. intros A Bound E;destruct(byte_write_range _ _ _ _ _ _ _ A Bound E) as (L & G & W);split;[exact L|split;[exact G|apply frame_byte_range,W]]. Qed.
Definition tag1_addr:exp 64:=Op Add [hash_pad;local_arg "rem"].
Definition tag2_addr:exp 64:=Op Add [hash_pad;panLang.Const(n2w 135)].
Definition tag2_value:exp 64:=Op Or[LoadByte tag2_addr;panLang.Const(n2w 128)].
Definition last_absorb:=discard "keccak_absorb_block"[local_arg "stp";hash_pad].
Definition finalize_digest:=Seq digest_write(panLang.Return(panLang.Const(n2w 0))).
Theorem padded_tags_frame {F} (s t:state 64 F) st pad out rem ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "rem")(n2w rem) ->
rem<136 ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_tail,s)=(Some(panSem.Return ret),t) ->forall frame,hash_permissions frame st pad out ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Rs Rp Ro E frame (Fs & Fp & Fo) Own.
set(tag1:=byte_tag tag1_addr(panLang.Const(n2w 1)));set(tag2:=byte_tag tag2_addr tag2_value).
change(evaluate(Seq tag1(Seq tag2(Seq last_absorb finalize_digest)),s)=(Some(panSem.Return ret),t)) in E.
destruct(seq_return_after tag1 _ s t ret (fun a b v R=>byte_assign_exit tag1 eq_refl a b _ R) E) as (u & T1 & Rest).
assert(A:eval s tag1_addr=Some(ValWord(pad+n2w rem)%w)).
{ unfold tag1_addr,hash_pad,local_arg;cbn [eval extra.OPT_MMAP];rewrite Pad,Rem;change(Some(ValWord(pad+(n2w rem+n2w 0))%w)=Some(ValWord(pad+n2w rem)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(tag_frame _ _ _ _ _ pad A ltac:(rewrite frame_slot_offset by lia;lia) T1) as (Lu & Gu & Keep1).
destruct(seq_return_after tag2 _ u t ret (fun a b v R=>byte_assign_exit tag2 eq_refl a b _ R) Rest) as (z & T2 & Tail).
assert(Pu:FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad)) by (rewrite Gu;exact Pad).
pose proof(gas_address_eval u _ _ 135 Pu) as Addr.
destruct(tag_frame _ _ _ _ _ pad Addr ltac:(rewrite frame_slot_offset by lia;lia) T2) as (Lz & Gz & Keep2).
destruct(returning_sequence last_absorb finalize_digest z t ret eq_refl Tail) as (v & Abs & End).
assert(Cz:code z=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ T2),(evaluate_code_invariant _ _ _ _ T1);exact C).
assert(Sz:eval z(local_arg "stp")=Some(ValWord st)) by (cbn [eval local_arg];rewrite Lz,Lu;exact St).
pose proof(sponge_call_frame z v (local_arg "stp") hash_pad st Cz Sz Abs frame (lane_separation frame st Rs Fs)
(Keep2 frame Fp (Keep1 frame Fp Own))) as Final.
destruct(returning_sequence digest_write _ v t ret eq_refl End) as (last & W & Ret).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;destruct(_<=?_) in Ret;[injection Ret as _ <-|discriminate Ret].
refine(digest_write_frame v last out (eq_trans(evaluate_code_invariant _ _ _ _ Abs) Cz) _ Ro W frame Fo Final).
unfold has_word;rewrite(discard_call_locals _ _ _ _ Abs),Lz,Lu;exact Out.
Qed.
End Qz424.

Module Qz425.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421 Qz13b Qzd5 Qz1df Qz2c0.
Import Qz422 Qz2bb Qz2bd Qz2bc ProtectedGlobal Qz258 Qzd4 Qzc4 Qz9d Qz96.
Import alignment.
Import Qz424 Qzb0.
Lemma clear_call_range {F} (s t:state 64 F) dst size (base:word64) :
code s=guest_table ->eval s dst=Some(ValWord base) ->
size+32<dimword 64 ->chunk_end (chunk_end 0 size 32) size 8=size ->
aligned 3 base ->w2n base+size<=dimword 64 ->
evaluate(discard "memzero"[dst;panLang.Const(n2w size)],s)=(None,t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n base) size.
Proof.
intros C D Fit End Al Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite D in Args;injection Args as <-.
destruct(clear_word_call s mid size base pc ls sh rv Fit End C L Al Room R) as (G & W).
split;[exact G|intros a Sep;apply W;unfold outside_allocation;lia].
Qed.
Theorem padded_buffer_frame {F} (s t:state 64 F) st pad out rem ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "rem")(n2w rem) ->
rem<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Seq pad_clear(Seq copy_remainder hash_tail),s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Rem Small Al Rs Rp Ro E frame P Own.
destruct(returning_sequence pad_clear _ s t ret eq_refl E) as (u & Clear & Rest).
destruct(returning_sequence copy_remainder _ u t ret eq_refl Rest) as (v & Copy & Tail).
destruct(clear_call_range s u hash_pad 136 pad C Pad eq_refl eq_refl Al Rp Clear) as (Gu & Wu).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
pose proof(discard_call_locals _ _ _ _ Copy) as Lv.
assert(Cu:code u=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ Clear);exact C).
assert(Pu:eval u hash_pad=Some(ValWord pad)) by (cbn [hash_pad eval];rewrite Gu;exact Pad).
assert(Ru:eval u(local_arg "rem")=Some(ValWord(n2w rem))) by (cbn [local_arg eval];rewrite Lu;exact Rem).
pose proof(Qz422.copy_call_range u v _ _ _ pad rem Cu Pu Ru ltac:(change(rem+32<18446744073709551616);lia) ltac:(lia) Copy) as Wv.
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 4) copy_remainder eq_refl u v None Cu Copy) as Gv.
apply(padded_tags_frame v t st pad out rem ret);try assumption.
- rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu.
- rewrite Gv,Gu;exact Pad.
- unfold has_word;rewrite Lv,Lu;exact St.
- unfold has_word;rewrite Lv,Lu;exact Out.
- unfold has_word;rewrite Lv,Lu;exact Rem.
- apply(frame_byte_range u v _ _ Wv);[intros a H [A B];apply(proj1(proj2 P) a H);unfold overlaps_bytes;lia|].
exact(frame_byte_range s u _ _ Wu frame (proj1(proj2 P)) Own).
Qed.
End Qz425.

Module Qz426.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421 Qz13b Qzd5 Qz1df Qz2c0.
Import Qz422 Qz2bb Qz2bd Qz2bc ProtectedGlobal Qz258 Qzd4 Qzc4 Qz9d Qz96.
Import alignment.
Import Qz424 Qzb0.
Import Qz425 Qzf.
Lemma hash_remainder_frame {F} (s t:state 64 F) st pad out n i ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
i<=n ->n<dimword 64 ->n-i<136 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(remainder_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw I Le Fit Small Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval extra.OPT_MMAP local_arg] in V;rewrite Nw,I in V.
change(Some(ValWord(n2w n-n2w i)%w)=Some value) in V;injection V as <-.
assert(D:(n2w n-n2w i:word64)%w=n2w(n-i)).
{ rewrite <- (n2w_w2n (n2w n-n2w i:word64)%w) at 1.
rewrite word_sub_w2n;[|apply WORD_LS];rewrite !w2n_n2w,!N.mod_small by lia;auto. }
rewrite D in Body;refine(padded_buffer_frame (set_var (strlit "rem")(ValWord(n2w(n-i))) s) last st pad out (n-i) ret C Pad _ _ _ Small Al Rs Rp Ro Body frame P Own).
all:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;first [exact St|exact Out|reflexivity].
Qed.
Lemma indexed_hash_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n+136<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_index_scope,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
set(entry:=set_var (strlit "i")(ValWord(n2w 0)) s) in *.
destruct(seq_return_after full_block_loop remainder_body entry last ret (fun a b v R=>ordinary_or_raise_sound full_block_loop eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(S:has_word entry(strlit "stp")st) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(complete_sponge_blocks entry u st n 0 C Ns Z S ltac:(lia) Fit Loop) as (blocks & Idx & Le & Small & Other & W).
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 6) full_block_loop eq_refl entry u None C Loop) as Gu.
refine(hash_remainder_frame u last st pad out n _ ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop) C) (eq_trans Gu Pad) _ _ _ Idx Le ltac:(lia) Small Al Rs Rp Ro Tail frame P _).
- unfold has_word;rewrite Other by discriminate;exact S.
- unfold has_word;rewrite Other by discriminate;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Other by discriminate;exact Ns.
- exact(W frame (lane_separation frame st Rs (proj1 P)) Own).
Qed.
Theorem keccak256_preserves_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with (Dec (strlit "stp") One (Var Global (strlit "keccak_st")) (Seq keccak_state_clear hash_index_scope)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval] in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s) in *.
destruct(returning_sequence keccak_state_clear _ entry last ret eq_refl Body) as (u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st)) by (unfold entry;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_call_range entry u (local_arg "stp") 200 st C S eq_refl eq_refl As Rs Clear) as (Gu & W).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
refine(indexed_hash_frame u last st pad out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) _ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold has_word;rewrite Lu;exact S.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(frame_byte_range entry u _ _ W frame (proj1 P) Own).
Qed.
End Qz426.

Module Qz427.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3c6 Qz9b Qzaf Qzd7 Qz1ee Qzf Qz1e Qzb Qz1d1 Qz1d0 Qzd Qza1 Qzc7 Qz2c1 Qz1d5 Qz1e3 Qz1db.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition marked_buffer key size (tail:prog 64) :=
DecCall(strlit "mark") One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[Const(n2w size)]tail).




Import Qz209 Qzd4 Qzd5 Qzd9 Qz96.
Definition recovery_routine:=function_body guestFn_recover_sender_with_chain_id.
Definition public_key_routine:=function_body guestFn_recover_transaction_public_key.
Definition recovery_after_tag:=match recovery_routine with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition tagged_public_key:=Seq(StoreByte(loc "pk")(Const(n2w 4))) recovery_after_tag.
Definition public_key_hash_tail:=match public_key_routine with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qz427.

Module Qz428.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c1 Qzd Qzb Qzf Qz9b Qzb0 Qz1d1 Qzfe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition allocate_global_bytes key size:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w size)].
Lemma allocate_global_layout {F} (s t:state 64 F) key size hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->size<dimword 64 ->evaluate(allocate_global_bytes key size,s)=(None,t) ->
let next:=heap_next hp(n2w size) in
w2n hp+size<=w2n next /\w2n next<=w2n heap_limit /\aligned 3 next /\
globals t=(globals s |+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp).
Proof.
intros C Hp Hi Fit E;unfold allocate_global_bytes in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in E.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Bytes:has_word entry(strlit "n")(n2w size)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry z _ _ C Bytes B) as (base & At & Room & Lim & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
split;[exact Room|split;[exact Lim|split;[apply aligned_align|]]].
change ((globals z |+ (key,ValWord hp))=((globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size)))) |+ (key,ValWord hp)));rewrite G;reflexivity.
Qed.
Definition init_constants:=match function_body guestFn_keccak_init with Seq _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Definition keccak_scratch_layout {F} (s:state 64 F) (st pad frontier:word 64):=
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=w2n pad /\w2n pad+136<=w2n frontier.
Theorem keccak_init_layout {F} (s t:state 64 F) hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->evaluate(function_body guestFn_keccak_init,s)=(Some(panSem.Return ret),t) ->
let st:=heap_next hp(n2w 192) in let pad:=heap_next st(n2w 200) in let frontier:=heap_next pad(n2w 136) in
keccak_scratch_layout t st pad frontier /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\w2n hp+192<=w2n st.
Proof.
intros C Hp Hi E st pad frontier.
change(evaluate(Seq(allocate_global_bytes(strlit "keccak_rc")192)(Seq(allocate_global_bytes(strlit "keccak_st")200)
(Seq(allocate_global_bytes(strlit "keccak_pad")136)init_constants)),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_rc")192) _ s t ret eq_refl E) as (a & Rc & E1).
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_st")200) _ a t ret eq_refl E1) as (b & State & E2).
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_pad")136) _ b t ret eq_refl E2) as (c & Pad & End).
destruct(allocate_global_layout s a _ 192 hp C Hp Hi eq_refl Rc) as (R1 & Hi1 & Al1 & G1).
assert(Ca:code a=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Rc) C).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord st)) by (rewrite G1,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout a b _ 200 st Ca Ha Hi1 eq_refl State) as (R2 & Hi2 & Al2 & G2).
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ State) Ca).
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord pad)) by (rewrite G2,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b c _ 136 pad Cb Hb Hi2 eq_refl Pad) as (R3 & Hi3 & Al3 & G3).
assert(Cc:code c=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pad) Cb).
assert(G:globals t=globals c).
{ eapply(globals_check_sound (fun _=>false) _ init_constants eq_refl c t _ Cc End).
Unshelve. intros f H;discriminate H. }
unfold keccak_scratch_layout;rewrite G,G3,G2,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End Qz428.

Module Qz429.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421 Qz13b Qzd5 Qz1df Qz2c0.
Import Qz422 Qz2bb Qz2bd Qz2bc ProtectedGlobal Qz258 Qzd4 Qzc4 Qz9d Qz96.
Import alignment.
Import Qz424 Qzb0.
Import Qz425 Qzf.
Import Qz426 Qz427 Qz3da Qz1ee Qz3d4 Qz1e2 Qz3d7 Qz3d8 Qz3c6 Qz9b Qzd7 Qz1b8.
Lemma keccak_call_preserves_frame {F} (s t:state 64 F) src len dst st pad out n:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Out,Nw in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(keccak256_preserves_frame entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own) end.
all:unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition address_hash:=discard "keccak256"[Op Add[local_arg "pubkey65";panLang.Const(n2w 1)];panLang.Const(n2w 64);local_arg "h"].
Definition address_copy:=discard "memcpy"[local_arg "out20";Op Add[local_arg "h";panLang.Const(n2w 12)];panLang.Const(n2w 20)].
Definition address_release:=discard "heap_release"[local_arg "mark"].
Definition address_finish:=Seq address_hash(Seq address_copy(Seq address_release(panLang.Return(panLang.Const(n2w 0))))).


Theorem sender_address_preserves_frame {F} (s t:state 64 F) hp out st pad ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out20")out ->w2n hp<=w2n heap_limit ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+20<=dimword 64 ->
evaluate(function_body guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp St Pad Out Hi As Ap Rs Rp Ro E frame P D Own.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w 32)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem1 & Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
lazymatch type of E1 with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Ch:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
assert(H:has_word entry(strlit "h")hp) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Room32:w2n hp+32<=dimword 64) by (specialize(Room Hi);change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room;pose proof(w2n_lt(heap_next hp(n2w 32)));lia).
change(evaluate(address_finish,entry)=(Some(panSem.Return ret),t1)) in E1.
destruct(returning_sequence address_hash _ entry t1 ret eq_refl E1) as (u & Hash & E2).
assert(Sg:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st)) by (change(globals entry) with (globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact St).
assert(Pg:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad)) by (change(globals entry) with (globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact Pad).
assert(Own1:holds frame(memory entry)) by (change(memory entry) with (memory z1);rewrite Mem1;exact Own).
pose proof(keccak_call_preserves_frame entry u (Op Add[local_arg "pubkey65";panLang.Const(n2w 1)]) (panLang.Const(n2w 64)) (local_arg "h") st pad hp 64 Ch Sg Pg H eq_refl eq_refl As Ap Rs Rp Room32 Hash frame P Own1) as Hu.
destruct(returning_sequence address_copy _ u t1 ret eq_refl E2) as (v & Copy & E3).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Ch).
assert(Ou:has_word u(strlit "out20")out) by (unfold has_word;rewrite(discard_call_locals _ _ _ _ Hash);unfold entry,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
pose proof(Qz422.copy_call_range u v (local_arg "out20") (Op Add[local_arg "h";panLang.Const(n2w 12)]) (panLang.Const(n2w 20)) out 20 Cu Ou eq_refl eq_refl Ro Copy) as W.
pose proof(frame_byte_range u v _ _ W frame D Hu) as Hv.
destruct(returning_sequence address_release _ v t1 ret eq_refl E3) as (z & Release & End).
destruct(ordinary_call_exit _ _ _ _ _ Release Logic.I) as (vs & pc & ls & sh & rv & last & Args & L & Run & _ & ->).
assert(Cv:code v=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy) Cu).
assert(Saved:has_word v(strlit "mark")hp) by (unfold has_word;rewrite(discard_call_locals _ _ _ _ Copy),(discard_call_locals _ _ _ _ Hash);unfold entry,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn [extra.OPT_MMAP eval local_arg] in Args;rewrite Saved in Args;injection Args as <-.
unfold lookup_code in L;rewrite Cv,heap_release_entry in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(rel:=a) in * end.
assert(Arg:has_word rel(strlit "m")hp) by (unfold rel,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(release_heap_state rel last hp rv Arg Run) as (_ & Mem).
destruct(encoding_return (set_locals(locals v)last) t1 (panLang.Const(n2w 0)) (n2w 0) ret eq_refl End) as (-> & ->).
change(holds frame(memory last));rewrite Mem;exact Hv.
Qed.

Import Qz428.
Corollary sender_address_preserves_allocated_frame {F} (s t:state 64 F) hp out st pad frontier ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "out20")out ->
w2n hp<=w2n heap_limit ->w2n out+20<=dimword 64 ->
evaluate(function_body guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp (St & Pad & As & Ap & Left & Right) Out Hi Fit E frame Above Below D Own.
pose proof(w2n_lt frontier) as Bound.
refine(sender_address_preserves_frame s t hp out st pad ret C Hp St Pad Out Hi As Ap ltac:(lia) ltac:(lia) Fit E frame _ D Own).
unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];
specialize(Above a Cell);specialize(Below a Cell);lia.
Qed.
End Qz429.

Module Qz42a.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz423 Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Definition cached_hash_tail:=match function_body guestFn_node_hash_cached with
|Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem hash_cache_published {F} (s t:state 64 F) node dst st pad n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(leaf_field 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(cached_hash_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst /\memory t(node+n2w 24)%w=panSem.Word dst /\
forall frame,hash_permissions frame st pad dst ->~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Node Dst Len Fit As Ap Rs Rp Ro E.
lazymatch type of E with evaluate(?body,_)=_=>unfold cached_hash_tail in E end.
lazymatch type of E with evaluate(_,?src)=_=>change(evaluate(Seq(discard "keccak256"[leaf_field 8;leaf_field 16;Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),src)=(Some(panSem.Return ret),t)) in E end.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E) as (u & Hash & Tail);
pose proof(framed_sound (strlit "node") p eq_refl s u _ Hash Logic.I) as LN;
pose proof(framed_sound (strlit "h") p eq_refl s u _ Hash Logic.I) as LD end.
destruct(return_after_store _ _ _ _ _ _ Tail) as (v & Store & Done).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite LN;exact Node).
assert(Du:has_word u(strlit "h")dst) by(unfold has_word;rewrite LD;exact Dst).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store) as (_ & W & Away).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store)) as Lv.
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst)) by(cbn [eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done) as [-> ->].
split;[reflexivity|split;[exact W|]].
intros frame Perm Sep Own;apply(holds_local frame(memory u));[intros a Ha;apply Away;intro Eq;subst a;contradiction|].
exact(keccak_call_preserves_frame s u (leaf_field 8)(leaf_field 16)(Var Local(strlit "h")) st pad dst n C St Pad Dst Len Fit As Ap Rs Rp Ro Hash frame Perm Own).
Qed.
End Qz42a.

Module Qz42b.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qzcc Qz3e5.
Theorem cached_hash_frame {F} (s t:state 64 F) node hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
has_word s(strlit "node")node ->eval s(leaf_field 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->
evaluate(function_body guestFn_node_hash_cached,s)=(Some(panSem.Return ret),t) ->
exists hash,ret=ValWord hash /\forall frame,(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) ->
~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Node Len Size Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
destruct(scalar_load_word _ _ _ Read) as (cached & ->).
lazymatch type of Body with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry last g early later ret eq_refl Body) as (w & G & More) end.
assert(K:has_word entry(strlit "cached")cached) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval] in G;rewrite K in G;cbn [ValWord asm.word_cmp] in G;destruct(bool_decide(cached=n2w 0)) eqn:Z;injection G as <-.
- lazymatch type of More with context[evaluate(Seq ?guard (DecCall ?key ?sh ?fn ?args ?tail),_)] =>
change(evaluate(Seq guard (DecCall key sh fn args tail),entry)=(Some(panSem.Return ret),last)) in More;
destruct(seq_return_after guard _ _ _ _ (fun a b v R=>ordinary_or_raise_sound guard eq_refl a b (Some(panSem.Return v)) R) More) as (mid & Test & AllocBody) end.
apply mpt_fail_guard in Test;[subst mid|exact(proj1 Map)].
destruct(returned_bind_state _ _ _ _ _ _ _ _ AllocBody) as (vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt))) in L;rewrite(proj1 Map) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc)) as Dz.
apply(heap_alloc_return _ _ (n2w 32) _) in Alloc;[|exact(proj1 Map)|exact A].
destruct Alloc as (p & Gp & Room & Lim & -> & Mem & Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in Gp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(out:=st) in Tail end.
assert(Keys:has_word out(strlit "node")node /\has_word out(strlit "h")hp).
{ unfold out,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Ost:FLOOKUP(globals out)(strlit "keccak_st")=Some(ValWord st)) by(change(globals out) with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact St).
assert(Opad:FLOOKUP(globals out)(strlit "keccak_pad")=Some(ValWord pad)) by(change(globals out) with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact Pad).
assert(LenOut:eval out(leaf_field 16)=Some(ValWord(n2w n))).
{ rewrite(leaf_field_frame s out node 16 Node (proj1 Keys) Dz);[exact Len|exact(f_equal(fun m=>m(node+n2w 16)%w)Mem)]. }
destruct(hash_cache_published out fin node hp st pad n ret (eq_trans Cz(proj1 Map)) Ost Opad (proj1 Keys)(proj2 Keys)
LenOut Size As Ap Rs Rp ltac:(pose proof(w2n_lt heap_limit);lia) Tail) as (-> & W & Keep).
exists hp;split;[reflexivity|];intros frame Perm Sep Own;apply(Keep frame (Perm ltac:(lia)) Sep).
change(holds frame(memory z));rewrite Mem;exact Own.
- change(evaluate(panLang.Return(Var Local(strlit "cached")),entry)=(Some(panSem.Return ret),last)) in More.
destruct(encoding_return entry last (Var Local(strlit "cached")) cached ret K More) as [-> ->].
exists cached;split;[reflexivity|intros;assumption].
Qed.
End Qz42b.

Module Qz42c.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz423 Qz422 Qz11.
Definition hash_reference_output (src:exp 64):prog 64:=
Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 160)))
(Seq(discard "memcpy"[increment(strlit "dst")(n2w 1);src;panLang.Const(n2w 32)])(panLang.Return(panLang.Const(n2w 33)))).
Theorem digest_reference_footprint {F} (s t:state 64 F) dst src ret:
code s=guest_table ->has_word s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
evaluate(hash_reference_output src,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\unchanged_around_bytes s t (w2n dst) 33.
Proof.
intros C Dst Room Run;unfold hash_reference_output in Run;
destruct(after_byte_store _ _ _ _ _ _ Run) as (u & Lead & Tail).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Tail) as (v & Copy & Ret) end.
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) 1 Dst ltac:(lia) Lead) as (Loc & _ & Frame).
assert(Du:has_word u(strlit "dst")dst) by(unfold has_word;rewrite Loc;exact Dst).
assert(Offset:w2n(dst+n2w 1)%w=w2n dst+1) by(apply frame_slot_offset;lia).
pose proof(Qz422.copy_call_range u v (increment(strlit "dst")(n2w 1)) src (panLang.Const(n2w 32)) (dst+n2w 1)%w 32 (eq_trans(evaluate_code_invariant _ _ _ _ Lead) C)
(increment_eval _ _ _ _ Du) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Offset;lia) Copy) as Bytes.
destruct(encoding_return v t (panLang.Const(n2w 33)) (n2w 33) ret eq_refl Ret) as [-> ->];split;[reflexivity|].
intros a Away;change(memory v a=memory s a);rewrite Bytes by(rewrite Offset;lia);apply Frame;lia.
Qed.
Theorem empty_reference_footprint {F} (s t:state 64 F) dst ret:
has_word s(strlit "child")(n2w 0) ->has_word s(strlit "dst")dst ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 1) /\unchanged_around_bytes s t (w2n dst) 1.
Proof.
intros Child Dst Run;cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q ret eq_refl Run) as (w & G & Out) end.
rewrite(zero_guard_local _ _ _ _ Child G) in Out;cbn [bool_decide negb] in Out.
change(evaluate(Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 128)))(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t)) in Out.
destruct(after_byte_store _ _ _ _ _ _ Out) as (u & Store & Done).
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) 1 Dst ltac:(lia) Store) as (_ & _ & Frame).
destruct(encoding_return u t (panLang.Const(n2w 1)) (n2w 1) ret eq_refl Done) as [-> ->];split;[reflexivity|exact Frame].
Qed.
End Qz42c.

Module Qz42d.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz423 Qz422 Qz11.
Import Qzcc Qz42c Qz3e5 Qz3df Qz2fc.
Theorem simple_reference_frame {F} (s t:state 64 F) child tag len dst ret:code s=guest_table ->
has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true ->w2n dst+33<=dimword 64 ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(ref_model child tag len) /\unchanged_around_bytes s t (w2n dst)(w2n(ref_model child tag len)).
Proof.
intros C Child Dst Tag Len Small Room Run;split;[exact(written_reference_model s t child tag len ret C Child Tag Len Run)|].
unfold ref_model;destruct(bool_decide(child=n2w 0)) eqn:Z.
- apply bool_decide_spec in Z;subst child;exact(proj2(empty_reference_footprint s t dst ret Child Dst Run)).
- cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl Run) as (w1 & G1 & R1) end.
rewrite(zero_guard_local _ _ _ _ Child G1),Z in R1;cbn [negb] in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl R1) as (w2 & G2 & R2) end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(zero_guard_field s _ child 0 tag w2 Child Tag0 G2) in R2.
unfold reference_word;destruct(bool_decide(tag=n2w 0)) eqn:Hash;cbn [negb] in R2.
+ exact(proj2(digest_reference_footprint s t dst (panLang.Load One(increment(strlit "child")(n2w 24))) ret C Dst Room R2)).
+ destruct Small as [Eq|[Eq|Inline]];[subst child;discriminate Z|subst tag;discriminate Hash|rewrite Inline].
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end.
apply mpt_fail_guard in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ch:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (got & ->);pose proof(finish_field_word saved _ child 16 len got Ch Len Read) as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Choice) as (w & G & Out) end.
assert(Keys:has_word entry(strlit "rl")len /\has_word entry(strlit "dst")dst).
{ unfold entry,saved,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
cbn [eval] in G;rewrite(proj1 Keys) in G;cbn [ValWord asm.word_cmp] in G;rewrite Inline in G;injection G as <-.
lazymatch type of Out with context[evaluate(Seq ?p (panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p (panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last)) in Out;
destruct(returning_sequence p _ _ _ _ eq_refl Out) as (z & Copy & Ret) end.
assert(L:eval entry(Var Local(strlit "rl"))=Some(ValWord(n2w(w2n len)))) by (rewrite n2w_w2n;exact(proj1 Keys)).
apply WORD_LO in Inline;change(w2n len<32) in Inline.
pose proof(Qz422.copy_call_range entry z (Var Local(strlit "dst")) (Var Local(strlit "rp")) (Var Local(strlit "rl")) dst (w2n len)
C (proj2 Keys) L ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy) as Range.
rewrite evaluate_eqn in Ret;cbn [evaluate_body] in Ret;destruct(eval z _) as [rv|];[|discriminate];destruct(_<=?_) in Ret;[injection Ret as _ <-|discriminate].
exact Range.
Qed.
End Qz42d.

Module Qz42e.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qzcc Qz3e5.
Import Qz42b Qz42c.
Definition large_ref_output:=DecCall(strlit "h")One(strlit "node_hash_cached")[Var Local(strlit "child")]
(hash_reference_output(Var Local(strlit "h"))).
Theorem large_reference_frame {F} (s t:state 64 F) child dst hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
memory s(child+n2w 16)%w=panSem.Word(n2w n) ->memaddrs s(child+n2w 16)%w ->n+136<dimword 64 ->
evaluate(large_ref_output,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\forall frame,(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) ->~cells frame(child+n2w 24)%w ->
disjoint_cells(cells frame)(overlaps_bytes(w2n dst)33) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Ch Dst Room Cell Dom Size Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & v & z & fin & A & L & Hash & Write & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Ch in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash_cached")=Some([(strlit "node",One)],(function_body guestFn_node_hash_cached,One))) by(vm_compute;reflexivity).
rewrite(proj1 Map) in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (a & [= <-] & Arg & ->).
lazymatch type of Hash with evaluate(_,?st)=_=>set(entry:=st) in Hash end.
assert(Len:eval entry(leaf_field 16)=Some(ValWord(n2w n))).
{ unfold leaf_field;cbn [eval];rewrite(increment_eval entry _ _ (n2w 16) Arg).
cbn [ValWord mem_load mem_load_f];change(memaddrs entry) with(memaddrs s);change(memory entry) with(memory s);
destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
pose proof(evaluate_code_invariant _ _ _ _ Hash) as Cz.
destruct(cached_hash_frame entry z child hp st pad n v Map Hp Fit St Pad As Ap Rs Rp Arg Len Size Hash) as (h & -> & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(out:=st) in Write end.
assert(D:has_word out(strlit "dst")dst) by(unfold out,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dst).
destruct(digest_reference_footprint out fin dst (Var Local(strlit "h")) ret (eq_trans Cz(proj1 Map)) D Room Write) as (-> & Area).
split;[reflexivity|];intros frame Perm Sep Apart Own;exact(frame_byte_range out fin _ _ Area frame Apart (Keep frame Perm Sep Own)).
Qed.
End Qz42e.

Module Qz42f.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Definition needs_digest (child tag len:word 64):=child<>n2w 0 /\tag<>n2w 0 /\(len<+n2w 32)%w=false.
Definition digest_area {F} (s:state 64 F) (child len:word 64) frame:=
exists hp st pad,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
memaddrs s(child+n2w 16)%w /\w2n len+136<dimword 64 /\(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) /\~cells frame(child+n2w 24)%w.
Theorem reference_frame {F} (s t:state 64 F) child tag len dst ret:
mapped s ->has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
w2n dst+33<=dimword 64 ->evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(ref_model child tag len) /\forall frame,
disjoint_cells(cells frame)(overlaps_bytes(w2n dst)(w2n(ref_model child tag len))) ->
(needs_digest child tag len ->digest_area s child len frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Child Dst Tag Len Room Run;pose proof(proj1 Map) as C.
split;[exact(written_reference_model s t child tag len ret C Child Tag Len Run)|].
intros frame Apart Writable Own;destruct(classical_dec(child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true)) as [Simple|Hard].
{ apply(frame_byte_range s t _ _ (proj2(simple_reference_frame s t child tag len dst ret C Child Dst Tag Len Simple Room Run)) frame Apart Own). }
assert(Z:bool_decide(child=n2w 0)=false) by(destruct(bool_decide(child=n2w 0)) eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(T:bool_decide(tag=n2w 0)=false) by(destruct(bool_decide(tag=n2w 0)) eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(Long:(len<+n2w 32)%w=false) by(destruct((len<+n2w 32)%w) eqn:B;[tauto|reflexivity]).
destruct(Writable ltac:(unfold needs_digest;tauto)) as (hp & st & pad & Hp & Fit & St & Pad & As & Ap & Rs & Rp & Dom & Size & Perm & Sep).
unfold ref_model,reference_word in Apart;rewrite Z,T,Long in Apart.
cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl Run) as (w1 & G1 & R1) end.
rewrite(zero_guard_local _ _ _ _ Child G1),Z in R1;cbn [negb] in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl R1) as (w2 & G2 & R2) end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(zero_guard_field s _ child 0 tag w2 Child Tag0 G2),T in R2;cbn [negb] in R2.
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end.
apply mpt_fail_guard in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ch:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (got & ->);pose proof(finish_field_word saved _ child 16 len got Ch Len Read) as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Choice) as (w & G & Out) end.
assert(Keys:has_word entry(strlit "rl")len /\has_word entry(strlit "dst")dst /\has_word entry(strlit "child")child).
{ unfold entry,saved,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (W & DstE & ChildE).
cbn [eval] in G;rewrite W in G;cbn [ValWord asm.word_cmp] in G;rewrite Long in G;injection G as <-.
change(evaluate(large_ref_output,entry)=(Some(panSem.Return ret),last)) in Out.
assert(Cell:memory entry(child+n2w 16)%w=panSem.Word(n2w(w2n len))) by(rewrite n2w_w2n;exact Len).
exact(proj2(large_reference_frame entry last child dst hp st pad (w2n len) ret Map Hp Fit St Pad As Ap Rs Rp
ChildE DstE Room Cell Dom Size Out) frame Perm Sep Apart Own).
Qed.
End Qz42f.

Module Qz430.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Definition child_tag {F} (s:state 64 F) child:=theWord(memory s child).
Definition child_length {F} (s:state 64 F) child:=theWord(memory s(child+n2w 16)%w).
Definition reference_width {F} (s:state 64 F) child:=ref_model child(child_tag s child)(child_length s child).
Lemma identify_word (v:word_lab 64):v=panSem.Word(theWord v).
Proof. destruct v;reflexivity. Qed.

Theorem reference_binding {F} (s t:state 64 F) key child_expr dst_expr tail child dst:
mapped s ->eval s child_expr=Some(ValWord child) ->eval s dst_expr=Some(ValWord dst) ->w2n dst+33<=dimword 64 ->
evaluate(DecCall key One(strlit "node_write_ref")[child_expr;dst_expr]tail,s)=(None,t) ->
exists mid last,evaluate(tail,mid)=(None,last) /\t=leave_local s last key /\
locals mid=locals s |+ (key,ValWord(reference_width s child)) /\mapped mid /\
(guest_arenas s ->guest_arenas mid) /\
forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n dst)(w2n(reference_width s child))) ->
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory mid).
Proof.
intros M Ch Out Room E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & fin & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite Ch,Out in A;injection A as <-;rewrite(proj1 M) in L.
assert(Fn:FLOOKUP guest_table(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(function_body guestFn_node_write_ref,One))) by(vm_compute;reflexivity).
assert(Safe:guest_arenas s ->guest_arenas z).
{ intro H;exact(walk_helpers_sound (strlit "node_write_ref") ltac:(vm_compute;reflexivity) _ _ _ _ L (dec_clock s) z v M H Call). }
destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ Fn L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Keys:has_word entry(strlit "child")child /\has_word entry(strlit "dst")dst).
{ unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct(reference_frame entry z child (child_tag s child)(child_length s child) dst v M (proj1 Keys)(proj2 Keys)
(identify_word _) (identify_word _) Room Call) as (-> & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,fin end.
split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(mapped_preserved _ entry z _ Call M)|split;[exact Safe|exact Keep]]]]].
Qed.
End Qz430.

Module Qz431.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Definition branch_child_expr:=match reference_write_step with DecCall _ _ _ (child::_) _=>child|_=>panLang.Const(n2w 0) end.
Definition after_branch_ref:=match reference_write_step with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Theorem branch_reference_advance {F} (s t:state 64 F) child buf off i:
mapped s ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->has_word s(strlit "j")(n2w i) ->
eval s branch_child_expr=Some(ValWord child) ->w2n buf+off+33<=dimword 64 ->
evaluate(reference_write_step,s)=(None,t) ->
let width:=w2n(reference_width s child) in
has_word t offset_key(n2w(off+width)) /\has_word t(strlit "j")(n2w(i+1)) /\(guest_arenas s ->guest_arenas t) /\
forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n buf+off)width) ->
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O J Ch Room E width.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off) by(apply frame_slot_offset;lia).
destruct(reference_binding s t (strlit "w4") branch_child_expr fill_cursor after_branch_ref
child (buf+n2w off)%w M Ch (cursor_value s buf off B O) ltac:(rewrite Pos;lia) E)
as (mid & last & Body & -> & L & _ & Safe & Keep).
destruct(seq_done _ _ _ _ Body) as (adv & Update & Inc).
assert(Keys:has_word mid offset_key(n2w off) /\has_word mid(strlit "w4")(n2w width) /\has_word mid(strlit "j")(n2w i)).
{ unfold has_word,width,offset_key;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
destruct Keys as (Om & W & Jm);pose proof(offset_add mid adv _ off width Om W Update) as New.
destruct(assignment_state _ _ _ _ Update) as (v & _ & ->).
lazymatch type of Inc with evaluate(?p,?st)=_=>set(cur:=st) in *;assert(Ju:has_word cur(strlit "j")(n2w i))
by(unfold cur,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Jm);
pose proof(counter_effect_sound(strlit "j") p 1 eq_refl cur _ Ju) as Adv;
rewrite Inc in Adv;cbn [effect_post] in Adv;rewrite word_add_n2w in Adv end.
destruct(assignment_state _ _ _ _ Inc) as (v2 & _ & ->).
split;[apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact New]|].
split;[apply leave_word;[discriminate|exact Adv]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End Qz431.

Module Qz432.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz404.
Definition allocated_through (low:N)(gs:fmap varname(v 64)):=exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\low<=w2n hp<=w2n heap_limit.
Lemma unrelated_heap_floor low gs k v:safe_destination Global k=true ->allocated_through low gs ->allocated_through low(gs |+ (k,v)).
Proof.
intros Safe (hp & H & B);exists hp;split;[|exact B];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma allocator_heap_floor {F} low:@credit_env(allocated_through low) F allocator_only.
Proof.
intros f OK vs pc ls sh L s t value M (hp & Hp & Below & Upper) E;apply bool_decide_spec in OK;subst f.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n value (proj1 M) Arg E) as (p & G & Room & Fit & _ & _ & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in G;rewrite Hp in G;injection G as <-.
exists(heap_next hp n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
Qed.
Lemma helper_heap_floor {F} low:@credit_env(allocated_through low) F fill_credit_table.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) fill_helpers allocator_only (allocator_heap_floor low)). Qed.
Definition workspace_layout {F} (s:state 64 F) floor st pad:=allocated_through floor(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad).
Example reference_preserves_workspaces key:In key[strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key(preserves_key key 16)reference_write_step=true.
Proof. intros [<-|[<-|[]]];vm_compute;reflexivity. Qed.
Example reference_step_checked:arena_check fill_credit_table reference_write_step=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reference_workspace_step {F} (s t:state 64 F) floor st pad:mapped s ->workspace_layout s floor st pad ->
evaluate(reference_write_step,s)=(None,t) ->workspace_layout t floor st pad.
Proof.
intros M (H & S & P) E;split.
- exact(credit_check_sound _ (unrelated_heap_floor floor) _ (helper_heap_floor floor) reference_write_step reference_step_checked s t None M H E Logic.I).
- assert(G:forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) by
(intros key InK;exact(full_globals_sound _ _ (preserves_key_sound _ 16) _ (reference_preserves_workspaces key InK) s t None (proj1 M) E)).
split;rewrite G by(cbn;auto);assumption.
Qed.
End Qz432.

Module Qz433.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Definition branch_slot_layout {F} frame floor st pad node buf (offset:N->N) :=
forall (s:state 64 F) i,i<16 ->mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s(strlit "j")(n2w i) ->
exists child,eval s branch_child_expr=Some(ValWord child) /\
offset(i+1)=offset i+w2n(reference_width s child) /\w2n buf+offset i+33<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n buf+offset i)(w2n(reference_width s child))) /\
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame).

Theorem all_branch_references {F} (s t:state 64 F) frame floor st pad node buf offset i:
@branch_slot_layout F frame floor st pad node buf offset ->mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->i<=16 ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s(strlit "j")(n2w i) ->
has_word s offset_key(n2w(offset i)) ->evaluate(reference_write_loop,s)=(None,t) ->
has_word t offset_key(n2w(offset 16)) /\guest_arenas t /\workspace_layout t floor st pad /\holds frame(memory t).
Proof.
remember(16-i) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Layout M Arena Work Own Bound N B J O Run;change(evaluate(While write_guard reference_write_step,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s write_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold write_guard,named;cbn [eval];rewrite J;cbn [ValWord asm.word_cmp].
destruct(i<?16) eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?i mod 18446744073709551616)=false /\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16) by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16) eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(reference_write_step,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound reference_write_step eq_refl _ _ _ Step) as Exit;destruct r;contradiction || discriminate Run. }
destruct(Layout (dec_clock s) i Small M Arena Work Own N B J) as (child & Ch & Eq & Room & Apart & Perm).
destruct(branch_reference_advance (dec_clock s) u child buf (offset i) i M B O J Ch Room Step) as (Ou & Ju & Au & Keep).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound (strlit "node") reference_write_step eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound (strlit "buf") reference_write_step eq_refl _ _ _ Step Logic.I);exact B).
rewrite <-Eq in Ou;exact(IH (16-(i+1)) ltac:(lia) u t (i+1) eq_refl Layout (mapped_preserved _ _ _ _ Step M)
(Au Arena) (reference_workspace_step (dec_clock s) u floor st pad M Work Step) (Keep frame Apart Perm Own) ltac:(lia) Nu Bu Ju Ou Run).
- apply N.ltb_ge in Active;assert(i=16) by lia;subst i;injection Run as <-;auto 5.
Qed.
End Qz433.

Module Qz434.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Definition slot_address (node:word 64) i:=(node+n2w(32+i*8))%w.
Lemma branch_slot_read {F} (s:state 64 F) node i child:
has_word s(strlit "node")node ->has_word s(strlit "j")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s branch_child_expr=Some(ValWord child).
Proof.
intros N J D Cell.
set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "j");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(slot_address node i))).
{ unfold addr;cbn [eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some(ValWord child));cbn [eval];rewrite A.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
Definition slot_width (child tag len:N->word 64) i:=w2n(ref_model(child i)(tag i)(len i)).
Fixpoint slot_prefix (width:N->N)(base:N)(k:nat):N:=match k with
|O=>base|S j=>slot_prefix width base j+width(N.of_nat j) end.
Definition branch_offset width base i:=slot_prefix width base(N.to_nat i).
Lemma branch_offset_step width base i:branch_offset width base(i+1)=branch_offset width base i+width i.
Proof. unfold branch_offset;rewrite N.add_1_r,N2Nat.inj_succ;cbn [slot_prefix];rewrite N2Nat.id;reflexivity. Qed.

Definition branch_reads frame node (child tag len:N->word 64):=forall m,holds frame m ->forall i,i<16 ->
m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i))).
Lemma modeled_slot {F} (s:state 64 F) frame node child tag len i:
branch_reads frame node child tag len ->holds frame(memory s) ->i<16 ->
reference_width s(child i)=ref_model(child i)(tag i)(len i).
Proof.
intros R Own Small;destruct(R _ Own i Small) as (_ & Read).
unfold reference_width,ref_model;destruct(bool_decide(child i=n2w 0)) eqn:Empty;[reflexivity|].
assert(NZ:child i<>n2w 0) by(intro E;rewrite E in Empty;discriminate).
destruct(Read NZ) as (Tag & Len);unfold child_tag;rewrite Tag;cbn [theWord].
unfold reference_word;destruct(bool_decide(tag i=n2w 0)) eqn:Hash;[reflexivity|].
assert(T:tag i<>n2w 0) by(intro E;rewrite E in Hash;discriminate).
unfold child_length;rewrite(Len T);reflexivity.
Qed.
End Qz434.

Module Qz435.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Definition outside_packet frame (buf:word64):=forall a,cells frame a ->w2n a+8<=w2n buf \/w2n heap_limit<=w2n a.
Theorem branch_layout_from_cells {F} frame floor st pad node buf base child tag len:
let width:=slot_width child tag len in let offset:=branch_offset width base in
w2n buf<=floor ->floor<=w2n heap_limit ->outside_packet frame buf ->
(forall i,i<16 ->w2n buf+offset i+width i<=floor) ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
@branch_slot_layout F frame floor st pad node buf offset.
Proof.
intros width offset Buf Floor Away Room Table Reads As Ap Rs Rp St Pad Hash s i Small Map Arena
((hp & Hp & Above & High) & StG & PadG) Own Node B J.
pose proof(modeled_slot s frame node child tag len i Reads Own Small) as Eq.
destruct(Reads _ Own i Small) as (Pointer & Fields).
exists(child i);split;[apply(branch_slot_read s node i _ Node J);[rewrite(proj2 Map);apply Table;exact Small|exact Pointer]|].
assert(W:w2n(reference_width s(child i))=width i) by(rewrite Eq;reflexivity).
assert(R:=Room i Small).
split;[rewrite W;apply branch_offset_step|split;[change(w2n heap_limit) with 2952790016 in Floor;change(dimword 64) with 18446744073709551616;lia|split]].
- rewrite W;intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;lia.
- intros(N & T & Long);destruct(Fields N) as (Tag & Len).
assert(Tg:child_tag s(child i)=tag i) by(unfold child_tag;rewrite Tag;reflexivity).
rewrite Tg in T;assert(Ln:child_length s(child i)=len i) by(unfold child_length;rewrite(Len T);reflexivity).
rewrite Ln in Long;destruct(Hash i Small (conj N(conj T Long))) as (D & Size & Sep).
exists hp,st,pad;rewrite Ln;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:try solve[intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;lia].
Qed.
End Qz435.

Module Qz436.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz159 Qz3de Qz3df Qz3e1 Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Definition measure_child_expr:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma measure_slot_read {F} (s:state 64 F) node i child:
has_word s(strlit "node")node ->has_word s(strlit "i")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s measure_child_expr=Some(ValWord child).
Proof.
intros N J D Cell.
set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(slot_address node i))).
{ unfold addr;cbn [eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some(ValWord child));cbn [eval];rewrite A.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
Lemma measure_slot_step {F} (s t:state 64 F) i n child:code s=guest_table ->
has_word s(strlit "i")(n2w i) ->has_word s payload_key(n2w n) ->
eval s measure_child_expr=Some(ValWord child) ->evaluate(child_size_step,s)=(None,t) ->
has_word t(strlit "i")(n2w(i+1)) /\has_word t payload_key(n2w(n+w2n(reference_width s child))).
Proof.
intros C Id Len Child E;destruct(normal_bind _ _ _ _ _ _ _ E)
as (vs & b & ls & rt & val & z & u & A & L & Call & Run & ->).
change(extra.OPT_MMAP(eval s)[measure_child_expr]=Some vs) in A;cbn [extra.OPT_MMAP] in A;rewrite Child in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_ref_len")=Some([(strlit "child",One)],(function_body guestFn_node_ref_len,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (m & [= <-] & Key & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st) in Call end.
pose proof(measured_reference_model start z child (child_tag s child)(child_length s child) val C Key (identify_word _)(identify_word _) Call) as Ret.
change(val=ValWord(reference_width s child)) in Ret;rewrite Ret in Run.
set(k:=w2n(reference_width s child));assert(W:n2w k=reference_width s child) by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(sequence_normal _ _ _ _ Run) as (mid & Update & Inc).
assert(P:has_word entry payload_key(n2w n) /\has_word entry(strlit "rl2")(n2w k) /\has_word entry(strlit "i")(n2w i)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite W;auto. }
destruct P as (Nn & Mm & Ii);pose proof(payload_add entry mid _ n k Nn Mm Update) as Sum.
assert(Im:has_word mid(strlit "i")(n2w i)).
{ unfold has_word;lazymatch type of Update with evaluate(?p,_)=_=>rewrite(framed_sound(strlit "i") p eq_refl _ _ _ Update I) end;exact Ii. }
split.
- apply leave_word;[discriminate|].
lazymatch type of Inc with evaluate(?p,_)=_=>pose proof(counter_effect_sound(strlit "i") p 1 eq_refl mid _ Im) as Adv end;rewrite Inc in Adv;cbn [effect_post] in Adv;rewrite word_add_n2w in Adv;exact Adv.
- apply leave_word;[discriminate|].
unfold has_word;lazymatch type of Inc with evaluate(?p,_)=_=>rewrite(framed_sound payload_key p eq_refl _ _ _ Inc I) end;exact Sum.
Qed.
End Qz436.

Module Qz437.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import Qz436 Qz3df Qz3e1.
Theorem exact_branch_measure {F} (s t:state 64 F) frame node child tag len base i:
let width:=slot_width child tag len in let offset:=branch_offset width base in
branch_reads frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->
mapped s ->holds frame(memory s) ->i<=16 ->has_word s(strlit "node")node ->
has_word s(strlit "i")(n2w i) ->has_word s payload_key(n2w(offset i)) ->
evaluate(child_size_loop,s)=(None,t) ->has_word t payload_key(n2w(offset 16)).
Proof.
intros width offset Reads Domain;remember(16-i) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i Fuel M Own Bound Node Id P Run;change(evaluate(While scan_guard child_size_step,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s scan_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold scan_guard,named;cbn [eval];rewrite Id;cbn [ValWord asm.word_cmp].
destruct(i<?16) eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?i mod 18446744073709551616)=false /\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16) by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16) eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(child_size_step,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound child_size_step eq_refl _ _ _ Step) as Exit;destruct r;contradiction || discriminate Run. }
pose proof(modeled_slot (dec_clock s) frame node child tag len i Reads Own Small) as Eq.
destruct(Reads _ Own i Small) as (Ptr & _).
assert(Ch:eval (dec_clock s) measure_child_expr=Some(ValWord(child i))).
{ apply(measure_slot_read (dec_clock s) node i _ Node Id);[change(memaddrs s(slot_address node i));rewrite(proj2 M);apply Domain;exact Small|exact Ptr]. }
destruct(measure_slot_step (dec_clock s) u i (offset i) (child i)(proj1 M) Id P Ch Step) as [Iu Pu].
rewrite Eq in Pu;change(has_word u payload_key(n2w(offset i+width i))) in Pu.
assert(O:offset(i+1)=offset i+width i) by apply branch_offset_step;rewrite <-O in Pu.
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") child_size_step eq_refl _ _ _ Step Logic.I);exact Node).
assert(Read:@preserves_data F child_size_step).
{ apply(length_reader_sound (reader_env scan_readers)(checked_readers_sound scan_readers ltac:(vm_compute;reflexivity)));vm_compute;reflexivity. }
pose proof(f_equal fst(Read (dec_clock s) u None (proj1 M) Step)) as Mem.
change(memory u=memory s) in Mem.
exact(IH (16-(i+1)) ltac:(lia) u t (i+1) eq_refl (mapped_preserved _ _ _ _ Step M) ltac:(rewrite Mem;exact Own) ltac:(lia) Nu Iu Pu Run).
- apply N.ltb_ge in Active;assert(i=16) by lia;subst i;injection Run as <-;exact P.
Qed.
End Qz437.

Module Qz438.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Open Scope N_scope.

Import Qzaf Qz119 Qzfc.
Import Qz124.
Import Ast.
Import Qz125 Qzed Qz117 Qz116.
Import Qz1ec Qzad Qz104.
Local Opaque guest_table.
Import Qz1ed Qz1f2.
Import Qz1f3.
Import Qz1f4.
Import Qz1f5 Qz1f0.






Import Qz2ab Qz3cd.


Lemma globals_give_arenas {F} (a b:state 64 F): globals a=globals b -> guest_arenas a -> guest_arenas b.
Proof.
intros G (hp & fp & sp & P & O);exists hp,fp,sp;split;[unfold arena_pointers in *;rewrite <-G;exact P|exact O].
Qed.
End Qz438.

Module Qz439.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Definition branch_output:=Dec(strlit "j") One(panLang.Const(n2w 0))
(Seq reference_write_loop (emit_value(strlit "w5")(leaf_field 160)(leaf_field 168))).


Definition branch_value_sources (node value vlen a:word64):=
In a[(node+n2w 160)%w;(node+n2w 168)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value).
Theorem branch_output_effect {F} (s t:state 64 F) frame floor st pad node buf offset value vlen vf:
@branch_slot_layout F frame floor st pad node buf offset ->
mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w(offset 0)) ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame buf ->w2n buf+offset 16+string_width vlen vf<=w2n heap_limit ->
w2n vlen+9<dimword 64 ->evaluate(branch_output,s)=(None,t) ->
has_word t offset_key(n2w(offset 16+string_width vlen vf)) /\guest_arenas t /\workspace_layout t floor st pad /\holds frame(memory t).
Proof.
intros Layout M A W Own Node B O V L First Sources Outside Room Size Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (x & fin & [= <-] & Body & ->).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s) in *.
destruct(sequence_normal _ _ _ _ Body) as (u & Loop & Last).
assert(K:has_word start(strlit "node")node /\has_word start(strlit "buf")buf /\has_word start(strlit "j")(n2w 0) /\has_word start offset_key(n2w(offset 0))).
{ unfold start,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Bu & J & Off).
destruct(all_branch_references start u frame floor st pad node buf offset 0 Layout M A W Own ltac:(lia) Nd Bu J Off Loop) as (End & Au & Wu & Ou).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") reference_write_loop eq_refl start u None Loop Logic.I);exact Nd).
assert(Bu':has_word u(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound(strlit "buf") reference_write_loop eq_refl start u None Loop Logic.I);exact Bu).
pose proof(evaluate_invariants _ _ _ _ Loop) as (D & _ & Endian & _).
assert(Fld:forall i,In i[160;168] ->eval u(leaf_field i)=eval s(leaf_field i)).
{ intros i Inp;apply(leaf_field_frame s u node _ Node Nu D);apply(Sources _ Ou);left;destruct Inp as [<-|[<-|[]]];cbn;auto. }
assert(Fir:first_at u value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s u _ _ _ D Endian);[apply(Sources _ Ou);right;auto|exact First]. }
assert(R:w2n buf+offset 16+128<dimword 64) by(change(w2n heap_limit) with 2952790016 in Room;change(dimword 64) with 18446744073709551616;lia).
destruct(emit_value_interval u fin (strlit "w5")(leaf_field 160)(leaf_field 168) buf _ _ _ _ ltac:(discriminate) (mapped_preserved _ _ _ _ Loop M) Bu' End (eq_trans(Fld 160 ltac:(cbn;auto)) V) (eq_trans(Fld 168 ltac:(cbn;auto)) L) Fir R Size Last) as (Final & G & Range).
split;[apply leave_word;[discriminate|exact Final]|].
split;[apply(globals_give_arenas u fin (eq_sym G) Au)|split].
- change(workspace_layout fin floor st pad);unfold workspace_layout;rewrite G;exact Wu.
- apply(holds_local frame (memory u) (memory fin));[intros a Live;apply Range;specialize(Outside a Live);lia|exact Ou].
Qed.
End Qz439.

Module Qz43a.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Definition branch_metadata (node:word64) (child tag:N->word64) a:=
exists i,i<16 /\ (a=slot_address node i \/
(child i<>n2w 0 /\ (a=child i \/(tag i<>n2w 0 /\a=(child i+n2w 16)%w)))).
Definition branch_live node child tag value vlen a:=
branch_metadata node child tag a \/branch_value_sources node value vlen a \/w2n heap_limit<=w2n a.
Definition saved_branch_cells (m:word_heap) (node:word64)(child tag:N->word64)(value vlen:word64):heap_assertion.
Proof.
refine {|cells:=branch_live node child tag value vlen;
holds:=fun other=>forall a,branch_live node child tag value vlen a ->other a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Lemma saved_branch_reads m node child tag len value vlen:
(forall i,i<16 ->m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i)))) ->
branch_reads(saved_branch_cells m node child tag value vlen) node child tag len.
Proof.
intros Table other Holds i Small;destruct(Table i Small) as (Slot & Child).
assert(Keep:forall a,(a=slot_address node i \/child i<>n2w 0 /\(a=child i \/tag i<>n2w 0 /\a=(child i+n2w 16)%w)) ->other a=m a).
{ intros a Here;apply Holds;left;exists i;auto. }
split;[rewrite Keep by auto;exact Slot|intros Present;destruct(Child Present) as (T & L);split].
- rewrite Keep by auto;exact T.
- intros Tagged;rewrite Keep by auto 6;apply L;exact Tagged.
Qed.
Lemma saved_branch_outside m node child tag value vlen hp:
(forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->w2n a+8<=w2n hp) ->
outside_packet(saved_branch_cells m node child tag value vlen)hp.
Proof. intros Before a [Meta|[Source|High]];[left;apply Before;auto|left;apply Before;auto|right;exact High]. Qed.
End Qz43a.

Module Qz43b.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Theorem branch_buffer_effect {F} (s t:state 64 F) frame floor st pad node buf payload offset value vlen vf ret:
@branch_slot_layout F frame floor st pad node buf offset ->offset 0=header_width payload ->
mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 3) ->has_word s(strlit "buf")buf ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame buf ->w2n buf+header_width payload<=w2n heap_limit ->
w2n buf+offset 16+string_width vlen vf<=w2n heap_limit ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\
memory t(node+n2w 16)%w=panSem.Word(n2w(offset 16+string_width vlen vf)) /\holds frame(memory t).
Proof.
intros Layout Zero Map Arena Work Own Node Kind Buf Hl Pay Ptr Len First Sources Outside HeaderRoom Room Size C8 C16 E.
assert(R:w2n buf+128<dimword 64) by(change(w2n heap_limit) with 2952790016 in HeaderRoom;change(dimword 64) with 18446744073709551616;lia).
destruct(seq_return_after fill_header_call _ s t ret (fun a b v R=>ordinary_or_raise_sound fill_header_call eq_refl a b (Some(panSem.Return v)) R) E) as (u & Header & Rest).
destruct(fill_header_frame s u buf payload (proj1 Map) Buf Pay ltac:(lia) Header) as (L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off) in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;
destruct(seq_return_after p _ entry fin ret (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) Body) as (mid & Choose & Publish) end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry(strlit "buf")buf /\has_word entry offset_key(n2w(offset 0))).
{ unfold entry,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Zero;auto. }
destruct Keys as (N & K & B & Off).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame (memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header) as (D & _ & Byte & _).
assert(Same:forall a,branch_value_sources node value vlen a ->memory entry a=memory s a) by(exact(Sources _ Owned)).
assert(Fld:forall i,In i [160;168] ->eval entry(leaf_field i)=eval s(leaf_field i)).
{ intros i I;apply(leaf_field_frame s entry node i Node N D);apply Same;left;destruct I as [<-|[<-|[]]];cbn;auto. }
assert(Fir:first_at entry value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s entry _ _ _ D Byte);[apply Same;right;auto|exact First]. }
rewrite evaluate_eqn in Choose;cbn [evaluate_body eval] in Choose;rewrite K in Choose.
change(evaluate(branch_output,entry)=(None,mid)) in Choose.
assert(WorkE:workspace_layout entry floor st pad) by(unfold workspace_layout;change(globals entry) with(globals u);rewrite G;exact Work).
destruct(branch_output_effect entry mid frame floor st pad node buf offset value vlen vf Layout
(mapped_preserved _ _ _ _ Header Map)(globals_give_arenas s entry (eq_sym G) Arena) WorkE Owned N B Off
(eq_trans(Fld 160 ltac:(cbn;auto)) Ptr)(eq_trans(Fld 168 ltac:(cbn;auto)) Len) Fir
ltac:(intros m OK a Src;rewrite(Same a Src);apply(Sources _ OK _ Src)) Outside Room Size Choose) as (Written & _ & _ & Kept).
assert(NM:has_word mid(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") branch_output eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:has_word mid(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound(strlit "buf") branch_output eq_refl _ _ _ Choose Logic.I);exact B).
destruct(publish_rlp_effect mid fin node buf _ ret NM BM Written Publish) as (-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame (memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End Qz43b.

Module Qz43c.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.

Theorem fill_packet_reservation {F} (s t:state 64 F) hp fp sp payload st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(fill_buffer,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in let floor:=w2n hp+bytes in
exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\locals entry=locals s |+ (strlit "buf",ValWord hp) /\
mapped entry /\guest_arenas entry /\workspace_layout entry floor st pad /\floor<=w2n heap_limit /\
memory entry=memory s /\be entry=be s.
Proof.
intros Map P Ord St Pad Hl Pay PS E bytes floor.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & ->).
assert(Add:eval s fill_bytes=Some(ValWord(n2w bytes))).
{ unfold fill_bytes;cbn [eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(header_width payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload) at 2;rewrite word_add_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Add in A;injection A as <-.
rewrite(proj1 Map) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 Map) P Ord L Alloc) as (-> & Space & Pz & Oz & Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc) as (_ & _ & BE & _).
pose proof(mapped_preserved _ _ _ _ Alloc Map) as Mz.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (m & [= <-] & Key & ->).
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z (n2w bytes) _ (proj1 Map) Key Alloc) as (p & Gp & _ & Limit & V & _ & G).
injection V as <-.
assert(Small:bytes<dimword 64) by(unfold bytes;pose proof(header_width_bounds payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|split]]]].
- exists (Qz9b.heap_next hp(n2w bytes)),fp,sp;split;assumption.
- assert(W:workspace_layout entry floor st pad).
{ unfold workspace_layout;change(globals entry) with(globals z);rewrite G;cbn [set_locals dec_clock globals].
split;[exists(Qz9b.heap_next hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|unfold floor;lia]|rewrite !FLOOKUP_UPDATE;auto]. }
split;[exact W|split;[unfold floor;lia|split;assumption]].
Qed.
End Qz43c.

Module Qz43d.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Lemma slot_prefix_base width base k:slot_prefix width base k=base+slot_prefix width 0 k.
Proof. induction k;cbn [slot_prefix];lia. Qed.
Lemma slot_prefix_monotone width base j k:(j<=k)%nat ->
slot_prefix width base j<=slot_prefix width base k.
Proof. intros H;induction H;[lia|cbn [slot_prefix];lia]. Qed.
Theorem measured_packet_room width base buf floor:
w2n (buf:word64)+base+branch_offset width 0 16<=floor ->
forall i,i<16 ->w2n buf+branch_offset width base i+width i<=floor.
Proof.
intros Room i Small;
replace(w2n buf+branch_offset width base i+width i) with(w2n buf+branch_offset width base(i+1)) by(rewrite branch_offset_step;lia).
unfold branch_offset in *;rewrite slot_prefix_base.
assert(N.to_nat(i+1)<=N.to_nat 16)%nat by lia.
pose proof(slot_prefix_monotone width 0 _ _ H);lia.
Qed.
End Qz43d.

Module Qz43e.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz417 Qz3f2 Qz3df Qz2e9 Qz3fc Qz163.
Theorem header_measure_entry {F} (s t:state 64 F) payload ret:
mapped s ->has_word s(strlit "payload")payload ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
exists entry fin:state 64 F,evaluate(fill_buffer,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
locals entry=locals s |+ (strlit "hl",ValWord(n2w(header_width payload))) /\mapped entry /\
globals entry=globals s /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Pay E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map) in L.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (w & [= <-] & Arg & ->).
assert(Pure:@preserves_data F(function_body guestFn_rlp_list_header_len)).
{ apply(arithmetic_body_sound (arithmetic_function 4) (arithmetic_functions_sound 4));vm_compute;reflexivity. }
pose proof(Pure (set_locals ls(dec_clock s)) z _ (proj1 Map) Measure) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl.
change(memory z=memory s) in Mem;change(globals z=globals s) in Gl.
pose proof(exact_list_length (set_locals ls(dec_clock s)) z payload rv (proj1 Map) Arg Measure) as ->.
pose proof(mapped_preserved _ _ _ _ Measure Map) as Mz;pose proof(evaluate_invariants _ _ _ _ Measure) as (D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]];auto.
Qed.
End Qz43e.

Module Qz43f.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.

Import Qz43b Qz43c Qz43d.
Theorem allocated_branch_packet {F} (s t:state 64 F) frame node hp fp sp payload st pad child tag len value vlen vf ret:
let width:=slot_width child tag len in let sz:=branch_offset width 0 16 in
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 3) ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->w2n payload=sz+string_width vlen vf ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(fill_buffer,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Hl Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(fill_packet_reservation s t hp fp sp payload st pad ret M P Ord StG Pg Hl Pay Size Run) as
(entry & fin & Body & Out & Loc & Me & Ae & Work & Limit & Mem & Byte).
set(hw:=header_width payload);set(offset:=branch_offset width hw).
assert(E0:offset 0=hw) by reflexivity.
assert(E16:offset 16=hw+sz) by(unfold offset,sz,branch_offset;apply slot_prefix_base).
assert(K:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry(strlit "buf")hp /\has_word entry(strlit "hl")(n2w hw) /\has_word entry(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto 6. }
destruct K as (N & K & B & H & PayE).
assert(D:memaddrs entry=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:first_at entry value vlen vf) by(apply(first_at_frame s entry _ _ _ D Byte);[rewrite Mem;reflexivity|exact First]).
set(floor:=w2n hp+bytes).
assert(Layout:@branch_slot_layout F frame floor st pad node hp offset).
{ apply(branch_layout_from_cells frame floor st pad node hp hw child tag len);try assumption.
- unfold floor;lia.
- apply measured_packet_room;change(w2n hp+hw+sz<=floor);unfold floor,bytes,hw;lia. }
assert(OutSize:offset 16+string_width vlen vf=bytes) by(unfold bytes;rewrite E16;unfold hw;lia).
destruct(branch_buffer_effect entry fin frame floor st pad node hp payload offset value vlen vf ret Layout E0 Me Ae Work
ltac:(rewrite Mem;exact Own) N K B H PayE (eq_trans(Field 160)V)(eq_trans(Field 168)L) Fir
ltac:(rewrite Mem;exact Sources) Outside ltac:(unfold bytes in *;lia) ltac:(rewrite <-N.add_assoc,OutSize;exact Limit) Len C8 C16 Body) as (-> & C & Sz & Fr).
rewrite OutSize in Sz;rewrite Out;auto 7.
Qed.
End Qz43f.
