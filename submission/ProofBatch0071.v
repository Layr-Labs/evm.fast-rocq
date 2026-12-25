From Candidate Require Import ProofBatch0004 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0028 ProofBatch0045 ProofBatch0003 ProofBatch0021 ProofBatch0002 ProofBatch0032 ProofBatch0038 ProofBatch0011 ProofBatch0010 ProofBatch0031 ProofBatch0070 ProofBatch0040 ProofBatch0043 ProofBatch0048 ProofBatch0042 ProofBatch0027 ProofBatch0044 ProofBatch0036 ProofBatch0034 ProofBatch0029 ProofBatch0023 ProofBatch0039 ProofBatch0025 ProofBatch0058 ProofBatch0024 ProofBatch0006 ProofBatch0035 ProofBatch0059 ProofBatch0022 ProofBatch0052 ProofBatch0030 ProofBatch0053 ProofBatch0050 ProofBatch0054 ProofBatch0060 ProofBatch0063 ProofBatch0051 ProofBatch0001 ProofBatch0066 ProofBatch0061 ProofBatch0062 ProofBatch0037 ProofBatch0012 ProofBatch0056 ProofBatch0055 ProofBatch0049 ProofBatch0067 ProofBatch0046 ProofBatch0041 ProofBatch0013 ProofBatch0015 ProofBatch0016 ProofBatch0017 ProofBatch0019 ProofBatch0020 ProofBatch0008 ProofBatch0026 ProofBatch0057 ProofBatch0065 ProofBatch0005 ProofBatch0069 ProofBatch0009.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith FunctionalExtensionality PropExtensionality.

Module Qz1600.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Definition bloom_digest_call := discard "keccak256"[loc "entry";loc "n";loc "h"].
Lemma bloom_digest_frame {F}(s t:state 64 F) st pad front dst n:
mapped s ->keccak_scratch_layout s st pad front ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(bloom_digest_call,s)=(None,t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M (St & Pad & Al & Ap & Sp & Pf) Nn Out Fit Room Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry z st pad dst n val (proj1 M) St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia) ltac:(pose proof(w2n_lt front);lia) Room Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem add_to_bloom_frame {F}(s t:state 64 F) hp bloom st pad front n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "n")(n2w n) ->n<dimword 64 ->has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bloom ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(hash_mark_binding _ _ _ hp ret M Heap Run)as(b & fin & Mb & Lb & Data & Alloc & End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Gb;exact Heap).
destruct(exact_allocate_binding b fin (strlit "h")(Const(n2w 32)) _ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl Alloc)as(c & last & Mc & Lc & Mem & Hc & Room & Top & Body & Last & _ & Gc).
destruct(returning_sequence bloom_digest_call _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Nc:has_word c(strlit "n")(n2w n))by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:has_word c(strlit "bloom")bloom)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:has_word c(strlit "h")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(bloom_digest_frame c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in *;pose proof(w2n_lt heap_limit);lia) Hash)as W.
assert(Bu:has_word u(strlit "bloom")bloom)by(unfold has_word;rewrite(framed_sound(strlit "bloom")bloom_digest_call eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->).
set(head:=set_var(strlit "idx")idx u)in *;assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(seq_return_after (While bloom_guard bloom_bits) _ head z ret (fun a b w E=>byte_flow_sound (While bloom_guard bloom_bits) eq_refl a b _ E) Both)as(v & Loop & Tail2).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail2)as(e & Release & R).
pose proof(mapped_preserved _ _ _ _ Hash Mc)as Mu;pose proof(mapped_preserved _ head _ _ Loop Mu)as Mv.
pose proof(release_mark_memory v e (proj1 Mv) Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(bloom_loop_frame head v bloom Bh Cap Loop a Older);change(memory u a=memory s a);rewrite W,Mem by assumption;exact(f_equal(fun x=>fst x a)Data).
Qed.
End Qz1600.

Module Qz1601.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Lemma stored_bloom_mark {F}(s t:state 64 F) hp:has_word s(strlit "mark")hp ->
evaluate(While bloom_guard bloom_bits,s)=(None,t) ->has_word t(strlit "mark")hp.
Proof.
intros H;apply(normal_while_invariant(fun u=>has_word u(strlit "mark")hp) bloom_guard bloom_bits eq_refl (fun _ I=>I));[|exact H].
intros u v U E;pose proof(counter_effect_sound(strlit "mark")bloom_bits 0 eq_refl u hp U)as Keep;rewrite E in Keep;cbn [effect_post]in Keep;rewrite(proj1 WORD_ADD_0)in Keep;exact Keep.
Qed.
Theorem add_to_bloom_restores_heap {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t hp.
Proof.
intros M H Fit Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & Args & Look & Mark & Alloc & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Mark with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),en)=(Some(panSem.Return val),mid))in Mark end.
rewrite evaluate_eqn in Mark;cbn [evaluate_body eval set_locals dec_clock set_clock globals]in Mark;unfold heap_ptr_at in H;rewrite H in Mark;destruct(_<=?_)in Mark;[injection Mark as <- <-|discriminate Mark].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mk:has_word b(strlit "mark")hp)by(unfold b;at_words).
destruct(exact_allocate_binding b last (strlit "h")(Const(n2w 32)) _ 32 hp ret M H Fit ltac:(vm_compute;reflexivity) eq_refl Alloc)as(c & fin & Mc & Lc & _ & _ & _ & _ & Body & _ & G & _).
assert(Kc:has_word c(strlit "mark")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;exact Mk).
destruct(returning_sequence bloom_digest_call _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Ku:has_word u(strlit "mark")hp)by(unfold has_word;rewrite(framed_sound(strlit "mark")bloom_digest_call eq_refl _ _ _ Hash Logic.I);exact Kc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->);set(head:=set_var(strlit "idx")idx u)in *.
assert(Kh:has_word head(strlit "mark")hp)by(unfold head;at_words).
destruct(seq_return_after (While bloom_guard bloom_bits) _ head z ret (fun a b w E=>byte_flow_sound (While bloom_guard bloom_bits) eq_refl a b _ E) Both)as(v & Loop & Tail2).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail2)as(e & Rel & R).
pose proof(mapped_preserved _ _ _ _ Hash Mc)as Mu;pose proof(mapped_preserved _ head _ _ Loop Mu)as Mv.
destruct(release_mark_effect v e hp (proj1 Mv)(stored_bloom_mark head v hp Kh Loop) Rel)as(_ & _ & Store).
pose proof(return_state _ _ _ _ R)as ->;unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;change(FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp));rewrite Store,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma returned_bloom_sponge {F}(s t:state 64 F) st pad front ret:code s=guest_table ->
keccak_scratch_layout s st pad front ->evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
keccak_scratch_layout t st pad front.
Proof.
intros C (St & Pad & Bounds) Run;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(A & B).
pose proof(run_keeps_key _ _ A (function_body guestFn_add_to_bloom,s) C eq_refl _ _ Run)as S.
pose proof(run_keeps_key _ _ B (function_body guestFn_add_to_bloom,s) C eq_refl _ _ Run)as P.
unfold keccak_scratch_layout;rewrite S,P;auto.
Qed.
End Qz1601.

Module Qz1602.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Import Qz1601 Qz3bc.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n heap_limit.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n addr+8<=w2n hp.
Hypothesis Olow:w2n addr+8<=w2n out.
Definition bloom_inv (s:state 64 F):=mapped s /\has_word s(strlit "out")out /\heap_ptr_at s hp /\
keccak_scratch_layout s st pad front /\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(leave_local s t k).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[apply leave_word;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & _ & Tail & ->);apply bloom_leave;[exact K|apply(Step _ _ (bloom_set _ _ _ K Inv) Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(seq_done _ _ _ _ Run)as(u & A & B);exact(Q _ _ (P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(normal_while_invariant bloom_inv g p Safe (fun _ H=>H) Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(assignment_state _ _ _ _ Run)as(v & _ & ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t (M & O & H & S & W) Call;pose proof(mapped_preserved _ _ _ _ Call M)as Mt.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(function_body guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(B:has_word entry(strlit "bloom")out)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(add_to_bloom_restores_heap entry z hp val M H Hi Run)|split;[exact(returned_bloom_sponge entry z st pad front val (proj1 M) S Run)|]]]].
exact(eq_trans(add_to_bloom_frame entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(function_body guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn [first_loop function_body guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem logs_bloom_frame {F}(s t:state 64 F) hp out st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "out")out ->w2n out<=heapEnd ->
evaluate(function_body guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->w2n addr+8<=w2n out ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(returning_sequence(dynamic_clear(loc "out")(Const(n2w 256))) _ _ _ _ eq_refl Run)as(u & Clear & Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i & z2 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_return_after bloom_rows _ head z2 ret (fun a b w E=>byte_flow_sound bloom_rows eq_refl a b _ E) Both)as(v & Loop & Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Bh:has_word head(strlit "out")out)by(unfold head,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:heap_ptr_at head hp)by(change(heap_ptr_at u hp);unfold heap_ptr_at;rewrite G;exact H).
assert(Sh:keccak_scratch_layout head st pad front)by(change(keccak_scratch_layout u st pad front);unfold keccak_scratch_layout;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;left;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End Qz1602.

Module Qz1603.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Definition log_rows := While(Cmp asm.Less(loc "i")(loc "n"))log_entry_body.
Definition row_cursor {F}(s t:state 64 F)base:=mapped t /\exists next,has_word t(strlit "q")next /\
base<=w2n next<=heapEnd+49 /\globals t=globals s /\older_words s t base.
Theorem completed_log_rows {F}(s t:state 64 F) q:
mapped s ->has_word s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(log_rows,s)=(None,t) ->row_cursor s t (w2n q).
Proof.
intros M Q Fit;apply(normal_while_invariant(fun u=>row_cursor s u (w2n q)) _ log_entry_body).
- reflexivity.
- intros;assumption.
- intros u v(Mu & p & P & Bound & G & Old) Run.
destruct(completed_log_row u v p Mu P (proj2 Bound) Run)as(next & N & Range & Gv & Mem).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|exists next;split;[exact N|split;[lia|split;[congruence|]]]].
intros a A;rewrite Mem by lia;exact(Old a A).
- split;[exact M|exists q;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
Definition finish_logs:=DecCall(strlit "total")One(strlit "rlp_finish_list")[loc "dst";loc "q"](panLang.Return(loc "total")).
Theorem encoded_logs_range {F}(s t:state 64 F) dst ret:
mapped s ->has_word s(strlit "dst")dst ->w2n dst<=heapEnd+40 ->
evaluate(function_body guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->
exists size,1<=size /\w2n dst+size<=heapEnd+49 /\ret=ValWord(n2w size) /\globals t=globals s /\older_words s t (w2n dst).
Proof.
intros M D Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q & z2 & Read & Run3 & ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in * end.
assert(Du:has_word u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(increment_eval _ _ _ _ Du)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i & z3 & _ & Run4 & ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq log_rows finish_logs,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(seq_return_after log_rows finish_logs head z3 ret (fun a b w E=>byte_flow_sound log_rows eq_refl a b _ E) Run4)as(v & Loop & Tail).
assert(Dh:has_word head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:has_word head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply frame_slot_offset;lia).
destruct(completed_log_rows head v base M Q ltac:(lia) Loop)as(Mv & endp & E & Bound & Gv & Mem).
assert(Dv:has_word v(strlit "dst")dst)by(unfold has_word;rewrite(framed_sound(strlit "dst")log_rows eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & R & ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:has_word entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry mid dst payload val Mv De Ee ltac:(lia) Call)as(-> & G & W).
set(size:=header_width(n2w payload)+payload)in *.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn [eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return _ _ _ _ _ Result R)as(-> & ->).
pose proof(header_width_bounds(n2w payload));exists size;split;[unfold size;lia|split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(left;lia);apply Mem;lia.
Qed.
End Qz1603.

Module Qz1604.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz1603 Qz362 Qz88a.
Definition tag_byte_addr:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Lemma optional_receipt_tag {F} g val yes no (s t:state 64 F) buf ret:
has_word s(strlit "start")(buf+n2w 1)%w ->
evaluate(Seq(If g(Seq(StoreByte tag_byte_addr val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\older_words s t (w2n buf).
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn [evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(after_byte_store _ _ _ _ _ _ Body)as(u & Put & R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s tag_byte_addr=Some(ValWord buf))by(unfold tag_byte_addr;cbn [eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(byte_write_range _ _ _ _ buf (w2n buf) 1 D ltac:(lia) Put)as(_ & Gl & W);split;[exact Gl|intros a Low;apply W;left;exact Low].
- destruct(seq_done _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn [evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Definition receipt_bloom_write:=width_call(strlit "rlp_encode_bytes")[loc "p";loc "bloom";Const(n2w 256)].
Definition receipt_logs_write:=width_call(strlit "encode_logs")[loc "p";loc "logs"].
Lemma receipt_logs_call {F}(s t:state 64 F) p:
mapped s ->has_word s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(receipt_logs_write,s)=(None,t) ->
exists size,has_word t(strlit "w")(n2w size) /\1<=size /\w2n p+size<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;destruct(eval s(loc "logs"))as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(function_body guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(encoded_logs_range entry z p val M D Fit Run)as(k & Lo & End & -> & G & W).
exists k;split;[at_words|split;[exact Lo|split;[exact End|split;[exact G|split;[exact W|]]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz1604.

Module Qz1605.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz1603 Qz362 Qz88a.
Import Qz1604.
Definition finish_receipt_tail(g yes no:exp 64):prog 64:=
Seq receipt_bloom_write(Seq(copy_width "p" "p")(Seq receipt_logs_write(Seq(copy_width "p" "p")
(Seq(finish_at "start" "p")(Seq(If g(Seq(StoreByte tag_byte_addr(loc "tx_type"))(panLang.Return yes))Skip)(panLang.Return no)))))).
Theorem finished_receipt_result {F}(s t:state 64 F) buf p g yes no ret:
mapped s ->has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(finish_receipt_tail g yes no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf yes no ret /\
(globals t=globals s /\older_words s t (w2n buf)).
Proof.
intros M S P Low Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returning_sequence receipt_bloom_write _ _ _ _ eq_refl Run)as(a & Bloom & Rest).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest)as(b & Inc & Tail).
destruct(receipt_data_call s a (loc "p")(loc "bloom")(Const(n2w 256)) p M P ltac:(lia) Bloom)as(n & Wa & N & End & Ga & A & La).
unfold string_frontier in End.
assert(Pa:has_word a(strlit "p")p)by(unfold has_word;rewrite La by discriminate;exact P).
pose proof(copy_width_effect "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in *.
assert(B:has_word b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply frame_slot_offset;lia).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(returning_sequence receipt_logs_write _ _ _ _ eq_refl Tail)as(c & Logs & Rest2).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest2)as(d & Inc2 & Tail2).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Bloom M).
destruct(receipt_logs_call b c pb Ma B ltac:(lia) Logs)as(k & Wc & K & Bound & Gc & C & Lc).
assert(Pc:has_word c(strlit "p")pb)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in *.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply frame_slot_offset;lia).
assert(D:has_word d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:has_word d(strlit "start")(buf+n2w 1)%w)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply frame_slot_offset;lia).
destruct(returning_sequence(finish_at "start" "p") _ _ _ _ eq_refl Tail2)as(e & Compact & Tag).
destruct(receipt_finish_call d e (loc "start")(loc "p")(buf+n2w 1)%w pd (mapped_preserved _ _ _ _ Logs Ma) Sd D ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Se:has_word e(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite Le by discriminate;exact Sd).
split.
{ intros -> -> Floor.
destruct(receipt_tag_result g (loc "tx_type") e t buf (n2w h) ret Se We Tag)as[Yes|No].
- exists buf,(h+1);split;[left;reflexivity|split;[lia|now rewrite word_add_n2w in Yes]].
- exists (buf+n2w 1)%w,h;split;[right;reflexivity|split;[lia|exact No]]. }
destruct(optional_receipt_tag _ _ _ _ e t buf ret Se Tag)as(Gt & W).
split;[exact(eq_trans Gt(eq_trans Ge(eq_trans Gc Ga)))|intros addr Old;rewrite W,Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia].
Qed.
End Qz1605.

Module Qz1606.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Import Qz1601 Qz3bc.
Import Qz1602 Qz1605.
Definition receipt_bloom_call:=discard "logs_bloom"[loc "logs";loc "bloom"].
Definition receipt_bloom_scope g y no:=DecCall(strlit "bloom") One(strlit "alloc")[Const(n2w 256)]
(Seq receipt_bloom_call (finish_receipt_tail g y no)).
Lemma receipt_bloom_scope_result {F}(s t:state 64 F) hp buf p st pad front g y no ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(receipt_bloom_scope g y no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf y no ret /\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n buf ->memory t addr=memory s addr).
Proof.
intros M H Fit S Start P Older Lo Bound Run.
destruct(exact_allocate_binding s t (strlit "bloom")(Const(n2w 256)) _ 256 hp ret M H Fit ltac:(vm_compute;reflexivity) eq_refl Run)as(b & fin & Mb & L & Mem & Hb & Room & Top & Body & Last & _ & G).
destruct(returning_sequence receipt_bloom_call _ _ _ _ eq_refl Body)as(u & Call & Tail).
assert(Ob:has_word b(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:has_word b(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:keccak_scratch_layout b st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Call Mb).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Bloom & _ & ->).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Ob in Args;destruct(FLOOKUP(locals b)(strlit "logs"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
destruct(finished_receipt_result _ fin buf p g y no ret Mu Sb Pb Lo Bound Tail)as(Result & _ & W);split;[exact Result|].
intros a High Low;rewrite Last,W by exact Low;change(memory z a=memory s a).
rewrite(logs_bloom_frame entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia) Bloom a High ltac:(lia) ltac:(lia));exact(f_equal(fun m=>m a)Mem).
Qed.
End Qz1606.

Module Qz1607.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Import Qz1601 Qz3bc.
Import Qz1602 Qz1605.
Import Qz1606 Qz15fd Qz1604.
Definition status_arm n:=Seq(StoreByte(loc "p")(Const(n2w n)))(Assign Local(strlit "w")(Const(n2w 1))).
Definition receipt_status g:=If g(status_arm 1)(status_arm 128).
Lemma status_write {F}(s t:state 64 F)g p:has_word s(strlit "p")p ->
evaluate(receipt_status g,s)=(None,t) ->
locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\older_words s t (w2n p).
Proof.
intros P Run;assert(Arm:forall n,evaluate(status_arm n,s)=(None,t) ->locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\older_words s t(w2n p)).
{ intros n E;destruct(seq_done _ _ _ _ E)as(u & Put & SetW);destruct(assignment_state _ _ _ _ SetW)as(v & [= <-] & ->).
destruct(byte_write_range (loc "p") _ _ _ p (w2n p) 1 P ltac:(lia) Put)as(L & G & W).
split;[cbn [set_var set_locals locals];now rewrite L|split;[exact G|intros a Low;apply W;left;exact Low]]. }
rewrite evaluate_eqn in Run;cbn [receipt_status evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Lemma join_normal_steps {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Definition receipt_fields guard g yes no:=Seq(receipt_status guard)(Seq(copy_width "p" "p")
(Seq(width_call(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])(Seq(copy_width "p" "p")(receipt_bloom_scope g yes no)))).
Theorem receipt_fields_result {F}(s t:state 64 F) buf hp st pad front guard g yes no ret:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf yes no ret /\
(forall a,w2n front<=w2n a ->w2n a+8<=w2n buf ->memory t a=memory s a).
Proof.
intros M H Room S St P Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(seq_return_after(receipt_status guard) _ _ _ _ (fun a b w E=>byte_flow_sound (receipt_status guard) eq_refl a b _ E) Run)as(u & Status & Tail).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail)as(v & Advance & Tail2).
destruct(status_write s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(returning_sequence(width_call(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"]) _ _ _ _ eq_refl Tail2)as(x & Word & Tail3).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail3)as(y & Inc & Scope).
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
destruct(receipt_bloom_scope_result y t hp buf _ st pad front g yes no ret (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout Sy Py (proj1 Room) ltac:(lia) ltac:(lia) Scope)as[Result Frame];split;[exact Result|].
intros a High Low;rewrite(Frame a High Low).
rewrite Area by(left;lia);apply W;lia.
Qed.
End Qz1607.

Module Qz1608.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Import Qz1601 Qz3bc.
Import Qz1602 Qz1605.
Import Qz1606 Qz15fd Qz1604.
Import Qz1607 Qz4f5 Qz380.
Definition receipt_alloc_size:=Op asm.Add[loc "bound";Const(n2w 400)].
Definition nonzero_receipt k:=Cmp asm.NotEqual(loc k)(Const(n2w 0)).
Definition typed_receipt_pair:=panLang.RStruct[tag_byte_addr;Op asm.Add[loc "w";Const(n2w 1)]].
Definition plain_receipt_pair:=panLang.RStruct[loc "start";loc "w"].
Theorem encoded_receipt_result {F}(s t:state 64 F) hp st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result hp typed_receipt_pair plain_receipt_pair ret /\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M H Fit S Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & _ & Look & Bound & Alloc & ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
assert(Size:exists w,eval b receipt_alloc_size=Some(ValWord w)).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc)as(vs' & pc' & ls' & sh' & val' & mid' & last' & A & _).
change(OPT_MMAP(eval b)[receipt_alloc_size]=Some vs')in A;cbn [OPT_MMAP]in A;destruct(eval b receipt_alloc_size)as[x|]eqn:E;[|discriminate A].
destruct(single_word_value b receipt_alloc_size x eq_refl E)as(w & ->);exists w;reflexivity. }
destruct Size as(size & Sz).
destruct(exact_allocate_binding b last (strlit "buf")receipt_alloc_size _ (w2n size) hp ret Mb Hb Fit (w2n_lt size) ltac:(rewrite n2w_w2n;exact Sz) Alloc)as(c & fin & Mc & Lc & Mcb & Hc & Room & Top & Body & Last & _ & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start & z & Read & Run1 & ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Read & Run2 & ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w & z2 & _ & Fields & ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair,head)=(Some(panSem.Return ret),z2))in Fields.
destruct(receipt_fields_result head z2 hp _ st pad front _ _ _ _ ret Mc Hc ltac:(lia) Layout A P Fields)as[Result Frame].
split;[exact Result|].
intros addr High Low;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr High Low).
change(memory c addr=memory s addr);rewrite Mcb;exact(f_equal(fun m=>m addr)Mem).
Qed.
Theorem encoded_receipt_frame {F}(s t:state 64 F) hp st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M H Fit S Run;exact(proj2(encoded_receipt_result s t hp st pad front ret M H Fit S Run)).
Qed.
End Qz1608.

Module Qz1609.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz318 Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.
Definition receipt_encoder_entry(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "logs_encoded_bound")|_=>false end.
Example receipt_encoder_observed:forallb(excluded_entry receipt_encoder_entry Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
End Qz1609.

Module Qz160a.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qze1 Qz42 Qz318 Qz44a Qz4f9.
Import Qz479 Qz60c Qz55 Qz31e.
Section LeafPrefix.
Variables (leaf_mark:prog 64->bool)(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint leaf_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else if mark p &&leaf_mark p then true else match p with
|Dec _ _ _ b=>leaf_prefix_check b
|Seq a b=>leaf_prefix_check a &&leaf_prefix_check b &&(excludes_site mark allow b ||invariant_check leaf callee a)
|If _ a b=>leaf_prefix_check a &&leaf_prefix_check b
|DecCall _ _ f _ b=>allow f &&callee f &&leaf_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Hypothesis childless:forall p,leaf_mark p=true ->forall (s u:state 64 F) q,~child_run p s q u.
Theorem leaf_prefix_sound p:leaf_prefix_check p=true ->forall s q t,code s=guest_table ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[leaf_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ C Safe At);congruence];
try(match type of Check with context[if ?test then _ else _]=>destruct test eqn:Marked end;
[apply andb_true_iff in Marked as(_ & Childless);destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & _)];[exact Init|exfalso;exact(childless _ Childless _ _ _ Edge)]|]);
try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(child_code _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st (set_var m val st) eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(excluded_reach mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(invariant_check_sound root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Paid) & Rest);inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End LeafPrefix.
End Qz160a.

Module Qz160b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz55 Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz318 Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.
Import Qz1059 Qz1609 Qze6 Qz4f5 Qzfe7 Qz1068 Qz160a Qz479 Qz60c Qz615 Qz50 Qz8c Qz9e Qz105a.
(* The receipt array word bo+32 from the message return to either receipt field store. *)
Definition field_store_mark (p:prog 64):=match p with panLang.Store _ (RField i (Var Local k))=>bool_decide(k=strlit "rc") &&(N.eqb i 0 ||N.eqb i 1)|_=>false end.
Definition outside_receipt f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_transaction"]).
Definition counter_store(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Global k;panLang.Const c])(Op _ _)=>bool_decide(k=strlit "bo") &&existsb(fun n=>bool_decide(c=n2w n))[0;8;16;48]
|_=>false end.
Definition pre_leaf p:=counter_store p ||field_store_mark p ||arithmetic_read_only receipt_reader p.
Definition pre_callee f:=receipt_reader f ||receipt_division f ||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"].
Example field_prefix_checked:
forallb(excluded_entry field_store_mark outside_receipt)(functions guestAst)=true /\
leaf_prefix_check field_store_mark field_store_mark outside_receipt pre_leaf pre_callee receipt_prefix=true /\
field_store_mark(panLang.Store(receipt_field_address false)(receipt_field_source false))=true /\
field_store_mark(panLang.Store(receipt_field_address true)(receipt_field_source true))=true /\
keeps_key(strlit "bo")outside_block_callers receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma counter_shape p:counter_store p=true ->exists n o args,
p=panLang.Store(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w n)])(Op o args) /\List.In n [0;8;16;48].
Proof.
unfold counter_store;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
intro K;apply andb_true_iff in K as[Kb Kc];apply bool_decide_spec in Kb;subst.
apply existsb_exists in Kc as(n & In & Kc);apply bool_decide_spec in Kc;subst.
eexists _,_,_;split;[reflexivity|exact In].
Qed.
Example encoder_entry_marked:receipt_encoder_entry(function_body guestFn_encode_receipt)=true.
Proof. vm_compute;reflexivity. Qed.
Example list_entry_marked:incorporation_factory(function_body guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma encoder_no_error {G}(u:state 64 G) args ls rt err v:code u=guest_table ->
Qz81.entry_call u (strlit "encode_receipt") args (function_body guestFn_encode_receipt) ls rt ->
evaluate(function_body guestFn_encode_receipt,set_locals ls(dec_clock u))<>(Some(Exception(strlit "EvmErr")err),v).
Proof.
intros Cu Enter E.
destruct checked_receipt_family as(Closed & Roots).
assert(Member:receipt_family_member(strlit "encode_receipt")=true)by(vm_compute;reflexivity).
pose proof(excluded_body _ _ Closed u _ args _ ls rt Cu Enter Member)as Good.
exact(closed_exception_free _ _ Closed (function_body guestFn_encode_receipt,set_locals ls(dec_clock u)) Cu Good err v E).
Qed.
Lemma field_store_typed {G}(s u:state 64 G) a e v:code s=guest_table ->reached receipt_prefix s (panLang.Store a e) u ->
field_store_mark(panLang.Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct e;try discriminate Mark;destruct e;try discriminate Mark;destruct v0;try discriminate Mark.
cbn [field_store_mark]in Mark;apply andb_true_iff in Mark as[K I];apply bool_decide_spec in K;subst.
apply orb_true_iff in I as[I|I];apply N.eqb_eq in I;subst.
- exact(typed_receipt_store s u receipt_first _ _ v C At eq_refl V).
- exact(typed_receipt_store s u receipt_second _ _ v C At eq_refl V).
Qed.
Section Field.
Context {F:Type}(s:state 64 F)(bo arr out:word 64).
Definition field_word(st:state 64 F):=memory st(bo+n2w 32)%w=panSem.Word arr.
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Old:w2n bo+88<=w2n out.
Hypothesis Fit:w2n out+96<=dimword 64.
Hypothesis Floor:pointer_property(above_floor(w2n out+96))s.
Hypothesis Sponge:receipt_sponge s out.
Hypothesis Front:w2n sponge_frontier<=w2n bo.
Lemma field_counter_leaf p:counter_store p=true ->preserves_phrase receipt_prefix s field_word p.
Proof.
intros K u r v At Live W _.
destruct(counter_shape p K)as(n & o0 & l0 & -> & In).
assert(Small:n<=48)by(cbn [List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Diff:n<>32)by(cbn [List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate).
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked)))) At))as Name.
rewrite Bo in Name.
unfold field_word in *;rewrite <-Live.
pose proof(gas_address_eval u (strlit "bo") bo n Name) as A;unfold gas_addr in A.
set(e:=Op o0 l0:exp 64)in *.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word u _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
Qed.

Lemma field_word_same(x y:state 64 F):memory_globals y=memory_globals x ->field_word x ->field_word y.
Proof. intros Eq;unfold field_word;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma word_below_out a:a=(bo+n2w 32)%w ->w2n a+8<=w2n out /\w2n sponge_frontier<=w2n a.
Proof. intros ->;rewrite frame_slot_offset by lia;lia. Qed.
Lemma field_list_invocation p args:calls_here p (strlit "lst_new") args ->preserves_invocation receipt_prefix s field_word p (strlit "lst_new") args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix s (function_body guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Re list_entry_marked)as(hp & Heap & Low & Limit).
unfold field_word in *;rewrite(fresh_list_keeps_cell en v hp r (bo+n2w 32)%w (path_mapped _ _ _ _ M Re) Heap Limit ltac:(pose proof(word_below_out _ eq_refl);lia) E).
exact Live.
Qed.
Lemma encoder_entry_keys en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
FLOOKUP(globals en)(strlit "keccak_st")=FLOOKUP(globals s)(strlit "keccak_st") /\FLOOKUP(globals en)(strlit "keccak_pad")=FLOOKUP(globals s)(strlit "keccak_pad").
Proof.
intros Re;split;[destruct(fixed_receipt_sponge (strlit "keccak_st") ltac:(cbn;auto))as(_ & Q & T)|destruct(fixed_receipt_sponge (strlit "keccak_pad") ltac:(cbn;auto))as(_ & Q & T)];exact(proj2(reached_keeps_key _ _ T _ s _ en (proj1 M) Q Re)).
Qed.
Lemma encoder_entry_layout en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros Re (S & P & Rest);destruct(encoder_entry_keys en Re)as(K1 & K2).
split;[rewrite K1;exact S|split;[rewrite K2;exact P|exact Rest]].
Qed.
Lemma encoder_entry_heap en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
exists hp,heap_ptr_at en hp /\w2n out+96<=w2n hp /\w2n hp<=w2n heap_limit.
Proof.
intros Re;destruct(observed_output_floor receipt_encoder_entry receipt_prefix s en (function_body guestFn_encode_receipt) _ receipt_encoder_observed (proj1 M) receipt_heap_track Floor Re encoder_entry_marked)as(hp & H & Low & Hi).
exists hp;auto.
Qed.
Lemma encoder_return_keeps en v rv:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),v) ->field_word en ->field_word v.
Proof.
intros Re E Live.
destruct(encoder_entry_heap en Re)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout en Re (proj2 Sponge))as Actual.
destruct(word_below_out _ eq_refl)as(Top & Bottom).
assert(Room:w2n(bo+n2w 32)%w+8<=w2n hp)by lia.
pose proof(encoded_receipt_frame en v hp _ _ _ rv (path_mapped _ _ _ _ M Re) H Hi Actual E (bo+n2w 32)%w Bottom Room)as Same.
unfold field_word in *;rewrite Same;exact Live.
Qed.
Lemma field_encoder_invocation p args:calls_here p (strlit "encode_receipt") args ->preserves_invocation receipt_prefix s field_word p (strlit "encode_receipt") args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached receipt_prefix s (function_body guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- exact(encoder_return_keeps _ v rv Re E Live).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(encoder_no_error u args ls rt err v Cu Enter E).
Qed.
Lemma field_division_invocation p f args:receipt_division f=true ->preserves_invocation receipt_prefix s field_word p f args.
Proof.
intros Div;unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *.
unfold field_word in *;rewrite <-Live.
refine(run_memory_cell b entry _ Cu _ (b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter) r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(excluded_reach _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem field_word_at_store:
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s field_word p (strlit "create_ether") args) ->
(forall p,field_store_mark p=true ->preserves_phrase receipt_prefix s field_word p) ->
forall high u,reached receipt_prefix s (panLang.Store(receipt_field_address high)(receipt_field_source high))u ->field_word s ->field_word u.
Proof.
intros Create Fields high u At Init.
destruct field_prefix_checked as(Closed & Check & Low & High & _).
refine(leaf_prefix_sound field_store_mark field_store_mark outside_receipt pre_leaf pre_callee receipt_prefix s field_word field_word_same _ _ Closed _ receipt_prefix Check s _ u (proj1 M) (reached_root _ _) Init At _).
- intros p Leaf;unfold pre_leaf in Leaf;destruct(counter_store p)eqn:K;[exact(field_counter_leaf p K)|].
destruct(field_store_mark p)eqn:Fm;[exact(Fields p Fm)|];change(false||false||arithmetic_read_only receipt_reader p=true)in Leaf;cbn [orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(arithmetic_read_only_sound _ receipt_read_env p Leaf w v r (path_code _ _ (proj1 M) _ _ Aw) Ev)as Data.
exact(field_word_same w v Data Live).
- intros p f args Allow Here;unfold pre_callee in Allow.
destruct(receipt_reader f)eqn:R.
{ intros w b ls rt r v Aw Live (vs & A & L & Tick) Ev Good.
pose proof(path_code _ _ (proj1 M) _ _ Aw)as Cw;rewrite Cw in L.
pose proof(receipt_read_env f R vs b ls rt L (set_locals ls(dec_clock w)) v r Cw Ev)as Data.
exact(field_word_same _ v Data Live). }
destruct(receipt_division f)eqn:Dv;[exact(field_division_invocation p f args Dv)|].
change(false||(false||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"])=true)in Allow;cbn [orb]in Allow;apply existsb_exists in Allow as(k & In & Ek);apply bool_decide_spec in Ek;subst f.
cbn [List.In]in In;destruct In as[<-|[<-|[<-|[]]]].
+ exact(Create p args Here).
+ exact(field_list_invocation p args Here).
+ exact(field_encoder_invocation p args Here).
- intros p Mark0 st w q Edge.
destruct p;try discriminate Mark0;inversion Edge.
- destruct high;assumption.
Qed.

Definition field_destinations:=forall a e w dst,reached receipt_prefix s (panLang.Store a e) w ->field_store_mark(panLang.Store a e)=true ->
field_word w ->eval w a=Some(ValWord dst) ->dst<>(bo+n2w 32)%w.
Lemma field_store_leaf:field_destinations ->forall p,field_store_mark p=true ->preserves_phrase receipt_prefix s field_word p.
Proof.
intros Dest p Mark w r v At Live E _.
destruct p;try discriminate Mark.
unfold field_word in *;rewrite <-Live.
destruct(eval w e)as[[[dst]| | ]|]eqn:A;try solve[rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A in E;injection E as _ <-;reflexivity].
destruct(eval w e0)as[val|]eqn:V;[|rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity].
destruct(field_store_typed s w e e0 val (proj1 M) At Mark V)as[x ->].
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A,V in E;cbn [ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V E)as(_ & _ & Keep);apply Keep.
intro Eq;apply(Dest e e0 w dst At Mark Live A);symmetry;exact Eq.
Qed.
Theorem field_word_to_store:
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s field_word p (strlit "create_ether") args) ->
field_destinations ->
forall high u,reached receipt_prefix s (panLang.Store(receipt_field_address high)(receipt_field_source high))u ->field_word s ->field_word u.
Proof. intros Create Dest;exact(field_word_at_store Create (field_store_leaf Dest)). Qed.
End Field.
End Qz160b.

Module Qz160c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* The create_ether frame lemmas of ReceiptAccountLeaves, generalised from saved_arena_packet to
   any frame whose cells lie in a window [lo, base+96): the nibble buffer and the storage key end
   at or below lo, the permanent sponge ends at or below lo, and the decoder/hash outputs and every
   fresh heap allocation start at or above base+96. *)
Definition frame_window (frame:heap_assertion)(lo hi:N):=forall a,cells frame a ->lo<=w2n a /\w2n a+8<=hi.










(* create_ether preserves any window frame, given the table writers (htab_set/jset/jdel) as the
   exposed receipt_account_leaves premise; the EvmErr exit is excluded by checked_receipt_family. *)


(* The receipt array word bo+32: the create_ether premise of ReceiptPrefixField.field_word_to_store. *)
End Qz160c.

Module Qz160d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import Qz15f5 Qz333 Qz3ac Qzd52 Qzd54.
Definition receipt_journal {F}(s:state 64 F)(out:word 64):=exists log,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\w2n log+journal_bytes<=w2n out.
End Qz160d.

Module Qz160e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz1c3 Qz5fa Qzfed Qze3 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qz1255 Qzd54 Qz160d.
Import SourceSemantics.
Import Qz8f3 Qzc74 Qzd51 Qz6ad Qz876.
Theorem initialized_state_record_before_output input ctxt s0 k s bo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start output_init s ->heap_ptr_at s bo ->
exists bs,w2n bs+80<=w2n bo /\forall p u,reached output_init s p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hp & Heap & Hi & bs & tab & Bs & Slot & Low & Gap & End & Rep).
assert(Floor:pointer_property(above_floor(w2n bs+80))st)by(exists hp;split;[exact Heap|lia]).
destruct(observed_output_floor alloc_output_mark initialized_attempt_tail st s output_init (w2n bs+80)
output_init_observer C (proj1(proj2 initialized_tail_checked)) Floor Sub eq_refl)as(old & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists bs;split;[exact Bound|intros p u Path].
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 Qzc74.block_pointer_after_init) _ _ _ _ C
(proj2 Qzc74.block_pointer_after_init) (reached_trans _ _ _ _ _ _ Sub Path))) Bs).
Qed.
End Qz160e.

Module Qz160f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz1c3 Qz5fa Qzfed Qze3 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qzd54 Qz160d.
Import Qz385 Qz376 Qz679 Qz5f7 Qz63 Qz3ad Qz1c3 Qz4a.
Import Qzce3 Qz160e Qz1255 Qzd1b.
Import SourceSemantics.
Import Qz23 Qz450 Qzcc3.
Import Qzd1d.
Definition withdrawal_call_site(p:prog 64):=match p with
|panLang.Call _ f [_]=>bool_decide(f=strlit "process_withdrawals")
|_=>false end.
Example withdrawal_after_block_record:
forallb(cut_entry alloc_output_mark withdrawal_call_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark withdrawal_call_site before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark withdrawal_call_site before_block_output withdrawal_stmt=false /\
forallb(excluded_entry withdrawal_call_site Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site withdrawal_call_site Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry withdrawal_call_site clear_family)(functions guestAst)=true /\excludes_site withdrawal_call_site clear_family clear_output=true /\
withdrawal_call_site output_init=false /\withdrawal_call_site(Seq clear_output output_tail)=false /\withdrawal_call_site withdrawal_stmt=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz160f.

Module Qz1610.
Import Qz1390 Qz10e3 Qz111f Qz1180 Qz116d Qz8f2 Qzd52 Qz1144 Qz1391 Qz8de Qz159 Qz378.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz5d5 Qz8b8 Qz890 Qz8f Qz450 Qzd1d Qz1c3 Qze3 Qz23 Qz2ac Qz54.
Import Qz102d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz10bb Qzd41 Qzd6e Qzd57 Qz6fe.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz1255 Qz160f.
Definition withdrawal_entry_catalog {F}(s:state 64 F)(cell:word 64):=
exists bo arr idx pl rows n bs,
journal_output_state s bo arr idx /\withdrawal_inputs s pl rows n bs /\
indexed_block_tables s bs pl rows n bo arr /\
exists hp directory parts records zones keybuf floor,
catalog_directory s hp directory parts records zones /\
block_catalog_views s hp bs parts records zones /\
catalog_address_floor directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(block_key_address bs)+64<=w2n arr+128 /\
catalog_protected_region parts records zones bs 80 /\
catalog_protected_region parts records zones cell 8 /\
catalog_protected_region parts records zones keybuf 64 /\
catalog_protected_region parts records zones (block_key_address bs)52.
End Qz1610.

Module Qz1611.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz1393 Qz1610 Qzd41 Qzd1d Qzd1b Qz1c2 Qz173 Qzc14 Qzd4 Qz159 Qz4a Qz1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qze1 Qz81 Qze3 Qz31b Qz5d5 Qz8b8 Qz8f5 Qzd57 Qzd1f Qz3ab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Lemma withdrawal_catalog_with_payload {F}(s:state 64 F)bo arr pl rows n bs cell:
has_word s(strlit "pl")pl ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->withdrawal_entry_catalog s cell.
Proof.
intros P (Inputs & (idx & Journal) & Block & Resources).
exists bo,arr,idx,pl,rows,n,bs;exact(conj Journal(conj(conj P Inputs)(conj Block Resources))).
Qed.

Lemma balance_index_keeps_withdrawal_catalog {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(balance_index_write,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M Run Catalog;pose proof Catalog as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H;rewrite H in Alloc;injection Alloc as <-.
change balance_index_write with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64) in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
apply(prior_withdrawal_catalog_older s (set_global(strlit "bal_index")v s)bo arr pl rows n bs cell hp hp M H
ltac:(unfold heap_ptr_at;cbn[set_global set_globals globals];now rewrite FLOOKUP_UPDATE)
(conj(N.le_refl _)(proj2 Range))eq_refl eq_refl).
- intros a _ _;reflexivity.
- assert(No:~List.In(strlit "bal_index")decoder_catalog_globals)by(vm_compute;intuition discriminate).
intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst k;contradiction|reflexivity].
- exact Catalog.
Qed.
End Qz1611.

Module Qz1612.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz4a Qz50 Qz51 Qz1c Qz1c6 Qzce2 Qz1 Qzcd1 Qzc01 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzce3.
Definition ancestor_word_frame (p:prog 64):=forall F(s t:state 64 F) bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")offset ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma ancestor_word_store off e:56<=off<=64 ->
(forall F(s:state 64 F)offset,has_word s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
ancestor_word_frame(panLang.Store(ancestor_addr off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Limit Room Run.
assert(A:eval s(ancestor_addr off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[ancestor_addr eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(store_keeps_bindings _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by lia;lia.
Qed.
Lemma ancestor_word_if g p q:ancestor_word_frame p ->ancestor_word_frame q ->ancestor_word_frame(If g p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma ancestor_word_seq p q:ancestor_word_frame p ->ancestor_word_frame q ->ancestor_word_frame(Seq p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Limit Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B) ltac:(unfold has_word;rewrite L;exact O) Limit Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.
Lemma ancestor_prefix_word_frame:ancestor_word_frame ancestor_prefix.
Proof.
apply ancestor_word_if;[apply ancestor_word_seq|apply ancestor_word_if].
- apply(ancestor_word_store 56);[lia|intros;eexists;reflexivity].
- apply(ancestor_word_store 64);[lia|intros;eexists;eassumption].
- apply(ancestor_word_store 64);[lia|intros;eexists;eassumption].
- intros F s t bs offset a B O Limit Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma ancestor_return_word_frame {F}(s t:state 64 F) bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")off ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Limit Room Run.
destruct(returning_sequence ancestor_prefix (panLang.Return(panLang.Const(n2w 0))) s t v eq_refl Run)as(u & Stores & Tail).
destruct(ancestor_prefix_word_frame _ s u bs off a B O Limit Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.
End Qz1612.

Module Qz1613.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz1393 Qz1391 Qz1610 Qzd41 Qz1611 Qzd1d Qzd1b Qz1c2 Qz173 Qzc14 Qzd4 Qz159 Qz4a Qz1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qze1 Qz81 Qze3 Qz31b Qz5d5 Qz8b8 Qz8f5 Qzd57 Qzd1f Qz3ab Qz1612 Qz116d Qz111f Qz1147 Qz54 Qzce3 Qz679 Qz8f Qz890 Qz44a Qzcc3 Qzcc2 Qzcc1 Qz8c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Theorem history_ancestor_preserves_catalog {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M Run C.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold heap_ptr_at in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:has_word en(strlit "offset")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(ancestor_return_word_frame en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s).
{ apply(proj1(Effects(n2w 0)ltac:(left;change(w2n(n2w 0:word 64))with 0;lia))). }
apply(prior_withdrawal_catalog_framed s (set_locals(locals s)last)bo arr pl rows n bs cell hp hp M H
ltac:(unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));now rewrite G)
(conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros a _ _ Safe;exact(proj2(Effects a Safe)).
- intros k _;change(FLOOKUP(globals last)k=FLOOKUP(globals s)k);now rewrite G.
- exact C.
Qed.
End Qz1613.

Module Qz1614.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzc65 Qz5f7 Qzc70 Qz383 Qz63 Qzccc ProtectedGlobal Qz3ad Qz8f5 Qzce2 Qz2ac.
Import Qzd50 Qzd1f Qzd55 Qzd22 Qz4a Qzd4.
Theorem decoder_preserves_output {F}(start s t:state 64 F)lower v bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->reached Qz1e.entry_call start tx_decoder_body s ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return v),t) ->request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros M B U P Cut At Run(hp & buf & bs & tab & H & Sk & Low & OutGap & Fields & Rows).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ refine(paired_source_arena decoder_entry_observer start s tx_decoder_body lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base & fp & sp & Ptr & Order).
destruct Ptr as(Heap & Fp & Sp);unfold heap_ptr_at in H;rewrite H in Heap;injection Heap as <-.
assert(Ptr:arena_pointers s hp fp sp)by(exact(conj H(conj Fp Sp))).
pose proof(proj1 Rows)as Bs.
destruct Rows as(_ & Slot & Floor & Gap & Fit & Sep & Shape).
destruct(decoder_prior_word s t hp fp sp v bs Ms Ptr Order ltac:(lia) Run)as(fin & New & Ordered & Grow & _).
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
exists fin,buf,bs,tab;split;[exact(proj1 New)|split;[rewrite(run_keeps_key _ _ Stable (_,s)(proj1 Ms)(eq_refl:keeps_key sk_key after_init_name tx_decoder_body=true) _ _ Run);exact Sk|split;[exact Low|split;[exact OutGap|split]]]].
- destruct Fields as(Bo & Ends & (base & Pr & Ext & Hi) & V);rewrite H in Pr;injection Pr as <-.
split;[rewrite(run_keeps_key _ _ (proj1 output_tail_keeps_record) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bo")outside_block_execution tx_decoder_body=true) _ _ Run);exact Bo|split;[exact Ends|split]].
+ exists fin;split;[exact(proj1 New)|split;[lia|exact(proj1(proj2 Ordered))]].
+ intros j w Member;destruct(V _ _ Member)as(Size & Dm & Cell);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dm|]].
assert(Room:w2n(bo+n2w j)%w+8<=w2n hp)by(rewrite frame_slot_offset;[lia|pose proof(w2n_lt hp);lia]).
destruct(decoder_prior_word s t hp fp sp v (bo+n2w j)%w Ms Ptr Order Room Run)as(_ & _ & _ & _ & Word);unfold gas_cell;rewrite Word;exact Cell.
- apply(enlarge_block_cap t hp fin bs tab _);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Qzce2.block_table_fields_frame s t hp bs tab _ (conj Bs(conj Slot(conj Floor(conj Gap(conj Fit(conj Sep Shape))))))).
+ exact(run_keeps_key _ _ (proj1 Qzccc.block_pointer_after_init) (_,s)(proj1 Ms)(eq_refl:keeps_key (strlit "bs") after_init_name tx_decoder_body=true) _ _ Run).
+ exact Dom.
+ exact Byte.
+ intros a _ Inside;destruct(decoder_prior_word s t hp fp sp v a Ms Ptr Order Inside Run)as(_ & _ & _ & _ & Word);exact Word.
Qed.
End Qz1614.

Module Qz1615.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Section Transactions.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Definition transaction_request_invariant(s:state 64 F):=
request_output_state s bo arr(n2w 0) /\forall c,cells c ->catalog s bo arr pl rows n bs c.




End Transactions.
End Qz1615.

Module Qz1616.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qzcd1 Qzce2 Qzce3 Qz8c7 Qz31b Qz5d5 Qz8b8.
Import Qzd50 Qz109c Qzd1f Qzd4f Qz670 Qzd1b.
Lemma ancestor_request_output {F}(s t:state 64 F)off v bo arr idx:
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->
has_word s(strlit "offset")off ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros Before O Run(hp & buf & bs & tab & H & Sk & Low & Gap & Fields & Rows).
pose proof Rows as(B & Slot & Floor & TabGap & Fit & Sep & Shape).
pose proof(Sep bo 72 (or_intror(or_introl(conj eq_refl eq_refl))))as Apart;specialize(Before bs B);unfold segment_apart in Apart.
pose proof(ancestor_return_frame s t bs off tab v B O ltac:(lia) Run)as[G _].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo & Ends & (old & Pr & Span & Hi) & V);split;[rewrite G;exact Bo|split;[exact Ends|split;[exists old;rewrite G;auto|]]].
intros j w Member;destruct(V _ _ Member)as(Size & D & W);split;[exact Size|split;[rewrite Dom;exact D|]].
assert(Addr:w2n(bo+n2w j)%w=w2n bo+j)by(apply frame_slot_offset;pose proof(w2n_lt old);lia).
unfold gas_cell;rewrite(proj2(ancestor_return_frame s t bs off _ v B O ltac:(rewrite Addr;lia) Run));exact W.
- apply(block_table_fields_frame s t hp bs tab _ Rows ltac:(now rewrite G) Dom Byte).
intros a Room _;exact(proj2(ancestor_return_frame s t bs off a v B O Room Run)).
Qed.
Lemma history_ancestor_output {F}(s t:state 64 F)bo arr idx:(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros Before M Run S;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(request_output_same z _ bo arr idx eq_refl eq_refl eq_refl eq_refl).
apply(ancestor_request_output en z (n2w 1) val bo arr idx);[exact Before|unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body|].
exact(request_output_same s en bo arr idx eq_refl eq_refl eq_refl eq_refl S).
Qed.
End Qz1616.

Module Qz1617.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qzcd1 Qzce2 Qzce3 Qz8c7 Qz31b Qz5d5 Qz8b8.
Import Qzd1b Qz1616 Qzd68 Qzd50 Qzd55 Qzd22 Qzd1f Qzccc.
Import Qz1393 Qzd57 Qzd4.
Lemma catalog_request_output_value {F}(s:state 64 F)bo arr pl rows n bs cell idx:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->gas_cell s bo 64=panSem.Word idx ->
request_output_state s bo arr idx.
Proof.
intros(_ & (j & J) & _) Value.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j (or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Value in W;injection W as <-;exact(journal_output_forget _ _ _ _ J).
Qed.
Lemma request_output_count_value {F}(s:state 64 F)bo arr idx:
request_output_state s bo arr idx ->gas_cell s bo 64=panSem.Word idx.
Proof.
intros(h & buf & hdr & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
exact(proj2(proj2(Fields 64 idx (or_intror(or_introl eq_refl))))).
Qed.
End Qz1617.

Module Qz1618.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz10e3 Qz1390 Qz10e0 Qzd5d Qz111f Qzc0c Qz10e4 Qzed2 Qz107e Qzd63 Qz4a Qzc08 Qzc09 Qzd5b Qz10e1 Qzc06 Qz378 Qzd64 Qz54 Qz8de Qz159 Qz6aa Qz6a5 Qz6a4 Qz670 Qz184 Qzd4.
Open Scope N_scope.

Import panLang.
Import Ast.
Import Qz15ef Qzd4f Qzd50 Qzd57 Qzd1f Qz18 Qz1e Qz5 Qz3 Qz4f Qzc01 Qz8c Qzd4 Qz4a.

Import Qz15f1 Qze6 Qz15f0 Qz9d.

Theorem catalog_index_piece_frame {F}(s t:state 64 F)bs pl rows n bo arr hp top:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
(forall log buf items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
indexed_block_tables s bs pl rows n bo arr ->
indexed_block_tables t bs pl rows n bo arr /\forall parts records zones,
block_catalog_views s hp bs parts records zones ->block_catalog_views t top bs parts records zones.
Proof.
intros Hp Top Grow BsEnd D B Header PeerFrame Builder Journal Buffer Ix
(h & log & buf & items & r & H & Log & Buf & Align & Arr & Fit &
Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Next:instance_group t top (buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp top _ items Group Grow D B).
intros q b len a In Seg Cell;destruct(proj1 Group q In)as(Rdy & Sep).
exact(PeerFrame log buf items Group Rows q In Rdy b len Seg a Cell). }
assert(ReadyTop:instance_ready t top r).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content Grow W eq_refl D B _).
intros b len a Seg Cell;exact(Builder r Index (conj Base(conj W(conj Wide Content))) b len Seg a Cell). }
assert(Binding:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items)
by(exact(ProofBatch0070.Qz15f0.append_block_slots s t bs hp items ltac:(lia) D Header Rows)).
split.
- exists top,log,buf,items,r;split;[exact Top|split;[now rewrite Journal|split;[now rewrite Buffer|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|split;[exact Next|split;[exact ND|split]]]]]].
+ intros b len Seen;specialize(Bounds b len Seen);lia.
+ split;[now rewrite Ix|split;[exact Width|split;[exact Order|split;[exact ReadyTop|split;[|exact Scratch]]]]].
intros b len c k [Prefix|[(-> & ->)|Peer]] Segment.
* exact(Apart b len c k (or_introl Prefix) Segment).
* right;pose proof(instance_span s hp r c k Ready Segment)as(_ & Bound);lia.
* exact(Apart b len c k (or_intror(or_intror Peer)) Segment).
- intros parts records zones (Peers & IndexView).
split.
+ intros other B' R' q In.
assert(other=items)by(exact(bound_instance_list_unique t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 Next item InItem)))).
subst other;exact(Peers items Rows (fun item InItem=>proj1(proj1 Group item InItem)) q In).
+ intros q Name Q;assert(q=r).
{ apply(reusable_address_unique t top top q r (fresh_instance_is_reusable t top q Q)
(fresh_instance_is_reusable t top r ReadyTop)).
rewrite Ix,Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End Qz1618.

Module Qz1619.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz10e3 Qz1390 Qz10e0 Qzd5d Qz111f Qzc0c Qz10e4 Qzed2 Qz107e Qzd63 Qz4a Qzc08 Qzc09 Qzd5b Qz10e1 Qzc06 Qz378 Qzd64 Qz54 Qz8de Qz159 Qz6aa Qz6a5 Qz6a4 Qz670 Qz184 Qzd4.
Open Scope N_scope.

Import panLang.
Import Ast.
Import Qz15ef Qzd4f Qzd50 Qzd57 Qzd1f Qz18 Qz1e Qz5 Qz3 Qz4f Qzc01 Qz8c Qzd4 Qz4a.

Import Qz15f1 Qze6 Qz15f0 Qz9d.

Import Qz1618.
Theorem catalog_window_index {F}(s t:state 64 F)bs pl rows n bo arr hp top low:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->w2n bs+80<=w2n hp ->low<=w2n arr ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
indexed_block_tables s bs pl rows n bo arr ->
indexed_block_tables t bs pl rows n bo arr /\forall parts records zones,
block_catalog_views s hp bs parts records zones ->block_catalog_views t top bs parts records zones.
Proof.
intros Hp Top Grow D B Lo BsEnd ArrLo Keep Journal Buffer Ix Index.
apply(catalog_index_piece_frame s t bs pl rows n bo arr hp top Hp Top Grow BsEnd D B).
- intros a [L U];apply Keep;lia.
- intros log buf items Group Rows q In Rdy b len Seg a Cell.
assert(Front:buffer_block_regions bs pl rows n log bo arr buf (n2w 88)(w2n bs+80-88))
by(unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto).
destruct(proj1 Group q In)as(_ & Sep).
pose proof(instance_span s hp q b len Rdy Seg)as(Min & Max).
pose proof(proj1 Rdy)as Base;unfold sourceBase in Base.
specialize(Sep (n2w 88)(w2n bs+80-88)b len Front Seg);unfold segment_apart in Sep;
change(w2n(n2w 88:word 64))with 88 in Sep;destruct Cell;apply Keep;lia.
- intros q Name Ready b len Seg a Cell.
pose proof Index as(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Key & _ & Order & R & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(q=r)by(apply(reusable_address_unique s hp hp q r (fresh_instance_is_reusable s hp q Ready)
(fresh_instance_is_reusable s hp r R));rewrite Key in Name;now injection Name).
subst q;destruct(instance_span s hp r b len Ready Seg)as(Begin & Bound);destruct Cell;apply Keep;lia.
- exact Journal.
- exact Buffer.
- exact Ix.
- exact Index.
Qed.
End Qz1619.

Module Qz161a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Lemma catalog_read_table_frame {F}(s t:state 64 F)hp top bs tab owns:
owned_block_read_layout s hp bs tab owns ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
memory t(bs+n2w 72)%w=memory s(bs+n2w 72)%w ->
(forall a,instance_ready s hp(address_table tab a) ->forall b len,
instance_segments(address_table tab a)b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
owned_block_read_layout t top bs tab owns.
Proof.
intros R Grow Key Dom Byte Slot Keep.
destruct(block_address_instance s hp bs tab owns R)as(a & Ready & Apart).
destruct Ready as(Base & Width & Wide & Content).
assert(New:instance_ready t top(address_table tab a)).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp top tab 20 24 3 a Content Grow Width eq_refl Dom Byte _).
intros b len x Seg In;exact(Keep a(conj Base(conj Width(conj Wide Content))) b len Seg x In). }
destruct R as(Bs & (D & W) & Floor & Gap & Fit & Sep & _).
split;[now rewrite Key|split;[split;[now rewrite Dom|unfold gas_cell in *;now rewrite Slot]|]].
repeat first[split;[assumption|]|split;[lia|]].
exact(address_instance_as_table t top tab a owns New Apart).
Qed.
Theorem catalog_owned_words_frame {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) ->
(forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
(forall log buf items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall tab,gas_cell s bs 72=Word tab ->forall a,instance_ready s hp(address_table tab a) ->
forall b len,instance_segments(address_table tab a)b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
(forall dir parts records zones floor,catalog_directory s hp dir parts records zones ->
block_catalog_views s hp bs parts records zones ->catalog_address_floor dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->catalog_protected_region parts records zones cell 8 ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab DirWords Keys (Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold decoder_catalog_globals;cbn[List.In];tauto.
destruct(catalog_index_piece_frame s t bs pl rows n bo arr hp top H Top (proj1 Span) ltac:(lia) D B Header Peer Builder ltac:(key_eq Names) ltac:(key_eq Names) ltac:(key_eq Names) Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold gas_cell;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first [split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold gas_cell;rewrite OutputWord;[exact Value|destruct In as[[= E _]|[[= E _]|[]]];lia].
* apply(catalog_read_table_frame s t hp top bs tab _ Read (proj1 Span) ltac:(key_eq Names) D B).
-- apply Header;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ _).
-- key_eq Names.
-- exact(DirWords directory parts records zones floor Dir Views Address Floor Cell).
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Qz161a.

Module Qz161b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Definition misses_block_instances {F}(s:state 64 F) hp bs pl rows n bo arr dst:=
forall log buf items,instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->forall b len,instance_segments q b len ->~contained_word b len dst.
End Qz161b.

Module Qz161c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qze0 Qz2e9 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qzfe8.
Import Qzfea Qz1d0.
Import Qz1058.
Import Qz1059 Qz13a3 Qzfc Qzf7 Qzbb4 Qz327 Qz31f Qzae5 Qz1057 Qz330 Qzef Qzfe5 Qz318.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import Qz15e8 Qz38a.
Import Qz15e9 Qz15ed Qz63 Qz15ee Qzbb5 Qz69 Qz161b Qzbb1 Qze3 Qzbb3 Qz1252.
Lemma balance_index_frame {F}(m enc:state 64 F):
evaluate(set_balance_index,m)=(None,enc) ->memory enc=memory m /\
forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold set_balance_index in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as <-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End Qz161c.

Module Qz161d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qze0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=
if early p then Some p else if late p then None else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma first_before_marked p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn [first_before];rewrite H;reflexivity. Qed.
Theorem split_caller_path {F} target(last:state 64 F) p s q:
caller_path late target last p s ->first_before p=Some q ->
exists u,caller_path early q u p s /\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn [first_before];intro Found.
- rewrite(first_before_marked target H)in Found;destruct(early target)eqn:Hit.
+ injection Found as <-;eexists;split;apply at_mark;assumption.
+ discriminate Found.
- destruct(early(Dec k sh e b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_dec;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(mid & Left & Right);exists mid;split;[eapply after_dec;eassumption|exact Right].
- destruct(early(Seq a b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_seq;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_seq;eassumption|exact Right].
- destruct(early(DecCall k sh f args q0))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_bind;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_bind;eassumption|exact Right].
Qed.
End FirstCut.
Import Qz81.
Lemma cut_binding_edge {F} mark target(u s:state 64 F) key sh f args tail:
mark(DecCall key sh f args tail)=false ->caller_path mark target u (DecCall key sh f args tail)s ->
exists pc ls rt val z,Qz81.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let bound:=set_var key val(set_locals(locals s)z)in
child_run(DecCall key sh f args tail)s tail bound /\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End Qz161d.

Module Qz161e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz81 Qz477 Qz478.
Import Qzdf Qz42.
Import Qz479 Qze0 Qz55 Qz473 Qz54.
Open Scope N_scope.
Local Opaque evaluate.

(* An invariant (stable under equal state frames) carried along a caller_path spine: declarations are free (locals only), each completed Seq left
   piece must preserve the invariant (preserves_phrase), and each bound call before the mark must preserve it
   (preserves_invocation). *)
Section Spine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,state_frame t=state_frame s ->P s ->P t.
Variables (mark:prog 64->bool)(target:prog 64).
Fixpoint spine_ok(p:prog 64):Prop:=
if mark p then True else match p with
|Seq a b=>preserves_phrase root start P a /\spine_ok b
|Dec _ _ _ b=>spine_ok b
|DecCall k sh f args q=>preserves_invocation root start P(DecCall k sh f args q)f args /\spine_ok q
|_=>True end.
Theorem path_preserves u p s:caller_path mark target u p s ->reached root start p s ->spine_ok p ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[spine_ok]in Ok;rewrite Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[spine_ok]in Ok;rewrite Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[spine_ok]in Ok;rewrite Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End Spine.
End Qz161e.

Module Qz161f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2.
Import Qz161b Qzd59 Qzc0b Qzc0c Qz10e4 Qzd5d.
Lemma initial_block_instances_end {F}(s:state 64 F)hp bs pl rows n bo arr dst:
sourceBase<=w2n bs ->initial_block_tables s bs ->w2n(block_key_address bs)<=w2n dst ->misses_block_instances s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start & End & Records) Bound log buf items Group Rows q In b len Seg [Lo Hi].
destruct(record_instances s bs (block_key_address bs)(block_rows++[account_index_table])(heap_next bs(n2w 80))
ltac:(lia) block_row_compatible Records)as(initial & Bind & Ordered).
assert(Eq:items=initial).
{ apply(bound_instance_list_unique s hp (block_key_address bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(ordered_instance_range s _ _ _ item Ordered Member)as(stop & _ & Max & Ready).
exact(instance_grow_floor s stop _ item Ready Max). }
subst items;destruct(ordered_instance_range s _ _ _ q Ordered In)as(stop & _ & Max & Ready).
destruct(instance_span s stop q b len Ready Seg);lia.
Qed.
End Qz161f.

Module Qz1620.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz102c Qz161b Qz10e4 Qzc0c Qzc09 Qz6aa Qzd5d Qz10e0 Qzc0b Qz161f Qz8f2 Qzef Qz4a.
Import Parameters.
Definition receipt_region_size (bo req:word 64):=w2n req+128-w2n bo.
Definition with_receipt_region owns (bo req b:word 64)(bytes:N):Prop:=
owns b bytes \/(b=bo /\bytes=receipt_region_size bo req).
Definition receipt_separated_items (bo req:word 64)(items:list table_instance):=
forall q,List.In q items ->forall b bytes,instance_segments q b bytes ->
segment_apart bo(receipt_region_size bo req)b bytes.
Lemma extend_receipt_group {F}(s:state 64 F)hp owns items bo req:
instance_group s hp owns items ->receipt_separated_items bo req items ->
instance_group s hp (with_receipt_region owns bo req)items.
Proof.
intros(G & Peers) Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R & Apart);split;[exact R|].
intros base len b n [Old|[-> ->]] Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.





Import Qz6a5 Qzd63 Qz1390.
Lemma ordered_receipt_gap {F}(s:state 64 F)lo hi items bo req:
ordered_instances s lo hi items ->
w2n hi<=w2n bo \/ (w2n bo<=w2n req /\w2n req+128<=w2n lo) ->
receipt_separated_items bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(ordered_instance_range s hi items lo q Ordered In)as(stop & Min & Max & Ready).
destruct(instance_span s stop q b len Ready Seg).
unfold segment_apart,receipt_region_size;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.


Lemma combine_receipt_gap bo req old fresh:
receipt_separated_items bo req old ->receipt_separated_items bo req fresh ->
receipt_separated_items bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End Qz1620.

Module Qz1621.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1437 Qz1620 Qz10e4.
Definition active_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
receipt_separated_items bo arr(old++fresh).



Import Qz161b Qz116d.
End Qz1621.

Module Qz1622.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
active_receipt_gap t bs pl rows n bo arr tx log builder /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Gr':instance_group t hp owns(old++fresh)).
{ apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a I Seg [Lo End];pose proof(Sep r I b len Seg).
unfold segment_apart,receipt_region_size in *;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row t tx)tx_rows fs ->instance_group t top owns(os++fs) ->old=os /\fresh=fs).
{ intros top os fs B T G;exact(record_groups_agree t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:active_block_transaction_tables t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra (_ & Size & Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold heap_ptr_at in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh (proj1 Dir) Bl Tr Gr). }
exists hp,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Dom Byte Top
(N.le_refl _)(or_introl eq_refl) ltac:(rewrite Gl;reflexivity) _).
intros b len Piece a [Lo End];pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);apply Keep;lia.
+ split.
* destruct Snap as(os & fs & B & T & G & OldSep).
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
* split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold heap_ptr_at in H;rewrite Top in H;injection H as <-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _) W eq_refl Dom Byte _).
intros b len a Seg [Lo End];pose proof(instance_segment_after_header s hp r Ready b len Seg);apply Keep;lia.
Qed.
End Qz1622.

Module Qz1623.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz81 Qze1 Qze3 Qzfc Qze0.
Lemma cut_path_reaches {F} mark target(u:state 64 F) p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply reached_trans;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];
eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
End Qz1623.

Module Qz1624.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_transaction_encoding st ->
caller_path mark sender_allocation alloc after_transaction_encoding st ->
reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->
FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->gas_cell st bo 24=Word txs ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
active_receipt_gap st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_block_transaction_tables st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor /\
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra st ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change after_transaction_encoding with(Seq(descriptor_write false)(Seq(descriptor_write true)descriptor_tail))in Path.
destruct(seq_prefix_step _ _ _ _ _ _ Path eq_refl)as(mid & First & Rest).
destruct(seq_prefix_step _ _ _ _ _ _ Rest eq_refl)as(v & Second & Tail).
assert(Root:reached Qz1e.entry_call start(descriptor_write false)st)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(descriptor_store_ordinal false start st pub count M Pub Count Root)as(j & Index & J).
destruct(proj2(reached_encoded_record start st M B At))as(bytes & len & Enc).
assert(L:w2n(slice_address txs(n2w j))=w2n txs+j*16)
by(rewrite(proj1(descriptor_offset txs j 8));apply frame_slot_offset;pose proof(w2n_lt arr);lia).
assert(H:w2n(slice_address txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))
by(rewrite(proj2(descriptor_offset txs j 8));apply frame_slot_offset;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>slice_address txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(descriptor_stores_frame st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv & Dv & Bv & Keep).
assert(AtV:reached Qz1e.entry_call start descriptor_tail v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(reached_trans _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(arithmetic_prefix_data _ _ _ _ _ Tail chain_id_prefix_read_only (proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor (path_mapped _ _ _ _ M At)
Group C Gap Bs Tx Floor (eq_trans(f_equal snd Data)Gv)
ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)
ltac:(rewrite(Qze50.reached_byte_order _ _ _ _ AtA),<-(Qze50.reached_byte_order _ _ _ _ AtV);exact Bv)
Frame)as(Ga & Ca & _ & Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Qz1624.

Module Qz1625.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Local Abbreviation body:=(transaction_after_fresh false).
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation encoder:=(function_body guestFn_encode_transaction).
Definition lookup_globals:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)lookup_globals=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP guest_table(strlit "encode_transaction")=
Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start body m ->
lower<=clock m ->caller_path mark sender_allocation alloc body m ->
exists st,caller_path mark sender_allocation alloc after_transaction_encoding st /\
reached Qz1e.entry_call start after_transaction_encoding st /\
mapped st /\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\
forall hp,heap_ptr_at m hp ->
(forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\
forall bs pl rows n bo arr tx log buf cell directory floor,
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->
active_block_transaction_tables st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra m ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq set_balance_index from_encoding)in Path.
destruct(seq_prefix_step _ _ _ _ _ _ Path eq_refl)as(enc & Index & Tail).
change from_encoding with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction")
[Var Local(strlit "tx")]after_transaction_encoding)in Tail.
destruct(cut_binding_edge mark sender_allocation alloc enc (strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")] after_transaction_encoding eq_refl Tail)as(pc & ls & rt & v & last & Enter & Run & Edge & Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(mapped_preserved _ _ _ _ Index Mm)as Me.
destruct Enter as(vs & Args & Look & Tick);rewrite(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key lookup_globals ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(full_globals_sound key _ (preserves_key_sound key 24) encoder (All key In)
(set_locals ls(dec_clock enc)) last _ (proj1 Me) Run).
apply(proj2(balance_index_frame m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(mapped_preserved _ _ _ _ Run Me)|split;[apply Names;cbn[lookup_globals List.In];tauto|]].

intros hp Hp.
destruct(ordinary_prefix_arenas start m lower M B U P At Cut)as(h & fp & sp & Ap & O).
pose proof(proj1 Ap)as H;unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
destruct(balance_index_frame m enc Index)as(Mem & Gl).
assert(Ae:arena_pointers enc hp fp sp).
{ destruct Ap as(A & Fp & Sp);unfold arena_pointers;rewrite !Gl by discriminate;auto. }
destruct(wrapper_encoding_frame (set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top & Post & Ord & Grow & Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Index)as(Di & _ & Bi & _).
pose proof Ord as(_ & Limit & _ & _ & _ & Al & _).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp (proj1 Post)
Al (conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)
ltac:(intros key In;apply Names;cbn[lookup_globals List.In]in *;tauto))as(Gt & Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(ordinary_mark_layout_older m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp (proj1 Post)
Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Qz1625.

Module Qz1626.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Local Abbreviation builder:=BuilderKeyBuffer.



Section Run.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation fresh:=Qz8c7.fresh_tx_call.
Definition ordinary_fresh_tables (mid:state 64 F):=forall c,cells c ->exists tx log keybuf directory floor,
w2n arr+128<=floor /\w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(builder keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf c directory floor.


End Run.
End Qz1626.

Module Qz1627.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import Qz927 Qz8e9 Qz1403 Qz1408 Qz11c8.
Theorem beacon_witness_scratch_order input ctxt s0 k b sys lower ws bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
w2n sponge_frontier<=w2n ws /\ w2n ws+8<=w2n bs /\
exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(first & hp & owner & lo & hi & base & row & Site & _ & _ & Layout & Order).
pose proof(unique_beacon_call_state start b first (evaluate_decls_functions _ guestAst s0 D) B Site)as <-.
destruct Layout as(_ & _ & Front & Earlier & _ & W & Registered & G & _).
rewrite Ws in W;injection W as <-. rewrite Bs in G;injection G as <-.
destruct Registered as(_ & _ & _ & Scratch & _).
split;[lia|split;[exact(proj1 Order)|]].
destruct(initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & hp0 & ws0 & bs0 & bo & item & Site0 & Path & H & Limit & Bs0 & Older & Work & Cache & Rest).
destruct Work as(_ & _ & _ & nib & Nib & _).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End Qz1627.

Module Qz1628.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc49 Qzc47 Qz96d Qzc4a Qz876 Qz6ad Qz877 Qze3 Qz81 Qze1 Qz31e Qz318 Qz32a Qz1e Qz8ea Qz42 Qz56 Qz55 Qz3 Qz5 Qz1 Qz1c5 Qz44a Qz2d2 Qzd4 Qze6 Qz8eb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3b8 Qzd3b.
Lemma route_after_seq {F} p q ds (s h:state 64 F) target:
follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->
exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b & u & D & E & Rest) Diff;injection D as <-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds (s h:state 64 F) target:
follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->
exists v,eval s e=Some v /\follows_route ds p(set_var k v s)target h.
Proof. intros(b & u & D & E & Rest);injection D as <-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->follows_route header_scan_route initialized_attempt_tail s header_binding h ->
positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan,header_scan_route in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1 & Skip & P1);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v & Read & P2).
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v & ReadN & P3).
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v & [= <-] & P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in * end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid & Scan & Suffix).
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last & End & [_ Eq]);rewrite evaluate_eqn in End;injection End as <-;subst h.
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import SourceSemantics.
Import Qzc46 Qz8ec Qz8f3 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qzb5c Qzc48 Qz23 Qzb9c.
Theorem initialized_header_binding_descriptors input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->
exists hdr si pl arr n,
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(header_binding_scan_data st h pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qz1628.

Module Qz1629.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc49 Qzc47 Qz96d Qzc4a Qz876 Qz6ad Qz877 Qze3 Qz81 Qze1 Qz31e Qz318 Qz32a Qz1e Qz8ea Qz42 Qz56 Qz55 Qz3 Qz5 Qz1 Qz1c5 Qz44a Qz2d2 Qzd4 Qze6 Qz8eb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3b8 Qzd3b.
Import SourceSemantics.
Import Qzc46 Qz8ec Qz8f3 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qzb5c Qzc48 Qz23 Qzb9c.
Import Qz4a Qz1628 Qzbbe Qzbbf.
Theorem initialized_header_transaction_spans input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->
exists hdr si pl arr n,
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n /\Qzbbe.descriptors_below_payload h arr n pl /\
w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr /\descriptor_order start hdr (pl+n2w 32)%w /\w2n sponge_frontier<=w2n si /\descriptor_order start hdr si /\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors_with_witness input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & (Size & arr & n & Arr & Num & Bound & Order & Fits & [Raw Ranges]) & Witness).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(header_binding_scan_data st h pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|split].
+ apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+ split;[unfold Qzbbe.descriptors_below_payload;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
* right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
* split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia|exact Order]].
Qed.
End Qz1629.

Module Qz162a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qzae4.
Import Qzb01 Qzae6.
Import Qz957 Qz5d5 Qz1c4 Qzb00 Qzb19 Qzb15 Qzb1c Qzc4c Qzc4d Qzc4e Qzc50 Qzc51 Qzae5 Qz320 Qz8b8 Qz9b9 Qze0.
Import Qzb1e Qzb5b Qzd2e Qzd2f Qzd31 Qzd29 Qzd2a Qzd39.
Import Qzd3a Qzbbe Qz82c.
Theorem returning_header_spans input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->descriptors_below_payload en arr n pl ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
descriptors_below_payload fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=tx_length_cell arr j)by(unfold tx_length_cell,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor & O).
assert(Ord:descriptor_order start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(returning_header_pair input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V (conj P (eq_ind_r (fun a=>memory en a=Word len) L Len)) ltac:(lia) ltac:(lia) Ord Prior Saved Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qz162a.

Module Qz162b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qzbac Qz8e8 Qz17c Qz1c6.
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb.
Import Qzbe9 Qzbed Qzbec Qzbf6 Qzbf7 Qzbf8 Qz88f Qz6ad Qz881 Qzbe6 Qzc45 Qzbe4 Qzc43 Qzc1c Qz930 Qzc1b Qzc3f.
Import Qzc46 Qzd2b Qzbbe Qz1628 Qzd3b Qzc49.
Theorem setup_transaction_spans_before_block input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail u ->
exists si pl bs,has_word u(strlit "si")si /\memory u si=Word pl /\has_word u(strlit "pl")pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs)(globals u) /\decoded_tx_spans u pl bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Block & Before).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(initialized_setup_descriptors_with_witness input ctxt s0 k u D Path)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & lo' & ws' & other & _ & H & A & _).
rewrite Block in H;injection H as <-;exact A.
- apply(transport_decoded_spans b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl & rows & cnt & P & C & B & G & Top & [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import Qzc49 Qze3 Qz8ea Qz3b8 Qzd3b Qz1628.
Theorem header_transaction_spans_before_block input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs)(globals h) /\decoded_tx_spans h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & At & Path).
destruct(setup_transaction_spans_before_block input ctxt s0 k st D At)as(i & payload & bs & Si & O & P & B & Fl & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data st h payload arr n (path_code _ _ C _ _ At) P Arr Count ltac:(lia) Path)as(_ & Mem & G & _ & _ & Loc).
unfold has_word in S,Si;rewrite Loc,Si in S;injection S as <-;rewrite Mem,O in Obj;injection Obj as <-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(transport_decoded_spans st h payload bs bs Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qz162b.

Module Qz162c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qzae4.
Import Qzb01 Qzae6.
Import Qz957 Qz5d5 Qz1c4 Qzb00 Qzb19 Qzb15 Qzb1c Qzc4c Qzc4d Qzc4e Qzc50 Qzc51 Qzae5 Qz320 Qz8b8 Qz9b9 Qze0.
Import Qzb1e Qzb5b Qzd2e Qzd2f Qzd31 Qzd29 Qzd2a Qzd39.
Import Qzd3a Qzbbe Qz82c.
Import Qzc54.
Import extra.
Import Qz1629 Qz162a Qzbbe.
Local Lemma header_parameter {F}(s:state 64 F) f body params sh pc rt p:
code s=guest_table ->FLOOKUP guest_table f=Some([(strlit "si",One)],(body,sh)) ->
lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->
has_word(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;reflexivity|discriminate]. Qed.
Import Qz162b Qzc49 Qz17c.
Theorem returned_initialized_spans input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->reached Qz1e.entry_call start header_binding h ->
Qz81.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\has_word h(strlit "si")si /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory fin si=Word pl /\allocated_through(w2n hdr)(globals fin) /\decoded_tx_spans fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(At:reached Qz1e.entry_call start payload_header_body en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(initialized_header_transaction_spans input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values & Rows & Gap & Fit & PlOrder & Front & SiOrder & After).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs & Args & Lookup & _);rewrite A in Args;injection Args as <-.
assert(Param:has_word en(strlit "si")si)by(exact(header_parameter h _ _ _ _ _ _ si (proj1(path_mapped _ _ _ _ M To)) Fn Lookup)).
destruct(header_transaction_spans_before_block input ctxt s0 k h si pl D To Si Obj)as(bs & Block & Bfloor & FitB & row & cnt & Arow & Lcnt & Small & _ & Ext & _).
rewrite Arr in Arow;injection Arow as <-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(run_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Obj Other) Front ltac:(lia) SiOrder Prior Saved Run Time)).
- split;[eapply returning_payload_header_floor;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
destruct(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower (pl+n2w 32)%w arr (n2w n) D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Arr (eq_ind_r (fun a=>memory h a=Word(n2w n)) Count Off)) ltac:(lia) ltac:(lia) PlOrder Prior Saved Run Time)as(P & L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(returning_header_spans input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values Rows Prior Saved Run Time).
Qed.
End Qz162c.

Module Qz162d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qzae4.
Import Qzb01 Qzae6.
Import Qz957 Qz5d5 Qz1c4 Qzb00 Qzb19 Qzb15 Qzb1c Qzc4c Qzc4d Qzc4e Qzc50 Qzc51 Qzae5 Qz320 Qz8b8 Qz9b9 Qze0.
Import Qzb1e Qzb5b Qzd2e Qzd2f Qzd31 Qzd29 Qzd2a Qzd39.
Import Qzd3a Qzbbe Qz82c.
Import Qzc54.
Import extra.
Import Qz1629 Qz162a Qzbbe.
Import Qz162c Qzc75 Qzc76 Qz3b8 Qz4f9.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]header_buffer_mark header_binding block_hash_allocation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qzc49 Qz17c.
Theorem initialized_hash_input_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock site ->
reached Qz1e.entry_call start block_hash_allocation site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\has_word site(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory site si=Word pl /\allocated_through(w2n hdr)(globals site) /\decoded_tx_spans site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route (proj1 M) Root)as(h & To & q & b & [= <-] & Bind & q2 & u & [= <-] & Sk & _ & <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as <-.
destruct(installed_binding_edge [seq_second] header_buffer_mark _ _ _ _ _ block_hash_allocation h b header_hash_binding_route (proj1(path_mapped _ _ _ _ M To)) Bind)
as(pc & ls & rt & rv & fin & Act & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
destruct Act as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M To)) Fn Look)as ->.
destruct(returned_initialized_spans input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To (ex_intro _ vs (conj Args(conj Look Tick))) Run)as(si & pl & hdr & Block & Si & En & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
Qed.
End Qz162d.

Module Qz162e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz6ad Qzc74 Qze3 ProtectedGlobal Qz44f Qzc75 Qzc76 Qzc77 Qz8f3 Qz5d5 Qz5d7 Qz31b Qzc7e.
Import Qz23 Qz450 Qz162d Qzbbe.
Import Qzc49 Qz17c.
Theorem initialized_versioned_input_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start vvh_site t ->
guest_arenas t /\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz450.declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route)(proj1 M) Root)as(s & At & Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(initialized_hash_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) At)
as(si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Ptr & Low & Cap) & Rows).
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ To);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz2b5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz2b5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) block_hash_allocation _ _ _ (proj1 Ms) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz162e.

Module Qz162f.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qzd3b Qze1 Qz1628 Qzd2c Qzd2a Qzc46 Qz8ea Qzc49 Qz162d Qzc75 Qzc76 Qz877.
Local Lemma prior_input_slot {F} (start:state 64 F) ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=guest_table ->
reached Qz1e.entry_call start goal t ->has_word t(strlit "si")si ->
exists b,reached Qz1e.entry_call start base b /\has_word b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(recover_route _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold has_word in Si|-*;rewrite <- (lexical_slot _ _ _ _ _ _ _ U Frame (path_code _ _ C _ _ R) Steps);exact Si.
Qed.
Theorem validation_input_digit_order input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start validation_site s ->has_word s(strlit "si")si ->digit_workspace_before start si.
Proof.
intros D start R S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1(proj2 count_validation_path)) eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1 allocated_hash_route) eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold has_word in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
End Qz162f.

Module Qz1630.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qzc49 Qz17c.
Theorem initialized_validation_input_spans input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
reached Qz1e.entry_call start validation_site s ->
guest_arenas s /\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\has_word s(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory s si=Word pl /\allocated_through(w2n hdr)(globals s) /\decoded_tx_spans s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(b & V & Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(initialized_versioned_input_spans input ctxt s0 k b lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) V)
as((hp & fp & sp & Ptr & Order) & si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Hp & Low & High) & Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) vvh_site _ _ _ (proj1 Mb) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
apply(transport_decoded_spans b s pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
End Qz1630.

Module Qz1631.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qzd3b Qze1 Qz1628 Qzd2c Qzd2a Qzc46 Qz8ea Qzc49 Qz162d Qzc75 Qzc76 Qz877.
Import Qz162f Qz11c8 Qz927 Qzab6 Qz8e9.
Definition input_nibble_order {F}(start:state 64 F)(pl:word 64):=forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl.
Theorem validation_nibble_before_payload input ctxt s0 k s si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start validation_site s ->has_word s(strlit "si")si ->w2n si+96<=w2n pl ->input_nibble_order start pl.
Proof.
intros D start Root S Gap.
pose proof(validation_input_digit_order input ctxt s0 k s si D Root S)as Digit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1(proj2 count_validation_path)) C Root)as(v & V & _).
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route) C V)as(a & A & _).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route C A)as(h & H & _).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & At & _).
destruct(initialized_attempt_witness_cache input ctxt s0 k st D At)as(hp & ws & bs & item & _ & _ & _ & _ & _ & (_ & _ & (digits & Hp & _) & _) & _ & Order).
intros nib N;pose proof(Order nib digits N Hp);specialize(Digit digits Hp);lia.
Qed.
End Qz1631.

Module Qz1632.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qzd2c Qzd2a Qzc46 Qz8ea Qz162d Qzc75 Qz877.
Import Qze1 Qz890 Qz162f Qz1630 Qzc87 Qzd3e Qzcaa Qzc88 Qz625 Qz450 Qzc76 Qz624.
Import Qz1631 Qzc49 Qz17c.
Theorem initialized_environment_input_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock out ->
reached Qz1e.entry_call start environment_setup out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word out(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory out si=Word pl /\allocated_through(w2n hdr)(globals out) /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & q & t & [= <-] & Edge & _ & <-).
assert(Next:reached validation_site s environment_setup t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(initialized_validation_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia) Visit)
as((hp & fp & sp & P & O) & si & pl & hdr & Block & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)as(ws & HpW & W).
pose proof(validation_input_digit_order input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
assert(Normal:evaluate(validation_call,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz1e.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
pose proof(validator_division_frame start en ws M At W)as Writes.
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) validation_site _ _ _ (proj1 Ms) eq_refl Next));exact Block|].
split;[exact(validation_nibble_before_payload input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];apply(transport_decoded_spans s _ pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1632.

Module Qz1633.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qz63.
Import Qz334 Qz87 Qz335.
Import Qz1c5 Qzd3d Qzd3f.
Import Qzc0b Qz8f2.
Import Qz1632 Qzbbe.
Import Qz1631 Qzc49 Qz17c.
Theorem initialized_execute_suffix_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start execute_suffix t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Site & Path).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct(initialized_environment_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ At);lia) Site)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ At);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) environment_setup _ _ _ (proj1 Ms) eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))].
+ apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1633.

Module Qz1634.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
Import Qz1c6 Qzc5f Qzc5b.
Import Qz3ab Qz31b Qzc61 Qzc63 Qz1633 Qzbbe Qz3b8 Qz5d5 Qz44f Qz23 Qz450 Qze3 Qz8b8 Qz6ad.
Import SourceSemantics.
Local Lemma timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached Qz1e.entry_call start block_body en ->
exists u,reached Qz1e.entry_call start exec_call u /\
clock en<=clock u /\globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents Qz1e.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls Qz1e.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[apply (path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "si")) as[tx|] eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Si;reflexivity.
Qed.

Import Qz1631 Qzc49 Qz17c.
Theorem initialized_block_entry_spans input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock en ->
reached Qz1e.entry_call start block_body en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory en si=Word pl /\allocated_through(w2n hdr)(globals en) /\decoded_tx_spans en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(timed_execute_caller start en M Root)as(c & Call & Time & G & Mem & _ & S).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup) (proj1 M) Call) as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(initialized_execute_suffix_spans input ctxt s0 k c lower D Prior Saved ltac:(lia) Z)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
apply(transport_decoded_spans c en pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qz1634.

Module Qz1635.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz150 Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1631 Qzc49 Qz17c.
Theorem initialized_output_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock out ->
reached Qz1e.entry_call start output_init out ->
exists pl hdr arr n,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word out(strlit "pl")pl /\has_word out(strlit "ntx")(n2w n) /\memory out(pl+n2w 32)%w=Word arr /\memory out(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\allocated_through(w2n hdr)(globals out) /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) C Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
pose proof Rows as(_ & arr & n & A & Count & Bound & More).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(p & P & W);unfold has_word in P;rewrite Si in P;injection P as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer _ (strlit "pl")40 w V)as(p & P & W);unfold has_word in P;cbn [locals set_var set_locals] in P;rewrite FLOOKUP_UPDATE in P;injection P as <-;change(memory en(pl+n2w 40)%w=Word w)in W;rewrite Count in W;injection W as <- end.
exists pl,hdr,arr,n;split;[exact Block|].
split;[exact Nibble|].
split;[lia|].
split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact(conj A(conj Count(conj Bound(conj Cap Rows))))]].
Qed.
End Qz1635.

Module Qz1636.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz150 Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Definition cleared_output_mark:=path_mark [binding_tail;seq_second] at_receipt_array.
Example cleared_output_route:unique_route [seq_second;seq_second] cleared_output_mark output_init output_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz1631 Qzc49 Qz17c.
Theorem initialized_cleared_spans input ctxt s0 k last lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock last ->
reached Qz1e.entry_call start output_tail last ->
exists pl hdr bo n,FLOOKUP(globals last)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word last(strlit "pl")pl /\has_word last(strlit "ntx")(n2w n) /\memory last(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals last) /\decoded_tx_spans last pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ cleared_output_route (proj1 M) Root)as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & _ & <-).
assert(Path:reached output_init s output_tail b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Ea]|exact Eb]).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(initialized_output_spans input ctxt s0 k s lower D Prior Saved Time Begin)as(pl & hdr & arr & n & Block & Nibble & PlLow & Pl & Ntx & Arr & Count & Bound & (old & Ptr & Low & High) & Rows).
assert(A:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M (declaration_base _ _ _ D) Prior Saved eq_refl Begin Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(bo & fp & sp & P & O);rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma.
assert(G:globals b=globals a)by(exact(clearing_block_globals a b bo (proj1 Ma) Bo (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next bo(n2w 88)));lia) Clear)).
destruct(initialized_output_prefix_frame s a b hdr bo fp sp Ms P O Low Alloc Clear)as(Pl' & _ & Keep).
assert(Loc:locals b=locals a)by(destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) output_init _ _ _ (proj1 Ms) eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite Pl';exact Pl|split;[unfold has_word;rewrite Loc,(global_call_locals _ _ _ _ _ Alloc);exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite G;exact Bo|split;[exact Low|split]]].
+ exists(heap_next bo(n2w 88));rewrite G;exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa)))).
+ apply(transport_decoded_spans s b pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1636.

Module Qz1637.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Import Qzcb0 Qzcae Qz378 Qzcaf Qz51 Qz74 Qz150.
Definition builder_route:=spine_route(before_call "bal_init")output_tail.
Example reflected_builder_route:unique_route builder_route (before_call "bal_init")output_tail bal_initialization_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition factory_frame_path ds p:=forall F(s t:state 64 F)bo frame,
unique_route ds (before_call "bal_init")p bal_initialization_site ->
follows_route ds p s bal_initialization_site t ->
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).

Local Lemma factory_store_path ds q off value:q<>Store(gas_addr(strlit "bo")off)value ->off<88 ->factory_frame_path ds q ->
factory_frame_path(seq_second::ds)(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Diff Small IH F s t bo frame U (b & a & [= <-] & E & Path) M Bo Floor Below Held.
assert(W:evaluate(Store(gas_addr(strlit "bo")off)value,s)=(None,a))by(inversion E;subst;try contradiction;assumption).
destruct(store_keeps_bindings _ _ _ _ W)as(_ & G).
apply(IH F a t bo frame (proj2 U) Path (mapped_preserved _ _ _ _ W M) ltac:(rewrite G;exact Bo) ltac:(rewrite G;exact Floor) Below).
apply(frame_below frame bo (memory s)(memory a));[|exact Below|exact Held].
intros addr H;apply(store_above s a (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset;destruct Floor as(h & _ & Hi & _);pose proof(w2n_lt h);lia|exact W|lia].
Qed.
Local Lemma factory_binding_path ds q key sh args k:factory_frame_path ds q ->
factory_frame_path(binding_tail::ds)(DecCall key sh(block_factory_name k)args q).
Proof.
intros IH F s t bo frame U (b & a & [= <-] & E & Path) M Bo Floor Below Held.
destruct(installed_binding_edge ds (before_call "bal_init") _ _ _ _ _ bal_initialization_site _ _ U (proj1 M) E)as(pc & ls & rt & rv & mid & Call & Run & ->).
destruct(block_factory_frame k _ _ _ _ _ _ _ (w2n bo+88) frame M Call Floor ltac:(intros x H;specialize(Below x H);lia) Held Run)as(Floor' & Held').
pose proof(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Call Run (strlit "bo")(or_introl eq_refl))as B.
eapply IH;[exact(proj2 U)|exact Path|exact(mapped_preserved _ _ _ _ Run M)|exact(eq_trans B Bo)|exact Floor'|exact Below|exact Held'].
Qed.
Theorem builder_factory_frame_path:factory_frame_path builder_route output_tail.
Proof.
assert(Stop:factory_frame_path [] bal_initialization_site)by(intros F s t bo frame _ (_ & <-) _ B G _ H;auto).
repeat first[exact Stop|apply factory_store_path;[discriminate|vm_compute;reflexivity|]|apply(factory_binding_path _ _ _ _ _ BlockAllocate)|apply(factory_binding_path _ _ _ _ _ BlockList)].
Qed.
End Qz1637.

Module Qz1638.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Import Qzcb0 Qzcae Qz378 Qzcaf Qz51 Qz74 Qz150.
Import Qz1636 Qz1637 Qz4ff Qz13d2 Qzcb8 Qzd46.
Import Qzfda Qz1631 Qzc49 Qz17c.
Theorem initialized_builder_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start bal_initialization_site t ->
exists pl hdr bo n,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word t(strlit "pl")pl /\has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof reflected_builder_route as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(initialized_cleared_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
destruct(builder_factory_frame_path _ s t bo (prior_words(w2n hdr)(memory s)) U Path Ms Bo Cap ltac:(intros a Size;change(w2n a+8<=w2n hdr)in Size;lia) ltac:(intros addr H;reflexivity))as(Bt & Fl & Keep).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) output_tail _ _ _ (proj1 Ms) eq_refl (route_reaches _ _ _ _ _ Path)));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "pl") _ _ U eq_refl (proj1 Ms) Path);exact Pl|split].
- unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "ntx") _ _ U eq_refl (proj1 Ms) Path);exact Ntx.
- change(forall a,w2n a+8<=w2n hdr -> memory t a=memory s a)in Keep.
split;[rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia]|split;[exact Bound|split;[exact Bt|split;[exact Low|split;[exact Fl|]]]]].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
Example first_beacon_builder_route:unique_route[seq_second;seq_second]beacon_site_mark bal_initialization_site beacon_call_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_beacon_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock site ->
reached Qz1e.entry_call start beacon_call_site site ->
exists pl hdr (bo:word 64) n,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word site(strlit "pl")pl /\has_word site(strlit "ntx")(n2w n) /\memory site(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n hdr+88<=dimword 64 /\decoded_tx_spans site pl hdr /\installed_builder_regions site(w2n bo+88).
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ first_beacon_builder_route (proj1 M) Root)as(s & Visit & q & b & [= <-] & E & q2 & u & [= <-] & Sk & _ & <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Path:reached bal_initialization_site s beacon_call_site b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(initialized_builder_spans input ctxt s0 k s lower D Prior Saved Time Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(bal_site_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Visit Time)as A.
assert(Run:evaluate(bal_call,s)=(None,b))by(inversion E;subst;assumption).
destruct(returning_builder_regions s b (w2n bo+88) Ms A Cap Run)as(Builder & lo & End & Pl' & _ & Keep).
assert(Loc:locals b=locals s)by(destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) bal_initialization_site _ _ _ (proj1 Ms) eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite Loc;exact Pl|split;[unfold has_word;rewrite Loc;exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) bal_initialization_site _ _ _ (proj1 Ms) eq_refl Path));exact Bo|]].
split;[exact Low|split;[destruct Cap as(hp & _ & Floor & _);pose proof(w2n_lt hp);lia|split;[|exact Builder]]].
apply(transport_decoded_spans s b pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1638.

Module Qz1639.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qzcb8 Qzd1f Qzcb9 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Import Qzd21 Qzc5b Qzc5a Qz104d.
Import Qz104c Qzfe9 Qz1044.
Import Qz51 Qz378.
Definition output_publication_frame {F}(s t:state 64 F) key (bo:word 64) limit:=
(forall j w,key<>j ->has_word s j w ->has_word t j w) /\
(forall a,w2n bo+88<=w2n a ->w2n a+8<=limit ->memory t a=memory s a).

Lemma factory_publication_frame {F} k key args pc ls sh (s fin t:state 64 F)
value bo limit fields off:
let st:=set_var key(ValWord value)(set_locals(locals s)fin)in
mapped s ->output_fields s bo limit fields ->off+8<=88 ->
Qz81.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) ->
evaluate(Store(gas_addr(strlit "bo")off)(Var Local key),st)=(None,t) ->
output_publication_frame s t key bo limit.
Proof.
intros st M L Small Entry Run Store.
destruct L as(Bo & Fit & Floor & Fields).
destruct(block_factory_frame k s fin args pc ls sh (ValWord value) limit
(prior_words limit(memory s)) M Entry Floor ltac:(auto) ltac:(intros a W;reflexivity) Run)as(_ & Earlier).
assert(G:FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals fin)(strlit "bo")=Some(ValWord bo)).
rewrite(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Entry Run)by auto;exact Bo. }
destruct(stored_word st t _ (Var Local key) _ value (gas_address_eval _ _ _ _ G)
ltac:(apply bind_same) Store)as(_ & _ & Other).
split.
- intros j w Ne H;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store)).
apply(bind_other _ _ _ _ _ Ne);exact H.
- intros a Above Before;rewrite Other;[apply Earlier;exact Before|].
intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qz1639.

Module Qz163a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qzcb8 Qzd1f Qzcb9 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Import Qzd21 Qzc5b Qzc5a Qz104d.
Import Qz1639.
Lemma output_allocation_pair_frame {F} key args off q(s sys:state 64 F)bo limit fields (size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
output_fields t bo(w2n base+w2n bytes)((off,base)::fields) /\ output_publication_frame s t key bo limit.
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(output_binding_on_system_path BlockAllocate key args(output_pair_site key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockAllocate s fin args pc ls sh (ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>factory_publication_frame BlockAllocate key args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct Ent as(vs & Args & Look & _);destruct(Desc vs Args)as(bytes & Size & ->).
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(block_factory_name BlockAllocate)with(strlit "alloc")in Look;
rewrite alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en fin bytes (ValWord value)(proj1 M) eq_refl Run)
as(hp & H & Grow & Hi & Eq & _ & G) end;injection Eq as <-.
destruct L as(_ & Base & (p & Ptr & L & Max) & _);change(heap_ptr_at s value)in H;
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow Max).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n value+w2n bytes)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists(heap_next value bytes);split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next value bytes)));
rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(skip_excluded_system_prefix st sys(Store(gas_addr(strlit "bo")off)(Var Local key))q ltac:(discriminate) eq_refl
(path_mapped _ _ _ _ M At)Rest)as(t & RunStore & More & Visit).
destruct(output_fields_store_scalar st t bo _ fields off (Var Local key) value Ls ltac:(apply bind_same) ltac:(lia) Apart RunStore)
as((B & Fit & Floor & Old) & New).
specialize(Protect t RunStore).
exists t,value,bytes;split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Size|split;[exact L|]]]].
split;[|exact Protect].
split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v [Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
Qed.
Lemma output_allocation_pair {F} key args off q(s sys:state 64 F)bo limit fields (size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
output_fields t bo(w2n base+w2n bytes)((off,base)::fields).
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(output_allocation_pair_frame key args off q s sys bo limit fields size M Bound Apart L Desc Path)
as(t & base & bytes & A & B & Sz & Low & Fields & _).
exists t,base,bytes;exact(conj A(conj B(conj Sz(conj Low Fields)))).
Qed.
Theorem receipt_request_allocation_order {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists pub t rcs req count,reached output_tail s receipt_alloc pub /\reached receipt_alloc pub sysbody sys /\has_word pub(strlit "ntx")count /\
reached output_tail s after_request_publish t /\reached after_request_publish t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros M L Path.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia)
ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(64,n2w 0)] _
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair (strlit "reqs")req_args 56 after_request_publish c sys bo _ [(32,rcs);(64,n2w 0)] _
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists pub,t,rcs,req,n;exact(conj A(conj Ar(conj Ntx(conj(reached_trans _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))))).
Qed.
End Qz163a.

Module Qz163b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qzc7a Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
Import Qz64f Qz64e Qze1 Qz54 Qz49 Qzc7b.
Import Qzc7c.
Import Qzc7d Qzc75.
Import ProtectedGlobal Qz2b5.
Import Qze3 Qzc7e Qzc83 Qzc82.
(* The header-count layout with the payload pointer and the frontier made explicit, so that
   facts about the actual payload address survive from the block-hash allocation to the
   header validator. *)
Definition counted_layout {F}(s:state 64 F) si pl frontier:=exists hp fp sp st pad,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\keccak_scratch_layout s st pad frontier /\
w2n frontier<=w2n si /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n frontier<=w2n(pl+n2w 40)%w /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.
Lemma counted_pre_hash {F}(s:state 64 F) si pl fr:counted_layout s si pl fr ->pre_hash_count s si.
Proof. intros(hp & fp & sp & st & pad & H);exists hp,fp,sp,pl,st,pad,fr;exact H. Qed.
Lemma counted_same {F}(s t:state 64 F) si pl fr:memory_globals t=memory_globals s ->counted_layout s si pl fr ->counted_layout t si pl fr.
Proof.
intros Same (hp & fp & sp & st & pad & H).
pose proof(f_equal fst Same) as Mem;pose proof(f_equal snd Same) as Gr;change(memory t=memory s) in Mem;change(globals t=globals s) in Gr.
exists hp,fp,sp,st,pad;unfold arena_pointers,keccak_scratch_layout,payload_count_at in *;rewrite Gr,Mem;exact H.
Qed.
Section Explicit.
Variable Q:word 64->word 64->Prop.
Definition counted_at {F}(s:state 64 F) si:=exists pl fr,counted_layout s si pl fr /\Q si pl.


Theorem versioned_counted_layout {F}(s t:state 64 F) si pl fr ret:mapped s ->counted_layout s si pl fr ->
evaluate(function_body guestFn_is_valid_versioned_hashes,s)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M (hp & fp & sp & st & pad & P & O & Sc & Lo & Sr & Obj & PlLo & Pr & k & Bound & Count) Run.
assert(Init:prior_heap s s hp fp sp) by(split;[exact M|exists hp;split;[exact P|split;[exact O|split;[reflexivity|intros;reflexivity]]]]).
destruct(versioned_prefix s s t hp fp sp _ Init Run Logic.I) as(_ & fin & Pf & Ofn & G & Cells).
assert(Keys:forall key,List.In key [strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)
by(intros key K;exact(full_globals_sound key _ (@Qz2b5.preserves_key_sound F key 14) _ (versioned_keccak_slots key K) s t _ (proj1 M) Run)).
exists fin,fp,sp,st,pad;split;[exact Pf|split;[exact Ofn|split;[unfold keccak_scratch_layout;rewrite !Keys by(simpl;auto);exact Sc|]]].
split;[exact Lo|split;[lia|split;[rewrite Cells by exact Sr;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Bound|rewrite Cells by exact Pr;exact Count]]]]]].
Qed.


End Explicit.
End Qz163b.

Module Qz163c.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53.
Import Qzd2a Qzd3a Qzd29.
Import Qzd3b Qzc0b Qz8f2.
Import Qz8c7 Qz8e9 Qz42 Qz56 Qz87a Qz54 Qz2f0 Qz26 Qzc47 Qz2d2 Qz1c5 Qzc46 Qzbbf Qzc48 Qz927 Qzd2c.
Import Qzc76 Qz876 Qzc49 Qzd2d Qzc75 Qzc54 Qzd2e Qz163b.
Example allocation_after_state_init:
forallb(cut_entry tail_marker header_buffer_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker header_buffer_mark safe_before_init Qz1e.entry_call=true /\
before_cut tail_marker header_buffer_mark safe_before_init block_hash_allocation=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example allocation_excluded:forallb(excluded_entry header_buffer_mark outside_system)(functions guestAst)=true /\
excludes_site header_buffer_mark outside_system payload_header_body=true /\header_buffer_mark block_hash_allocation=true /\
header_buffer_mark constructor_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition below_attempt f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt"]).
Definition allocation_continuation:=match block_hash_allocation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example allocation_once:forallb(excluded_entry header_buffer_mark below_attempt)(functions guestAst)=true /\
excludes_site header_buffer_mark below_attempt allocation_continuation=true /\below_attempt(strlit "alloc")=true /\
block_hash_allocation=DecCall(strlit "bh")One(strlit "alloc")[panLang.Const(n2w 32)]allocation_continuation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma allocation_marked:header_buffer_mark block_hash_allocation=true.
Proof. exact(proj1(proj2(proj2 allocation_excluded))). Qed.
(* The block-hash allocation is not reached again from inside itself. *)
Lemma allocation_reached_once {F}(s u:state 64 F):code s=guest_table ->reached block_hash_allocation s block_hash_allocation u ->u=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & ->)|(a & t & Edge & Rest)];[reflexivity|exfalso].
destruct allocation_once as(Table & Cont & Alloc & Shape).
pose proof allocation_marked as Mk;revert Edge;rewrite Shape;intro Edge;rewrite Shape in Mk.
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Table _ _ _ _ _ _ C E Alloc)as No end.
pose proof(excluded_reach _ _ Table _ _ _ _ (child_code _ _ _ _ C Edge) No Rest)as Off;rewrite Shape in Off;congruence.
- pose proof(excluded_reach _ _ Table _ _ _ _ (child_code _ _ _ _ C Edge) Cont Rest)as Off;rewrite Shape in Off;congruence.
Qed.
Lemma allocation_scan_sequence {F} p q (s u:state 64 F):
header_buffer_mark(Seq p q)=false ->excludes_site header_buffer_mark(fun _=>false)p=true ->
code s=guest_table ->reached(Seq p q)s block_hash_allocation u ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t block_hash_allocation u.
Proof.
intros Off Ex C Visit;destruct(reach_first _ _ _ _ Visit)as[(Eq & _)|(r & st & Edge & Sub)].
{ pose proof allocation_marked as Bad;rewrite <-Eq in Bad;congruence. }
inversion Edge;subst;[pose proof(excluded_reach header_buffer_mark(fun _=>false) ltac:(vm_compute;reflexivity) _ _ _ _ C Ex Sub) as No;pose proof allocation_marked;congruence|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma allocation_scan_binding {F} k e p (s u:state 64 F):
header_buffer_mark(Dec k One e p)=false ->reached(Dec k One e p)s block_hash_allocation u ->
exists v,eval s e=Some v /\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)block_hash_allocation u.
Proof.
intros Off Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(r & st & Edge & Sub)].
{ pose proof allocation_marked as Bad;rewrite <-Eq in Bad;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem allocation_scan_layout {F}(s sys:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached initialized_attempt_tail s block_hash_allocation sys ->
exists h,reached initialized_attempt_tail s header_binding h /\reached header_binding h block_hash_allocation sys /\positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl C Path)as(s1 & Skip & R1 & P1)end;rewrite evaluate_eqn in Skip;injection Skip as <-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P1)as(v & Read & R2 & P2)end.
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P2)as(v & ReadN & R3 & P3)end.
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P3)as(v & [= <-] & R4 & P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in * end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl C P4)as(mid & Scan & R5 & Suffix)end.
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) Suffix)as(h & Final & R6 & End)end;rewrite evaluate_eqn in Final;injection Final as <-.
exists mid;split;[rewrite checked_header_scan_shape;unfold checked_header_scan;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem allocation_header_inputs input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start block_hash_allocation sys ->
exists h hdr si pl key bs arr n,digit_workspace_before start si /\reached Qz1e.entry_call start header_binding h /\
reached header_binding h block_hash_allocation sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_withdrawal_slice(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct allocation_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold has_word in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(allocation_scan_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold heap_ptr_at in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
(* At every reached block-hash allocation the payload slot, its count word and the arenas
   have the explicit layout consumed by CountedHeaderLayout. *)
Theorem allocation_count_layout input ctxt s0 k s si lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start block_hash_allocation s ->has_word s(strlit "si")si ->
lower<=clock s ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists pl (hdr:word 64),counted_layout s si pl sponge_frontier /\digit_workspace_before start si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr.
Proof.
intros D start At SiS Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(allocation_header_inputs input ctxt s0 k s D At)
as(h & hdr & si0 & pl & key & bs & arr & n & Digit & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
pose proof allocation_marked as Mk.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h block_hash_allocation s)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)].
{ exfalso;pose proof(f_equal header_buffer_mark Bad)as E;rewrite Mk in E;vm_compute in E;discriminate E. }
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 allocation_excluded) payload_header_body (set_locals ls(dec_clock h)) block_hash_allocation s (proj1 Mh) (proj1(proj2 allocation_excluded)) Tail)as No;congruence.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run end.
assert(AtE:reached Qz1e.entry_call start payload_header_body entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:has_word entry(strlit "si")si0)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail) as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(clock s<=clock fin)in Cl.
assert(Keep:forall a,w2n si0<=w2n a ->w2n a+16<=w2n hdr ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:descriptor_order start hdr a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as <-;lia).
exact(proj1(returning_header_pair input ctxt s0 k entry fin hdr si0 pl arr n ret lower a first second D AtE H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V ltac:(split;[exact A|exact B]) ltac:(lia) Top OrdA Prior Saved Run ltac:(lia))). }
(* the allocation is the state just after the payload header binding *)
change(reached(Seq panLang.Skip block_hash_allocation)out block_hash_allocation s)in Tail.
destruct(allocation_scan_sequence panLang.Skip block_hash_allocation out s eq_refl eq_refl (proj1(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Site Edge))) Tail)as(t & Skip & _ & Self).
rewrite evaluate_eqn in Skip;injection Skip as <-.
pose proof(allocation_reached_once out s (proj1(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Site Edge))) Self)as ->.
assert(SiEq:si=si0)by(unfold has_word in SiS;unfold out in SiS;cbn[set_var set_locals locals]in SiS;rewrite FLOOKUP_UPDATE in SiS;destruct(decide _)as[Eq|_];[discriminate Eq|];unfold has_word in Si;rewrite Si in SiS;injection SiS as <-;reflexivity).
subst si.
destruct(header_buffer_arenas start out lower M (declaration_base _ _ _ D) Prior Saved At Cut)as(hp & fp & sp & P & O).
assert(Floor:allocated_through(w2n hdr)(globals out))by(exact(returning_payload_header_floor entry fin (w2n hdr) ret (proj1 Mh) ltac:(exists hdr;split;[exact H|lia]) Run)).
assert(HpHi:w2n hdr<=w2n hp)by(destruct Floor as(z & Z & Lo & _);pose proof(proj1 P)as Hp0;change(FLOOKUP(globals out)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Hp0 in Z;injection Z as <-;lia).
assert(Pl40:w2n(pl+n2w 40)%w=w2n pl+40)by(rewrite frame_slot_offset;[reflexivity|pose proof(w2n_lt hdr);lia]).
exists pl,hdr;split;[|split;[exact Digit|split;[exact Gap|lia]]].
exists hp,fp,sp,sponge_state_address,sponge_pad_address;split;[exact P|split;[exact O|split;[exact(header_buffer_scratch_layout start out M (declaration_base _ _ _ D) At)|]]].
split;[lia|split;[lia|split;[change(memory fin si0=Word pl);rewrite Keep by lia;exact Obj|split;[lia|split;[lia|]]]]].
exists n;split;[exact Bound|change(memory fin(pl+n2w 40)%w=Word(n2w n));rewrite Keep by lia;exact Count].
Qed.
End Qz163c.

Module Qz163d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qzc7a Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
Import Qz64f Qz64e Qze1 Qz54 Qz49 Qzc7b.
Import Qzc7c.
Import Qzc7d Qzc75.
Import ProtectedGlobal Qz2b5.
Import Qze3 Qzc7e Qzc83 Qzc82.
Import Qz163b Qzc87 Qz624 Qzcaa Qzd3e.
(* The header validator keeps the explicit payload count layout when both the payload slot and
   its count word lie above the actual digit workspace. *)
Theorem counted_header_from_invariant {F} root(start s t:state 64 F) si pl fr ret (I:state 64 F ->Prop):
mapped start ->reached root start header_body s ->I(state_frame s) ->
(forall u,I(state_frame u) ->counted_layout u si pl fr) ->
returning_frame_calls root start I division_writer ->
evaluate(header_body,s)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M Site Count Layout Writers Run.
destruct installed_header_fee_prefix as(Route & Check).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ Site Run) as(u & last & Path & Reach & _ & End).
pose proof(fee_prefix_frame root start I (proj1 M) Writers _ _ _ _ Path Site Check Count) as Inv.
destruct(Layout u Inv) as(hp & fp & sp & st & pad & P & O & Sc & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell).
destruct(marked_validation_frame u last hp fp sp st pad fr ret (path_mapped _ _ _ _ M Reach) P O Sc End) as(Ptr & Scratch & W).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(z & Body & Mg);rewrite Run in Body;injection Body as <-.
apply(counted_same last t si pl fr Mg);exists hp,fp,sp,st,pad;split;[exact Ptr|split;[exact O|split;[exact Scratch|]]].
split;[exact Lo|split;[exact Hi|split;[rewrite W by assumption;exact Obj|split;[exact PlLo|split;[exact PlHi|]]]]].
exists k;split;[exact Cap|rewrite W by assumption;exact Cell].
Qed.
Theorem header_words_keep_count {F}(start en t:state 64 F) ws si pl fr ret:
mapped start ->reached Qz1e.entry_call start header_body en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->
counted_layout en si pl fr ->w2n ws+640<=w2n si ->w2n ws+640<=w2n(pl+n2w 40)%w ->
evaluate(header_body,en)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M Root Ws (hp & fp & sp & st & pad & P & O & Sc & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell) Above AbovePl Run.
pose proof(validator_division_frame start en ws M Root Ws) as Words.
assert(Men:mapped en) by(exact(path_mapped _ _ _ _ M Root)).
set(I:=fun u:state 64 F=>arena_pointers u hp fp sp /\keccak_scratch_layout u st pad fr /\memory u si=panSem.Word pl /\ memory u (pl+n2w 40)%w=panSem.Word(n2w k)).
apply(counted_header_from_invariant header_body en en t si pl fr ret I Men (reached_root _ _) ltac:(unfold I;auto 6));[| |exact Run].
- intros u (Ptr & Scratch & A & B);exists hp,fp,sp,st,pad;repeat first[assumption|split|exists k].
- intros f vs pc ls sh H L u v val Reach E (Ptr & Scratch & A & B).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(Qz2b5.preserves_key_sound key 9 f (digit_writer_keys f key H K) vs pc ls sh L u v _ (path_code _ _ (proj1 Men) _ _ Reach) E)).
pose proof(Words f vs pc ls sh H L u v val Reach E si Above) as W.
pose proof(Words f vs pc ls sh H L u v val Reach E (pl+n2w 40)%w AbovePl) as V.
unfold I,arena_pointers,keccak_scratch_layout;change(globals(state_frame v)) with(globals v);change(memory(state_frame v)) with(memory v).
rewrite !Keys by(simpl;auto 6);rewrite W,V;auto 6.
Qed.
Import Qz23 Qz44f Qz81 Qz163c Qzd2a Qz927 Qz625 Qz450 Qz6f8 Qz8ad Qz5d5 Qz17c.
Definition above_digit_workspace {F}(start:state 64 F)(si pl:word 64):=forall ws,heap_ptr_at(startup_mpt_state start)ws ->
w2n ws+640<=w2n si /\w2n ws+640<=w2n(pl+n2w 40)%w.


(* The validated payload count from the actual header and digit workspace of every covered
   initialized execution, under the release hypotheses of the arena induction. *)




(* The transaction receipt allocation of every covered initialized execution cannot wrap. *)
End Qz163d.

Module Qz163e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qzc7a Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
Import Qz64f Qz64e Qze1 Qz54 Qz49 Qzc7b.
Import Qzc7c.
Import Qzc7d Qzc75.
Import ProtectedGlobal Qz2b5.
Import Qze3 Qzc7e Qzc83 Qzc82.
Import Qz31e Qz318 Qzc58 Qz327.
Import Qz163b Qz163d Qz163c Qzd3e Qz624 Qz625 Qz23 Qz450 Qz44f Qz81 Qz17c Qz5d5 Qz31f.
Lemma route_clock {F} ds p (s:state 64 F) q t:follows_route ds p s q t ->clock t<=clock s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[_ ->];lia|].
destruct R as(b & u & _ & Edge & Tail);pose proof(child_clock_bound _ _ _ _ Edge);pose proof(IH _ _ Tail);lia.
Qed.
(* validated_payload_count restricted to environment setups at or after a clock cutoff. *)
Definition timed_payload_count {F}(start:state 64 F) lower:=forall s si,
reached Qz1e.entry_call start environment_setup s ->lower<=clock s ->has_word s(strlit "si")si ->
exists hp fp sp pl,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n si+8<=w2n hp /\
memory s si=panSem.Word pl /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.
Section Timed.
Variable Q:word 64->word 64->Prop.
Variable lower:N.
Theorem timed_counted_at_versioned_binding {F}(start:state 64 F):mapped start ->
(forall s si,reached Qz1e.entry_call start block_hash_allocation s ->lower<=clock s ->has_word s(strlit "si")si ->counted_at Q s si) ->
forall t si,reached Qz1e.entry_call start vvh_site t ->lower<=clock t ->has_word t(strlit "si")si ->counted_at Q t si.
Proof.
intros M Counts t si Site Cut Si;destruct allocated_hash_route as(U & Slot & Check & Pure).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site) as(s & At & Path);pose proof(path_mapped _ _ _ _ M At) as Ms.
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (proj1 Ms) Path) as Vars;pose proof(route_clock _ _ _ _ _ Path) as Later.
destruct(Counts s si At ltac:(lia) ltac:(unfold has_word in *;rewrite <-Vars;exact Si)) as(pl & front & (hp & fp & sp & st & pad & P & O & Scratch & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell) & Qp).
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b st pad front).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz2b5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz2b5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp st pad front hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
exists pl,front;split;[|exact Qp];exists next,fp,sp,st,pad;unfold arena_pointers,keccak_scratch_layout;rewrite Gt,Mt.
split;[exact Pu|split;[exact Om|split;[exact Su|split;[exact Lo|split;[lia|]]]]].
assert(Keep:forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a) by(intros a A B;rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[rewrite Keep by assumption;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Cap|rewrite Keep by assumption;exact Cell]]]].
Qed.
Theorem timed_counted_payload_count {F}(start:state 64 F):mapped start ->
(forall s si,reached Qz1e.entry_call start block_hash_allocation s ->lower<=clock s ->has_word s(strlit "si")si ->counted_at Q s si) ->
(forall si pl fr s en out ret,reached Qz1e.entry_call start validation_site s ->has_word s(strlit "si")si ->
reached validation_call s header_body en ->counted_layout en si pl fr ->Q si pl ->
evaluate(header_body,en)=(Some(panSem.Return ret),out) ->counted_layout out si pl fr) ->
timed_payload_count start lower.
Proof.
intros M Counts Writers t si At Cut Si.
destruct count_validation_path as(Entry & U & Slot & Spine & Pure).
destruct(recover_route _ _ _ _ start t Entry (proj1 M) At) as(s & Vs & q & z & [= <-] & Edge & _ & ->).
assert(Check:evaluate(validation_call,s)=(None,t)) by(inversion Edge;subst;assumption);pose proof(child_clock_bound _ _ _ _ Edge) as Late1.
assert(Sis:has_word s(strlit "si")si) by(unfold has_word in *;rewrite(proj1(discard_done _ _ _ _ Check)) in Si;exact Si).
destruct(recover_route _ _ _ _ start s U (proj1 M) Vs) as(b & V & Steps).
pose proof(path_mapped _ _ _ _ M V) as Mb.
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (proj1 Mb) Steps) as Vars;pose proof(route_clock _ _ _ _ _ Steps) as Late2.
destruct(timed_counted_at_versioned_binding start M Counts b si V ltac:(lia) ltac:(unfold has_word in *;rewrite <-Vars;exact Sis)) as(pl & fr & Pre & Qp).
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(versioned_counted_layout Q en mid si pl fr rv Mb Pre Run) as Post end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
assert(PreS:counted_layout s si pl fr) by(exact(counted_same mid s si pl fr Same Post)).
destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(args & pc2 & ps & sh & ret & out & Args2 & L & Eval & _ & ->).
assert(Clock:clock s<>0) by(intro Z;pose proof Check as Bad;rewrite(evaluate_eqn validation_call) in Bad;cbn [evaluate_body validation_call] in Bad;rewrite Args2,L,Z in Bad;discriminate Bad).
assert(Fn2:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One))) by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Vs) as Ms.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn2 L) as ->.
assert(HeaderEntry:reached validation_call s header_body (set_locals ps(dec_clock s))).
{ eapply reached_child;[apply reached_root|eapply called_run with (rt:=sh);exists args;repeat split;eassumption]. }
apply layout_implies_input_count;apply(counted_pre_hash _ _ pl fr);exact(Writers si pl fr s _ out ret Vs Sis HeaderEntry PreS Qp Eval).
Qed.
End Timed.

Theorem timed_count_source {F}(start pub:state 64 F) n:mapped start ->
reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")n ->
exists en si pl,reached Qz1e.entry_call start block_body en /\clock pub<=clock en /\has_word en(strlit "si")si /\
memory en si=panSem.Word pl /\gas_cell en pl 40=panSem.Word n.
Proof.
intros M Site N;destruct(recover_route _ _ _ _ _ _ block_array_path (proj1 M) Site) as(st & At & Tail).
pose proof(route_clock _ _ _ _ _ Tail) as T0;destruct Tail as(q & after & [= <-] & Edge & Steps).
assert(Alloc:evaluate(allocate_output,st)=(None,after)) by(inversion Edge;subst;assumption).
pose proof(lexical_slot [seq_second;binding_tail;seq_second] at_receipt_array (Seq clear_output output_tail) receipt_alloc (strlit "ntx") after pub (proj2 block_array_path) (proj2 count_read_path) (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1(path_mapped _ _ _ _ M At))) Steps) as Slots.
rewrite(global_call_locals _ _ _ _ _ Alloc) in Slots.
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) At) as(en & Re & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
pose proof(child_clock_bound _ _ _ _ E1) as T1;pose proof(child_clock_bound _ _ _ _ E2) as T2;inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(pl & ->);destruct(local_field_pointer en(strlit "si")0 pl V) as(si & Si & Object) end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(count & ->);destruct(local_field_pointer _ (strlit "pl")40 count V) as(pl2 & Pl & C) end.
unfold has_word in Pl;cbn [locals set_var set_locals] in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as <-.
unfold has_word in N;rewrite Slots in N;cbn [locals set_var set_locals] in N;rewrite FLOOKUP_UPDATE in N;injection N as <-.
exists en,si,pl;split;[exact Re|split;[lia|];split;[exact Si|split;[unfold gas_cell in Object;rewrite(proj1 WORD_ADD_0) in Object;exact Object|exact C]]].
Qed.
Theorem timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached Qz1e.entry_call start block_body en ->
exists u,reached Qz1e.entry_call start exec_call u /\clock en<=clock u /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents Qz1e.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
pose proof(child_clock_bound _ _ _ _ Edge) as T;apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls Qz1e.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[exact T|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "si")) as[tx|] eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Si;reflexivity.
Qed.
Theorem timed_validation_count {F}(start pub:state 64 F) n:mapped start ->
reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")n ->
exists s si,reached Qz1e.entry_call start environment_setup s /\clock pub<=clock s /\has_word s(strlit "si")si /\
forall hp fp sp previous,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n si+8<=w2n hp ->memory s si=panSem.Word previous ->w2n(previous+n2w 40)%w+8<=w2n hp ->gas_cell s previous 40=panSem.Word n.
Proof.
intros M Site N;destruct(timed_count_source start pub n M Site N) as(en & si & pl & At & T0 & Si & Obj & Count).
destruct(timed_execute_caller start en M At) as(c & Call & T1 & _ & Mc & _ & SiC).
destruct execute_from_setup as(Q & U & Ch & Slot).
destruct(recover_route _ _ _ _ start c Q (proj1 M) Call) as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c) by(inversion Edge;subst;reflexivity);subst z.
destruct(recover_route _ _ _ _ start c U (proj1 M) Z) as(s & Src & Steps).
pose proof(route_clock _ _ _ _ _ Steps) as T2;pose proof(path_mapped _ _ _ _ M Src) as Ms.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Steps)) as(last & Run & Mg).
change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix c) in Steps.
destruct Steps as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest).
assert(Sk':evaluate(panLang.Skip,s)=(None,i)) by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j)) by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix) by(exact(proj2(proj2 U))).
pose proof(lexical_slot _ _ _ _ _ _ _ U' Slot (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest) as Slots.
exists s,si;split;[exact Src|split;[lia|];split;[unfold has_word in *;rewrite SiC,Slots,(global_call_locals _ _ _ _ _ Alloc) in Si;exact Si|]].
intros hp fp sp previous P O Low Orig Lp;pose proof(before_execute_words s last hp fp sp Ms P O Run) as Frame.
assert(Rel:forall a,w2n a+8<=w2n hp ->memory en a=memory s a) by(intros a Bound;rewrite Mc,<-(f_equal fst Mg:memory last=memory c);apply Frame,Bound).
rewrite(Rel si Low),Orig in Obj;injection Obj as <-;unfold gas_cell in *;rewrite <-(Rel _ Lp);exact Count.
Qed.

Lemma timed_receipt_count_size {F}(start:state 64 F) lower:
mapped start ->timed_payload_count start lower ->forall u n,
reached Qz1e.entry_call start receipt_alloc u ->lower<=clock u ->has_word u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros M Count u n Site Cut N;destruct(timed_validation_count start u n M Site N) as(s & si & At & Late & Si & Transfer).
destruct(Count s si At ltac:(lia) Si) as(hp & fp & sp & pl & P & O & SiFit & Obj & PlFit & k & Cap & Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit) as Stored;unfold gas_cell in Stored;rewrite Word in Stored;injection Stored as <-.
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;change(k<=4294967296) in Cap;lia).
change(dimword 64) with 18446744073709551616;change(k<=4294967296) in Cap;lia.
Qed.
Example validation_call_keeps_workspace':
keeps_key workspace_key post_workspace_function validation_call=true /\before_call "validate_header" validation_site=true.
Proof. vm_compute;split;reflexivity. Qed.
(* The validated payload count after an arbitrary clock cutoff, from releases and saved pairs
   at that cutoff. *)
Theorem initialized_timed_payload_count input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
timed_payload_count start lower.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(timed_counted_payload_count(above_digit_workspace start)lower start M).
- intros s si At Cut Si.
destruct(allocation_count_layout input ctxt s0 k s si lower D At Si Cut Prior Saved)as(pl & hdr & Layout & Digit & Gap & PlHi).
exists pl,sponge_frontier;split;[exact Layout|].
intros ws Hw;specialize(Digit ws Hw).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
- intros si pl fr s en out ret Vs Sis Entry Layout Above Run.
destruct validation_call_keeps_workspace' as(Keeps & Mark).
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) Mark Vs)as(ws & Hw & Ws).
assert(Root:reached Qz1e.entry_call start header_body en)by(eapply reached_trans;[eapply reached_child;[exact Vs|apply seq_left_run]|exact Entry]).
assert(Wen:FLOOKUP(globals en)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked validation_call s header_body en (proj1(path_mapped _ _ _ _ M Vs)) Keeps Entry));exact Ws. }
destruct(Above ws Hw)as(SiAbove & PlAbove).
exact(header_words_keep_count start en out ws si pl fr ret M Root Wen Layout SiAbove PlAbove Run).
Qed.
(* The receipt allocations at or after the cutoff cannot wrap. *)
Theorem initialized_timed_receipt_count_size input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall u n,reached Qz1e.entry_call start receipt_alloc u ->lower<=clock u ->has_word u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(timed_receipt_count_size start lower M (initialized_timed_payload_count input ctxt s0 k lower D Prior Saved)).
Qed.
End Qz163e.

Module Qz163f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qzcb8 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Import Qzd21 Qzc5b Qzc5a Qz104d.
Import Qz163a Qz163e Qzcb9 Qzd1f Qz4a Qz5d5 Qz31b.
Theorem initialized_receipt_request_order input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists pub t bo rcs req count,reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz1e.entry_call start after_request_publish t /\reached after_request_publish t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(receipt_request_allocation_order s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes in End;assert(Bound:w2n rcs+w2n count*16+16<=w2n req)by lia;exists pub,t,bo,rcs,req,count.
exact(conj Root(conj Count(conj(reached_trans _ _ _ _ _ _ At T)(conj Rest(conj Space(conj Bound Fields)))))).
Qed.
End Qz163f.

Module Qz1640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Import Qzd21 Qzc5b Qzc5a Qz104d.
Import Qz163a Qz163e Qzcb9 Qzd1f Qz4a Qz5d5 Qz31b.
Import Qz163f Qzcb8 Qzd23 Qzcc1 Qz1400.
Lemma request_fields_reach_builder {F}(s sys:state 64 F)bo limit fields:
mapped s ->(forall off v,List.In(off,v)fields ->off<=64) ->output_fields s bo limit fields ->reached after_request_publish s sysbody sys ->
exists t,reached after_request_publish s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\output_fields t bo limit fields.
Proof.
intros M Older L R.
set(tail:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(output_factory_pair BlockList (strlit "rls") _ 72 tail s sys bo _ fields M eq_refl ltac:(lia) ltac:(intros j x I;specialize(Older j x I);lia) L R)as(u & _ & A & Rest & Lu & _).
destruct(skip_excluded_system_prefix u sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx"))) bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M A) Rest)as(t & StoreRun & Next & Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(output_fields_store_above u t bo _ _ 80 _ (path_mapped _ _ _ _ M A) Lu ltac:(lia) ltac:(intros j x I;specialize(Older j x I);lia) StoreRun).
Qed.
Theorem beacon_receipt_request_order input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists pub b bo rcs req count,reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_receipt_request_order input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(pub & t & bo & rcs & req & count & Pub & Count & T & Rest & Space & EndSize & Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(request_fields_reach_builder t sys bo (w2n req+128) [(56,req);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M T)
ltac:(intros off v [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia) Fields Rest)as(b & B & Next & Fb).
pose proof(reached_trans _ _ _ _ _ _ T B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,bo,rcs,req,count;split;[exact Pub|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Space(conj EndSize AfterFields)))]]].
Qed.
End Qz1640.

Module Qz1641.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qzcb8 Qzd1f Qzcb9 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Import Qzd21 Qzc5b Qzc5a Qz104d.
Import Qz104c Qzfe9 Qz1044 Qz163a.
Import Qz1639 Qz51.
Lemma output_vector_pair {F} key off q(s sys:state 64 F)bo limit fields:
let cmd:=DecCall key One(strlit "lst_new")block_list_args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
reached cmd s sysbody sys ->
exists t l data,reached cmd s q t /\reached q t sysbody sys /\limit<=w2n l /\w2n l+24<=w2n data /\
output_fields t bo(w2n data+128)((off,l)::fields) /\vector_words t l data 0 16 /\ output_publication_frame s t key bo limit.
Proof.
intros cmd M Bound Apart L Path.
destruct(output_binding_on_system_path BlockList key block_list_args(output_pair_site key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockList s fin block_list_args pc ls sh (ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>factory_publication_frame BlockList key block_list_args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct(block_list_entry s pc ls sh(proj1 M)Ent)as(-> & State);rewrite State in Run.
destruct L as(_ & Base & (l & Ptr & Low & Max) & _).
destruct(heap_list_vector_storage (initial_vector_entry s)fin l (ValWord value)(proj1 M) Ptr Max Run)
as(esz & cap & Esz & Cap & Next & Room & Eq & Head & Words).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-;injection Eq as ->.
set(data:=heap_next l(n2w 24))in *;set(top:=heap_next data(n2w 128))in *.
change(heap_ptr_at fin top)in Next;change(w2n data+128<=w2n top<=w2n heap_limit)in Room.
set(st:=set_var key(ValWord l)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n data+128)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[exists top;exact(conj Next Room)|exact Fields]]]. }
destruct(skip_excluded_system_prefix st sys (Store(gas_addr(strlit "bo")off)(Var Local key))q
ltac:(discriminate) eq_refl(path_mapped _ _ _ _ M At)Rest)as(t & Write & More & Visit).
destruct(output_fields_store_scalar st t bo _ fields off (Var Local key) l Ls ltac:(apply bind_same) ltac:(lia) Apart Write)as((B & Fit & Floor & Old) & New).
destruct(stored_word st t _ (Var Local key) _ l (gas_address_eval _ _ _ _ (proj1 Ls)) ltac:(apply bind_same) Write)as(_ & _ & Preserve).
exists t,l,data;split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Low|split;[exact(proj1 Head)|split]]]].
- split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v [Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
- split;[|exact(Protect t Write)].
assert(Frame:forall i,i+8<=24 ->gas_cell t l i=gas_cell fin l i).
{ intros i I;unfold gas_cell;apply Preserve;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt top);lia);lia. }
destruct Words as(Data & Count & Capacity);split;[rewrite Frame by lia;exact Data|split;rewrite Frame by lia;assumption].
Qed.

Definition output_count_site :=
Seq (Store (gas_addr (strlit "bo") 80) (Var Local (strlit "ntx"))) bal_initialization_site.




Lemma published_vector_words {F}(s t:state 64 F) key bo limit l data count cap:
output_publication_frame s t key bo limit ->
w2n bo+88<=w2n l -> w2n l+24<=limit -> limit<dimword 64 ->
vector_words s l data count cap -> vector_words t l data count cap.
Proof.
intros (_ & Keep) Lo Hi Fit (D & N & C).
assert(E:forall i,i+8<=24 ->gas_cell t l i=gas_cell s l i).
{ intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
split;[rewrite E by lia;exact D|split;rewrite E by lia;assumption].
Qed.

Theorem both_receipt_vectors_at_builder {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists pub t rcs req count logs logdata stable data,
reached output_tail s receipt_alloc pub /\ reached receipt_alloc pub sysbody sys /\has_word pub(strlit "ntx")count /\
reached output_tail s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields t bo(w2n data+128)[(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
vector_words t logs logdata 0 16 /\ vector_words t stable data 0 16 /\
leaf_table_slot t bo 80 count.
Proof.
intros M L Path.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia)
ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair_frame (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(64,n2w 0)] _
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb & F1).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.

destruct(output_vector_pair (strlit "logs") 40 before_request_array b sys bo _ [(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)ltac:(lia)
ltac:(intros j x [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & logs & logdata & C & Cr & Logs & Logdata & Lc & Vc & F2).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair_frame (strlit "reqs")req_args 56 after_request_publish c sys bo _
[(40,logs);(32,rcs);(64,n2w 0)] _ (path_mapped _ _ _ _ M AC)ltac:(lia)
ltac:(intros j x [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(u & req & bytes & U & Ur & -> & Req & Lu & F3).
pose proof(reached_trans _ _ _ _ _ _ AC U)as AU.
destruct(output_vector_pair (strlit "rls") 72 output_count_site u sys bo _
[(56,req);(40,logs);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M AU)ltac:(lia)
ltac:(intros j x [E|[E|[E|[E|[]]]]];apply(f_equal fst)in E;cbn in E;lia)Lu Ur)
as(v & stable & data & V & Vr & Stable & Data & Lv & Sv & F4).
pose proof(reached_trans _ _ _ _ _ _ AU V)as AV.
destruct(skip_excluded_system_prefix v sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))
bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M AV)Vr)
as(t & Write & More & Visit).
change(w2n req+128<=w2n stable)in Stable.
change(output_publication_frame u v (strlit "rls") bo (w2n req+128))in F4.
assert(Nv:has_word v(strlit "ntx") n).
{ apply(proj1 F4);[discriminate|apply(proj1 F3);[discriminate|apply(proj1 F2);[discriminate|apply(proj1 F1);[discriminate|exact Ntx]]]]. }
destruct(output_fields_store_scalar v t bo _ [(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]
80 (Var Local(strlit "ntx")) n Lv Nv ltac:(lia)
ltac:(intros j x [E|[E|[E|[E|[E|[]]]]]];apply(f_equal fst)in E;cbn in E;lia) Write)as(Lt & CountSlot).
destruct(stored_word v t _ (Var Local(strlit "ntx")) _ n (gas_address_eval _ _ _ _ (proj1 Lv)) Nv Write)as(_ & _ & Cells).
assert(F5:output_publication_frame v t (strlit "ntx") bo (w2n data+128)).
{ split;[intros j w _ H;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Write));exact H|].
intros a X Y;apply Cells;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia. }
destruct(proj1(proj2(proj2 Lv)))as(hp & H & Low & High).
pose proof(w2n_lt hp)as Fit.
exists pub,t,rcs,req,n,logs,logdata,stable,data.
split;[exact A|split;[exact Ar|split;[exact Ntx|]]].
refine(conj(reached_trans _ _ _ _ _ _ AV Visit)(conj More(conj Space(conj Logs(conj Logdata
(conj Req(conj Stable(conj Data(conj Lt(conj _ (conj _ CountSlot))))))))))).
- apply(published_vector_words _ _ _ _ _ _ _ _ _ F5);try lia.
apply(published_vector_words _ _ _ _ _ _ _ _ _ F4);try lia.
apply(published_vector_words _ _ _ _ _ _ _ _ _ F3);try lia;exact Vc.
- apply(published_vector_words _ _ _ _ _ _ _ _ _ F5);try lia;exact Sv.
Qed.
End Qz1641.

Module Qz1642.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Import Qzd21 Qzc5b Qzc5a Qz104d.
Import Qz163a Qz163e Qzcb9 Qzd1f Qz4a Qz5d5 Qz31b.
Import Qz163f Qzcb8 Qzd23 Qzcc1 Qz1400.
Import Qz1641 Qz1639 Qz1044 Qzd46.
Theorem initialized_beacon_receipt_vectors input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists b bo rcs req count logs logdata stable data,
reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions b (w2n data+128) /\vector_words b logs logdata 0 16 /\ vector_words b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(both_receipt_vectors_at_builder s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & b & rcs & req & count & logs & logdata & stable & data & Pub & Later & Count & T & Next &
Rcs & Amount & Logs & Logdata & Req & Stable & Fb & Lw & Sw & CountSlot).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(reached_trans _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as Arena.
assert(AllFields:output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G & LowB & H & Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x [E|I];[injection E as <- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb Arena AllFields H)as AfterFields;
destruct(returning_builder_regions _ _ (w2n data+128) Mb Arena (proj1(proj2(proj2 Fb))) H)
as(Installed & edge & Floor & _ & _ & Keep) end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of Keep with forall a, _ ->memory ?fin a=_ =>
assert(Frame:output_publication_frame b fin (strlit "ntx") bo (w2n data+128))
by(split;[intros j w Ne H;unfold has_word;rewrite(discard_call_locals _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia]) end.
destruct(proj1(proj2(proj2 Fb)))as(h & _ & Bound & _);pose proof(w2n_lt h).
eexists _,bo,rcs,req,count,logs,logdata,stable,data;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Lw].
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qz1642.

Module Qz1643.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Inductive catalog_read_word {F}(s:state 64 F)hp bs pl rows n bo arr cell :word 64 ->Prop:=
| read_payload off:(off=48 \/off=56) ->catalog_read_word s hp bs pl rows n bo arr cell (pl+n2w off)%w
| read_output off:(off=56 \/off=64) ->catalog_read_word s hp bs pl rows n bo arr cell (bo+n2w off)%w
| read_block a:contained_word bs 80 a ->catalog_read_word s hp bs pl rows n bo arr cell a
| read_table tab b len a:instance_ready s hp tab ->instance_segments tab b len ->contained_word b len a ->
((exists log buf items,instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\List.In tab items) \/
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address tab)) \/
exists dir arrays,gas_cell s bs 72=Word dir /\tab=address_table dir arrays) ->
catalog_read_word s hp bs pl rows n bo arr cell a
| read_directory dir parts records zones floor b len a:catalog_directory s hp dir parts records zones ->
block_catalog_views s hp bs parts records zones ->catalog_address_floor dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->catalog_protected_region parts records zones cell 8 ->
directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->
catalog_read_word s hp bs pl rows n bo arr cell a.
Theorem catalog_read_word_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr cell:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H T Span Dom Byte Keep Keys.
apply(catalog_owned_words_frame s t bo arr pl rows n bs cell hp top M H T Span Dom Byte).
- intros off O;apply Keep;now constructor 1.
- intros off O;apply Keep;now constructor 2.
- intros a I;apply Keep;now constructor 3.
- intros log buf items G Rows q In Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|left;eauto 7].
- intros q Name Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;now left].
- intros dir Name arrays Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;right;eauto].
- intros;apply Keep;eapply read_directory;eassumption.
- exact Keys.
Qed.
Lemma catalog_read_word_below {F}(s:state 64 F)hp bs pl rows n bo arr cell:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->w2n a+8<=w2n hp.
Proof.
intros Hp ((Bs & PlLo & PlEnd & _) & (idx & h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read) & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
destruct Out as(_ & _ & (q & Ptr & Fit & _) & _);unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
intros a W;destruct W as[off Off|off Off|a C|r b len a Ready S C Owner|dir parts records zones floor b len a Cat Views Addr Floor Prot Piece C].
- destruct Off as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Off as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold contained_word in C;lia.
- destruct(instance_span s hp r b len Ready S);unfold contained_word in C;lia.
- pose proof(directory_piece_bounds s hp dir parts records zones Cat b len Piece);unfold contained_word in C;lia.
Qed.
End Qz1643.

Module Qz1644.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17a.
Import Qz1c6 Qzfe6 Qz29c Qz175 Qzc Qz320 Qz17b Qze3 Qz318 Qz64e.
Definition release_callees f:=existsb(fun k=>bool_decide(f=k))(map strlit["scratch_release";"frame_mem_release"]).
Example settlement_release_writes:forallb(excluded_entry memory_store_site release_callees)(functions guestAst)=true /\
excludes_site memory_store_site release_callees after_merge=true /\checked_writes after_merge=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma settlement_release_frame {F}(s t:state 64 F) r frame:
code s=guest_table ->evaluate(after_merge,s)=(r,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Run;apply(holds_local frame);intros a _.
destruct settlement_release_writes as(Closed & No & Shape).
refine(run_memory_cell after_merge s a C _ (after_merge,s)(reached_root _ _) Shape r t Run).
split;intros;exfalso;match goal with H:reached after_merge s ?q ?st |- _=>pose proof(excluded_reach _ _ Closed after_merge s q st C No H)as Bad;discriminate Bad end.
Qed.
End Qz1644.

Module Qz1645.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qze68.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Import Qz615.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Variable p:prog 64.
Hypothesis leaves:forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->preserves_phrase root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,List.In site(invariant_sites leaf p) ->allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma framed_sites_sound:invariant_check leaf allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\mapped u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Mu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Mu & Du & Bu & Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(checked_sites_sound root start Lift Same _ _ p Check _ _).
- intros q In Pass x r t At L E Flow;destruct(Run q x r t At E)as(D & B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q In Pass x r t At Px E Flow)(conj (mapped_preserved _ _ _ _ E(path_mapped _ _ _ _ mapped_start At))(conj D(conj B eq_refl)))).
- intros site f args In Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args In Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
exists t;split;[exact Pt|split;[exact Mt|]].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[|exact E|exact Flow].
exists x;split;[exact Px|split;[exact(path_mapped _ _ _ _ mapped_start At)|]].
split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
End effect_proof.
End Qz1645.

Module Qz1646.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.

Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qz319.
Theorem resuming_marked_heap_floor {F} p(s t:state 64 F) low r:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->allocated_through low(globals s) ->
evaluate(p,s)=(r,t) ->heap_resumes r ->allocated_through low(globals t).
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Resume (N.le_0_l _) Init).
Qed.
End Qz1646.

Module Qz1647.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Theorem catalog_window_frame {F}(s t:state 64 F)bo arr pl rows n bs cell low hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->low<=w2n pl ->low<=w2n bo ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PlLo BoLo Keep Keys (Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold decoder_catalog_globals;cbn[List.In];tauto.
destruct(catalog_window_index s t bs pl rows n bo arr hp top low H Top (proj1 Span) D B ltac:(lia) ltac:(lia) ltac:(lia)
Keep ltac:(key_eq Names) ltac:(key_eq Names) ltac:(key_eq Names) Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold gas_cell;rewrite Keep;try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first [split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold gas_cell;rewrite Keep;[exact Value| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* apply(enlarge_block_cap t hp top bs tab _);[|exact(proj1 Span)].
apply(block_table_fields_frame s t hp bs tab _ Read ltac:(key_eq Names) D B);intros a Lo Hi;apply Keep;lia.
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ _).
-- key_eq Names.
-- intros base len Piece a A;destruct A.
pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address base len Piece)as Begin.
pose proof(directory_piece_bounds s hp directory parts records zones Dir base len Piece)as(_ & _ & Last).
apply Keep;lia.
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Qz1647.

Module Qz1648.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qzfe6 Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz479 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Local Abbreviation body:=(function_body guestFn_lst_new).
Definition list_alloc_name f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with").
Example list_catalog_checks:check_marks [] body=true /\writes_other_heap body=true /\
excludes_site mem_init_mark after_memory_init body=true /\
forallb(fun k=>forallb(Qz17c.entry_ok k list_alloc_name)(functions guestAst) &&
keeps_key k list_alloc_name body)decoder_catalog_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1648.

Module Qz1649.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qze0 Qzfc Qz81 Qz55 Qz54.
Open Scope N_scope.
Local Opaque evaluate.

(** Lexical scope can change the locals returned by the cut program. Its
    memory and globals are precisely those seen by the marked statement. *)
Theorem before_mark_frame {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\state_frame t=state_frame u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as (t & Tail & Mem).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite H0.
destruct(bool_decide _) eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
- cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as (t & Tail & Mem);destruct H0 as (vs & Args & Look & Cl).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qz1649.

Module Qz164a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qzd7f Qz2e9 Qzfc Qz5fa.
Section Stages.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation tables:=(ordinary_fresh_tables bo arr pl rows n bs cells).
Lemma ordinary_request_frame (s t:state 64 F):mapped s ->state_frame t=state_frame s ->inv s ->inv t.
Proof.
intros M E (Out & C);split.
- exact(request_output_same s t bo arr (n2w 0)(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E) Out).
- intros c H;exact(prior_withdrawal_catalog_frame s t bo arr pl rows n bs c M E (C c H)).
Qed.












End Stages.
End Qz164a.

Module Qz164b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qz1d0.
Import Qz8c Qz1c5 Qz1c Qz365 Qz93 Qz16.
Import Qzfec Qz17c Qz1059.
Import Qzfeb Qz1058 Qzfe9 Qzfe7 Qz1648 Qz1615 Qz1617 Qz1393 Qzfea Qz51 Qz4a Qz64 Qz3b3 Qze7.
Import Qz370 Qz1649 Qzd7f Qz978 Qz2d2 Qz105c Qz164a Qz175 Qzfc Qze6.
Definition stable_push:=match find_binding(strlit "rl")receipt_prefix with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark stable_alloc_site receipt_prefix.
End Qz164b.

Module Qz164c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qzfe6 Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz479 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.
Local Abbreviation body:=(function_body guestFn_encode_receipt).
Definition encode_calls f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"add_to_bloom";"alloc";"encode_logs";"heap_mark";"heap_release";"keccak256";
"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";
"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Example encoder_catalog_checks:check_marks [] body=true /\writes_other_heap body=true /\
excludes_site mem_init_mark after_memory_init body=true /\
forallb(fun k=>forallb(Qz17c.entry_ok k encode_calls)(functions guestAst) &&
keeps_key k encode_calls body)decoder_catalog_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Import Qzfe6 Qz479.
End Qz164c.

Module Qz164d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.

Import Qz164b Qz164c Qz105a Qz106c Qzfe6 Qz479 Qzfea Qzfec.
Import Qze6 Qz60c Qz44e.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Definition receipt_part (after:bool):=if after then stable_push else receipt_before_stable.
Definition residual_stores:=map(fun ae=>Store(fst ae)(snd ae))remaining_receipt_stores.
End Qz164d.

Module Qz164e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qzfe6 Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz479 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.
Import Qz164a Qz164c Qz1626 Qzf7 Qz106c Qz3b3 Qz382 Qz175 Qz5ff Qz1c6.
Import Qz164d.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz164e.

Module Qz164f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.

Import Qz164b Qz164c Qz105a Qz106c Qzfe6 Qz479 Qzfea Qzfec.
Import Qze6 Qz60c Qz44e.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz164d Qz161b Qz1197 Qzfc Qz105a Qz1059 Qz164b Qz1058.
Import Qz164e Qz1068 Qz105d Qz105b Qzfe7 Qz1069 Qz105c.
Definition receipt_mutator_name f:=f=strlit "create_ether" \/f=strlit "lst_push" \/f=strlit "clear_account_preserving_balance".
Lemma receipt_mutator_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->receipt_mutator_name f ->Qz81.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Name Enter Run Flow.
destruct(decide(f=strlit "lst_push"))as[->|Other].
- assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(receipt_push_returns (set_locals ls(dec_clock s)) t r C Run Flow).
- destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_receipt_family as(Closed & Roots).
assert(In:List.In f receipt_helper_names)by(destruct Name as[->|[->| ->]];cbn[receipt_helper_names List.map List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.
Section Writers.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).






End Writers.
End Qz164f.

Module Qz1650.
Import Qz8c Qz1393.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.

Import Qz164b Qz164c Qz105a Qz106c Qzfe6 Qz479 Qzfea Qzfec.
Import Qze6 Qz60c Qz44e.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz164d Qz161b Qz1197 Qzfc Qz105a Qz1059 Qz164b Qz1058.
Import Qz164e Qz1068 Qz105d Qz105b Qzfe7 Qz1069 Qz105c.
Import Qz1643 Qz1044 Qz164f.


Definition vector_catalog_geometry {F}(s:state 64 F) l bs pl rows n bo arr cells:=
exists hp data count cap,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\16*cap<dimword 64 /\count<=cap /\
vector_words s l data count cap /\forall c,cells c ->
(forall off,List.In off [0;8;16] ->~catalog_read_word s hp bs pl rows n bo arr c(l+n2w off)%w) /\
(count<cap ->~catalog_read_word s hp bs pl rows n bo arr c(data+n2w count*n2w 8)%w).



Section Pipeline.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz1650.

Module Qz1651.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Theorem catalog_gap_excludes_word {F}(s:state 64 F)hp bs pl rows n bo arr cell dst:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
w2n pl+64<=w2n dst ->w2n bo+72<=w2n dst ->w2n bs+80<=w2n dst ->
w2n dst+8<=w2n arr+128 ->misses_block_instances s hp bs pl rows n bo arr dst ->
~catalog_read_word s hp bs pl rows n bo arr cell dst.
Proof.
intros Hp C Pl Bo Bs Upper Miss Read.
pose proof C as(_ & _ & Idx & _).
pose proof Idx as(h & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt dst);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt dst);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite frame_slot_offset in Pl by lia;lia.
- destruct Off as[->| ->];rewrite frame_slot_offset in Bo by lia;lia.
- unfold contained_word in Inside;lia.
- destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(Miss j k its Gr Rw q In b len Seg Inside).
+ assert(q=r)by(apply(reusable_address_unique s hp hp q r (fresh_instance_is_reusable s hp q R)
(fresh_instance_is_reusable s hp r Ready));rewrite Key in Name;now injection Name).
subst q;pose proof(instance_segment_after_header s hp r Ready b len Seg);unfold contained_word in Inside;lia.
+ destruct(row_binding_member s bs _ items account_index_table Rows ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & (Cell & Width & Stride)).
assert(Member:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:instance_ready s hp peer)by exact(proj1(proj1 Group peer Member)).
assert(Addr:table_address peer=tab).
{ destruct Cell as(_ & A);change(gas_cell s bs 72=Word(table_address peer))in A;congruence. }
assert(E:address_table tab arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ R)(fresh_instance_is_reusable s hp peer PE));exact(eq_sym Addr)).
rewrite E in Seg;exact(Miss log buf items Group Rows peer Member b len Seg Inside).
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory))))) Address b len Piece);unfold contained_word in Inside;lia.
Qed.

Import Qz1650 Qz1044.
Lemma raw_receipt_vector_geometry {F}(s:state 64 F)hp bs pl rows n bo arr cells l data count cap:
heap_ptr_at s hp -> w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
vector_words s l data count cap -> w2n bs+80<=w2n bo ->w2n bo+88<=w2n l ->
w2n l+24<=w2n data ->w2n data+8*cap<=w2n arr ->w2n arr+128<=w2n hp ->
(forall c,cells c ->prior_withdrawal_catalog s bo arr pl rows n bs c) ->
(forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->misses_block_instances s hp bs pl rows n bo arr dst) ->
vector_catalog_geometry s l bs pl rows n bo arr cells.
Proof.
intros Hp Limit Width Size Values Bs Lo Head End Fit Catalog Miss.
exists hp,data,count,cap;split;[exact Hp|split;[exact Limit|split;[exact Width|split;[exact Size|split;[exact Values|]]]]].
intros c C;pose proof(Catalog c C)as Cat.
pose proof Cat as((_ & _ & Pl & _) & _).
assert(A:forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->~catalog_read_word s hp bs pl rows n bo arr c dst).
{ intros dst D E;apply(catalog_gap_excludes_word s hp bs pl rows n bo arr c dst Hp Cat);try lia;auto. }
split.
- intros off In;apply A;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros Room;apply A;unfold word_add,word_mul;rewrite !w2n_n2w.
all:change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia.
Qed.
End Qz1651.

Module Qz1652.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz1627 Qz1638 Qz31b Qz4a Qz1617 Qz1631.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz161f Qz1640 Qz161b Qz104d Qzc5b Qzd1f Qzc0b Qzd59.
Definition receipt_catalog_seed {F}(start first:state 64 F)bs pl rows n bo arr:=
exists pub rcs count,reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
gas_cell first bo 32=Word rcs /\w2n bs+80<=w2n bo /\w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr /\
forall hp dst,w2n bo<=w2n dst ->misses_block_instances first hp bs pl rows n bo arr dst.
Theorem initialized_receipt_catalog_seed input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
receipt_catalog_seed start first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(beacon_receipt_request_order input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & rcs & req & count & Pub & Count & B' & _ & Space & End & Fields).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) B' At));subst b'.
pose proof C as((Bs & _ & _ & RL & RE & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
destruct Fields as(Bo' & _ & _ & F1).
assert(Blookup:forall k,FLOOKUP(globals first)k=FLOOKUP(globals b)k)by(intro nm;exact(f_equal(fun x=>FLOOKUP(globals x)nm)Frame)).
rewrite Blookup,Bo' in Bo;injection Bo as <-.
assert(Ceq:forall off,gas_cell first out off=gas_cell b out off)by(intro off;exact(f_equal(fun x=>gas_cell x out off)Frame)).
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(F1 56 req(or_introl eq_refl))as(_ & _ & Req).
rewrite Ceq,Req in Arr;injection Arr as <-.
destruct(F1 32 rcs(or_intror(or_introl eq_refl)))as(_ & _ & Rc).
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out0 & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(unique_beacon_call_state start b0 b (proj1 M) B0 At));subst b0.
destruct W as(_ & Owner & _);rewrite Blookup,Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(state_frame f0))(strlit "bo")=Some(ValWord out0))in Name;rewrite Fm in Name.
change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord out0))in Name;rewrite Bo' in Name;injection Name as <-.
assert(I:initial_block_tables first owner)by(change(initial_block_tables(state_frame first)owner);rewrite Frame,<-Fm;exact Initial).
exists pub,rcs,count;split;[exact Pub|split;[exact Count|split;[now rewrite Ceq|]]].
pose proof(proj1(proj2 I))as BsEnd.
split;[lia|split;[exact Space|split;[exact End|]]];intros hp dst Low.
apply(initial_block_instances_end first hp owner pl rows n out req dst);[lia|exact I|lia].
Qed.
End Qz1652.

Module Qz1653.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz6f8 Qz8ad Qz173 Qz38a.
Import Qz159 Qz1c3 Qzc5b Qz1c2 Qzc5e Qz2ac Qz3b8 Qz4f9 Qzc5a Qz50 Qz51 Qz1 Qz8c Qz2b5 Qzd4 Qze7 Qz9f.
Import Qzc5f.
Theorem timed_transaction_array_publication {F}(start u:state 64 F) lower:mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start receipt_alloc u ->lower<=clock u ->
exists bo array n top,has_word u(strlit "ntx")n /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 24)%w /\gas_cell u bo 24=panSem.Word array /\
w2n bo+88<=w2n array /\w2n array+w2n(array_bytes n)<=w2n top /\heap_ptr_at u top /\w2n top<=w2n heap_limit /\array=heap_next bo(n2w 88).
Proof.
intros M B Stand Pair Site Time.
destruct(recover_route _ _ _ _ start u block_array_path (proj1 M) Site) as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
assert(PriorTime:lower<=clock s).
{ pose proof(child_clock_bound _ _ _ _ Ea)as A;pose proof(child_clock_bound _ _ _ _ Eb)as B1;pose proof(child_clock_bound _ _ _ _ Ec)as C1;pose proof(child_clock_bound _ _ _ _ Ed)as D1;lia. }
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin PriorTime).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O);pose proof(path_mapped _ _ _ _ M Begin) as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a)) by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b)) by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc) as(Bo & Pa & Oa & Gap).
assert(G:globals b=globals a) by(apply(clearing_block_globals a b bo (proj1(mapped_preserved _ _ _ _ Alloc Ms)) Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(heap_next bo(n2w 88)));lia|exact Clear]).
set(array:=heap_next bo(n2w 88)) in *.
assert(Pb:arena_pointers b array fp sp) by(unfold arena_pointers;rewrite G;exact Pa).
assert(Mb:mapped b) by(exact(mapped_preserved _ _ _ _ Clear (mapped_preserved _ _ _ _ Alloc Ms))).
destruct(installed_binding_edge [seq_second] at_receipt_array _ _ _ _ _ receipt_alloc b c (proj2(proj2 block_array_path)) (proj1 Mb) Ec) as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(count_bytes_read b vs Args) as(n & Ntx & ->);set(top:=heap_next array(array_bytes n)).
rewrite(proj1 Mb) in L;destruct(alloc_array_call _ _ _ _ (dec_clock b) mid array fp sp val (proj1 Mb) Pb Oa L Run) as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qz2b5.preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);change(globals(set_locals ls(dec_clock b))) with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid)) in *.
assert(Wrote:evaluate(tx_store,bound)=(None,d)) by(inversion Ed;subst;assumption).
assert(V:has_word bound(strlit "txs")array) by(unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(stored_word bound d _ (loc "txs") _ array (gas_address_eval bound _ _ 24 Gb) V Wrote) as(D & Value & _).
destruct(store_keeps_bindings _ _ _ _ Wrote) as(Ld & Gd).
exists bo,array,n,top;split;[unfold has_word;rewrite Ld;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold heap_ptr_at;rewrite Gd;exact(proj1 Pm)|split;[exact(proj1(proj2 Om))|reflexivity]]]]]]].
Qed.
End Qz1653.

Module Qz1654.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qzcb8 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Import Qzd21 Qzc5b Qzc5a Qz104d.
Import Qz163a Qz163e Qzcb9 Qzd1f Qz4a Qz5d5 Qz31b.
Import Qz1653 Qz1640.
Lemma from_encoded_array {F}(pub sys:state 64 F)bo txs lim:
mapped pub ->output_fields pub bo lim [(24,txs)] ->reached receipt_alloc pub sysbody sys ->
exists t rcs req count,has_word pub(strlit "ntx")count /\reached receipt_alloc pub after_request_publish t /\
reached after_request_publish t sysbody sys /\lim<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros M La Ar.
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(24,txs)] _
M ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof B as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(32,rcs);(24,txs)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair (strlit "reqs")req_args 56 after_request_publish c sys bo _ [(32,rcs);(24,txs)] _
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists t,rcs,req,n;exact(conj Ntx(conj(reached_trans _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))).
Qed.

Import Qzd23 Qzcc1 Qz1400.
Theorem initialized_encoded_descriptor_arrays input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists pub b bo txs rcs req count,reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(receipt_request_allocation_order s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
assert(Tm:lower<=clock pub)by(pose proof(path_clock_bound _ _ _ _ Later);lia).
destruct(timed_transaction_array_publication start pub lower M (declaration_base _ _ _ D) U P Root Tm)
as(out & txs & c & top & C & G & Dom & Slot & Gap & Fit & H & Hi & Exact).
unfold has_word in C;rewrite Count in C;injection C as <-.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root Tm Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
assert(L:output_fields pub out(w2n top)[(24,txs)]).
{ split;[exact G|split;[lia|split;[exists top;exact(conj H(conj (N.le_refl _) Hi))|]]].
intros j x [E|[]];injection E as <- <-;split;[lia|exact(conj Dom Slot)]. }
destruct(from_encoded_array pub sys out txs _ (path_mapped _ _ _ _ M Root)L Later)
as(y & rc & reqs & c & C & Y & Next & Rc & Req & Fields2).
unfold has_word in C;rewrite Count in C;injection C as <-;rewrite Bytes in Fit,Req.
pose proof(reached_trans _ _ _ _ _ _ Root Y)as Yroot.
destruct(request_fields_reach_builder y sys out (w2n reqs+128) [(56,reqs);(32,rc);(24,txs)] (path_mapped _ _ _ _ M Yroot)
ltac:(intros off v [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia) Fields2 Next)as(b & B & LaterB & Fb).
pose proof(reached_trans _ _ _ _ _ _ Yroot B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ LaterB);lia))as Arena.
rewrite bal_site_shape in LaterB.
destruct(reach_first _ _ _ _ LaterB)as[(Bad & _)|(phrase & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ out _ _ Mb Arena Fb H)as AfterFields end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & EndPath)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl EndPath)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,out,_,rc,reqs,count;split;[exact Root|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|]]].
refine(conj EndPath(conj Gap(conj _ (conj _ AfterFields))));lia.
Qed.
End Qz1654.

Module Qz1655.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz1627 Qz1638 Qz31b Qz4a Qz1617 Qz1631.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz161f Qz1640 Qz161b Qz104d Qzc5b Qzd1f Qzc0b Qzd59.
Import Qz1642 Qz1651 Qz1650 Qz1044 Qzd46 Qz1393 Qz1652.
Import Qz1654 Qz15ec.
Definition encoded_descriptor_seed {F}(start first:state 64 F)bo arr:=
exists pub count txs rcs,reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
output_fields first bo(w2n arr+128)[(56,arr);(32,rcs);(24,txs)] /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr.
Theorem first_encoded_descriptor_seed input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
encoded_descriptor_seed start first bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_encoded_descriptor_arrays input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & txs & rcs & req & cnt & Pub & Count & At' & _ & Space & Tx & Rc & Fields).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) At' At));subst b'.
assert(F:output_fields first out(w2n req+128)[(56,req);(32,rcs);(24,txs)]).
{ change(output_fields(state_frame first) out(w2n req+128)[(56,req);(32,rcs);(24,txs)]);rewrite Frame;exact Fields. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F)) 56 req (or_introl eq_refl))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
exists pub,cnt,txs,rcs;exact(conj Pub(conj Count(conj F(conj Space(conj Tx Rc))))).
Qed.
End Qz1655.

Module Qz1656.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qzce0 Qz8cb Qzd63 Qz10e3 Qz10e0 Qz1393 Qz8c7.
Definition block_receipt_rows {F}(s:state 64 F)bs bo arr:=
forall hp items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->receipt_separated_items bo arr items.

Theorem ordinary_fresh_table_partition {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock pre ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->
gas_cell m bo 24=gas_cell pre bo 24 /\
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
forall h os fs,List.Forall2(represents_block_row m bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row m tx)tx_rows fs ->
instance_group m h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(os++fs) ->
heap_ptr_at pre tx /\w2n arr+128<=w2n tx /\
List.Forall2(represents_block_row pre bs)(block_rows++[account_index_table])os /\
(forall r,List.In r os ->instance_ready pre tx r) /\
forall r,List.In r fs ->forall b bytes,instance_segments r b bytes ->w2n tx<=w2n b.
Proof.
intros M B U P Cut At Run ((Bs & PlLo & PlEnd & RowsMin & RowsEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _).
destruct Ix as(hp & journal & buf0 & items & r & H & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
destruct(fresh_call_block_frame start pre m lower M B At U P Cut Run)as(base & Ptr & T & Bg & Dom & Byte & Older).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
- intros tx log buf G h os fs Ob Tr Group.
pose proof G as(h' & _ & _ & _ & _ & _ & BsEnd & _ & _ & Ts & _);rewrite T in Ts;injection Ts as <-.
pose proof(block_bindings_older pre m bs hp items ltac:(lia) BsEnd Dom Older Bl)as Bm.
assert(Gm:instance_group m hp (buffer_block_regions bs pl rows n journal bo arr buf0)items).
{ refine(group_data_frame pre m hp hp _ items Gr (N.le_refl _) Dom Byte _).
intros item base len a I Seg [Left Right];pose proof(proj1(proj1 Gr item I))as Ready.
destruct(instance_span pre hp item base len Ready Seg);pose proof(proj1 Ready);unfold sourceBase in *;apply Older;lia. }
assert(Same:items=os).
{ apply(bound_instance_list_unique m hp h bs _ items os Bm Ob);intros item I.
- exact(proj1(proj1 Gm item I)).
- exact(proj1(proj1 Group item (in_or_app _ _ _ (or_introl I)))). }
subst os;split;[exact H|split;[lia|split;[exact Bl|split;[exact(fun item I=>proj1(proj1 Gr item I))|]]]].
destruct(fresh_record_geometry start pre m M B At Run)as(base & stop & Low & Next & Name & Top & Al & Size & Tables).
rewrite T in Name;injection Name as <-.
destruct(record_instances m hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)as(fresh & Bind & Ordered).
assert(Eq:fresh=fs).
{ apply(bound_instance_list_unique m stop h hp _ fresh fs Bind Tr);intros item I.
- destruct(ordered_instance_range m stop fresh _ item Ordered I)as(endp & _ & Max & Ready).
exact(instance_grow_floor m endp stop item Ready Max).
- exact(proj1(proj1 Group item (in_or_app _ _ _ (or_intror I)))). }
subst fs;intros item I b bytes Sg;destruct(ordered_instance_range m stop fresh _ item Ordered I)as(endp & Min & Max & Ready).
pose proof(proj1(instance_span m endp item b bytes Ready Sg));lia.
Qed.
Theorem ordinary_fresh_receipt_guards {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock pre ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->block_receipt_rows pre bs bo arr ->
gas_cell m bo 24=gas_cell pre bo 24 /\
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros M B U P Cut At Run C Sep.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(Word & Partition).
split;[exact Word|]. intros tx log buf Group h os fs Bl Tr G.
destruct(Partition tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply combine_receipt_gap;[exact(Sep tx os Bind Ready)|].
intros r I b bytes Sg;pose proof(Fresh r I b bytes Sg);unfold segment_apart,receipt_region_size;left.
destruct C as(_ & (idx & hp & key & l & block & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _);lia.
Qed.
End Qz1656.

Module Qz1657.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qz184 Qz44f Qzc06 Qz378 Qzc01 Qz6aa Qzd1f Qzd52 Qzd4f Qzd4 Qz4a Qzdf7.
Import Qz6ac.
Import Qz140c Qz140d Qz13ac.
Theorem system_catalog_after_return {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx:
system_builder_geometry en bs tx arr buf floor ->
journal_output_state en bo arr oldidx ->
FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->
output_fields t bo(w2n arr+128)[(56,arr);(64,idx)] ->
block_payload_words t pl rows n bs ->
active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros [Buf Order KeyEnd Base Align High Floor]
(h & key & l & owner & old & H & K & L & Cap & Low & Before & End & Gap & Out & Read)
Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as <-;rewrite J in L;injection L as <-.
destruct Read as(B & _ & Sponge & _ & _ & Apart & _);rewrite Bs in B;injection B as <-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(scan_recovers_prior_withdrawal_catalog t bs pl rows n bo arr tx log buf cell directory floor Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp & os & fs & Hp & _).
destruct(active_group_journal_read_layout t bs pl rows n bo arr tx log buf hp Group Hp Sponge Apart)as(tab & R).
exists idx,hp,(block_key_address bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End Qz1657.

Module Qz1658.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qz184 Qz44f Qzc06 Qz378 Qzc01 Qz6aa Qzd1f Qzd52 Qzd4f Qzd4 Qz4a Qzdf7.
Import Qz6ac.
Import Qz140c Qz140d Qz13ac.
Import Qz1657 Qz1051 Qz6ad Qzcca Qz17c.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_catalog_key_scope k:=if bool_decide(k=strlit "bal_key_buf")then after_builder_name else after_init_name.
Example system_catalog_key_checks:
forallb(fun k=>forallb(Qz17c.entry_ok k(system_catalog_key_scope k))(functions guestAst) &&
keeps_key k(system_catalog_key_scope k)body)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem system_return_catalog_keys {F}(en t:state 64 F)rv:
code en=guest_table ->evaluate(body,en)=(Some(panSem.Return rv),t) ->
forall k,List.In k [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k.
Proof.
intros C Run k In;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k In)as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(run_keeps_key _ _ Closed (body,en) C Good _ _ Run).
Qed.
End Qz1658.

Module Qz1659.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7.
Import Qz184 Qz44f Qzc06 Qz378 Qzc01 Qz6aa Qzd1f Qzd52 Qzd4f Qzd4 Qz4a Qzdf7.
Import Qz6ac.
Import Qz140c Qz140d Qz13ac.
Import Qzccc Qzfda Qz6ad Qz81 Qz54 Qz5ff Qz3ab Qz159 Qz1c7.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz140e Qzf0d.
Import Qzd65 Qzd62.
Import Qz1656 Qz1620 Qze97 Qz1432 Qz1394 Qz15bc Qz118d Qz1433 Qzd50 Qz1617 Qz1658 Qz382 Qz1615.

Lemma runtime_receipt_rows {F}(s:state 64 F)bs tx msg fence first bo arr owns:
runtime_tables_owning s bs tx msg fence first owns ->owns bo(receipt_region_size bo arr) ->
block_receipt_rows s bs bo arr.
Proof.
intros(h & old & fresh & warm & H & A & Max & BL & TL & Fence & MH & End & Bs & Ts & Bind & Tr & W & Group & _) Own.
assert(Member:forall r,List.In r old ->List.In r((old++fresh)++warm))
by(intros r I;apply in_or_app;left;apply in_or_app;now left).
intros hp xs B Ready.
assert(E:xs=old)by(exact(bound_reusable_rows_unique s hp h bs _ xs old B Bind
(fun r I=>fresh_instance_is_reusable s hp r (Ready r I)) (fun r I=>proj1(proj1 Group r(Member r I))))).
subst xs;intros r I b len S;exact(proj2(proj1 Group r(Member r I)) bo _ b len Own S).
Qed.

Lemma runtime_table_restriction {F}(s:state 64 F)bs tx msg fence first (owns small:word 64->N->Prop):
(forall b len,small b len ->owns b len) ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first small.
Proof.
intros Sub (hp & old & fresh & warm & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Sub b len S)))].
intros r I;destruct(proj1 Gr r I)as(R & Away);split;[exact R|].
intros b len d size S Reg;exact(Away b len d size(Sub b len S)Reg).
Qed.

Lemma registered_catalog_at_heap {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp:
heap_ptr_at s hp ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n hp).
Proof.
intros H(top & parts & records & zones & old & fresh & index & T & D & B & Tr & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Fl & Bound & Regions & _).
unfold heap_ptr_at in H,T;rewrite H in T;injection T as <-.
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(catalog_reads_before_frontier s hp dir parts records zones _ D (N.le_refl _)).
Qed.

Definition wrapper_keys:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"].
Example wrapper_key_checks:forallb(fun k=>keeps_key k(system_catalog_key_scope k)message_wrapper)wrapper_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem registered_wrapper_layout {F}(s t:state 64 F)packet bs pl rows n bo arr tx log buf ws dir floor msg fence first stop owns:
mapped s ->evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)s ->
system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns bo(receipt_region_size bo arr) ->
runtime_tables_owning t bs tx msg fence first(add_interval owns packet stop) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) ->
(forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)t /\block_receipt_rows t bs bo arr.
Proof.
intros M Run (Out & All) Geo Sk J Cover Gap Tables Scan Keep.
pose proof(All ws eq_refl)as(Payload & (idx & Journal) & _).
pose proof(proj1 Payload)as Bs.
pose proof Tables as(hp & old & fresh & warm & H & A & Max & BsEnd & TxEnd & Fence & Msg & Top & Bt & _).
assert(Names:forall k,List.In k wrapper_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof((proj1(forallb_forall _ _)) system_catalog_key_checks k I)as C.
apply Bool.andb_true_iff in C as(Closed & _).
exact(run_keeps_key _ _ Closed (message_wrapper,s) (proj1 M)
((proj1(forallb_forall _ _)) wrapper_key_checks k I) _ _ Run). }
assert(Pay:block_payload_words t pl rows n bs).
{ destruct Payload as(_ & P & PE & R & RE & Row & Count);split;[exact Bt|].
repeat split;try assumption;unfold gas_cell;rewrite Keep by(unfold system_early_catalog_cells;cbn[List.In];tauto);assumption. }
assert(Fields:output_fields t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Journal as(h & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & Bound & _ & Fields) & _).
split;[rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (message_wrapper,s)(proj1 M) eq_refl _ _ Run);exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact H|pose proof Geo as[_ _ _ Base _ High _];lia]|]].
intros off v I;destruct(Fields off v I)as(Fit & Dom & Read);split;[exact Fit|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold gas_cell;rewrite Keep;[exact Read|]. unfold system_early_catalog_cells;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto. }
pose proof(runtime_tables_with_packet t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction t bs tx msg fence first _ _ (fun b len P=>match P with or_introl x=>or_introl(Cover b len x)|or_intror x=>or_intror x end) Tables))as Gr.
pose proof(reusable_system_catalog_after_return s t bs pl rows n bo arr tx log buf ws dir floor idx idx (w2n hp) msg fence first
Geo Journal Sk Bs J Names Fields Pay Gr (registered_catalog_at_heap t bs pl rows n bo arr tx log buf ws dir floor packet _ hp H Scan))as Cat.
split;[split;[|intros c ->;exact Cat]|exact(runtime_receipt_rows t bs tx msg fence first bo arr _ Tables (or_introl Gap))].
apply(catalog_request_output_value t bo arr pl rows n bs ws _ Cat).
unfold gas_cell;rewrite Keep by(unfold system_early_catalog_cells;cbn[List.In];tauto).
exact(request_output_count_value s bo arr _ Out).
Qed.
End Qz1659.

Module Qz165a.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz15c6 Qz15bf Qz15c5 Qz1342 Qze97 Qze99 Qzf0d Qz111f Qzd5a Qz114a Qz159 Qzc09 Qzc08 Qz1659 Qz107e Qz4f Qz18 Qz1321 Qz378 Qz670 Qzc0c Qzd60 Qzd5d Qz6aa Qz8c5 Qzd65 Qzd4 Qzde Qzd57 Qz5.
Open Scope N_scope.

Section Footprint.
Context {F:Type}(s:state 64 F)(bs tx msg fence first dir hp:word 64)(owns:word 64->N->Prop).
Local Abbreviation bound os fs warm:=
(List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows warm).
Definition registered_read_cell (a:word 64):=
(exists os fs warm,bound os fs warm /\w2n bs+80<=w2n hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\reusable_instance_group s hp owns((os++fs)++warm) /\
lookup_layout_cell bs tx msg((os++fs)++warm)a) \/
(exists parts records zones b len,catalog_directory s hp dir parts records zones /\
directory_read_piece s hp dir parts records zones b len /\contained_word b len a) \/
(exists ix b len,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) /\
instance_ready s hp ix /\instance_segments ix b len /\contained_word b len a).

Lemma registered_read_below a:registered_read_cell a ->w2n a+8<=w2n hp.
Proof.
intros[(os & fs & ws & _ & B & T & H & Group & Cell)|[(ps & rs & zs & b & len & D & P & C)|(ix & b & len & Name & R & S & C)]].
- destruct Cell as[C|[C|[C|(r & b & len & In & S & C)]]];unfold contained_word in C;try lia.
destruct(proj1 Group r In)as((Low & _ & Str & Ready) & _).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Ready Low Str b len S);lia.
- pose proof(directory_piece_bounds _ _ _ _ _ _ D b len P);unfold contained_word in C;lia.
- pose proof(instance_span s hp ix b len R S);unfold contained_word in C;lia.
Qed.

Theorem registered_read_frame (t:state 64 F) pl rows n bo arr log buf ws floor packet bytes top:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,registered_read_cell a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M (Group & Catalog) Ptr Stop Al Grow Keys Dom Byte Keep.
pose proof Group as(h & os & fs & warm & L).
assert(H:heap_ptr_at s h)by exact(proj1 L).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
change(owned_rollback_layout s bs tx msg fence first hp os fs warm owns)in L.
pose proof L as(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
assert(W:forall os fs warm,bound os fs warm ->reusable_instance_group s hp owns((os++fs)++warm) ->forall a,lookup_layout_cell bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros os0 fs0 warm0 Bound G a C;apply Keep;left;exists os0,fs0,warm0;split;[exact Bound|];repeat (split;[lia|]);exact(conj G C). }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns Group H)as(os' & fs' & w' & B & T & A & Gr' & Recover).
exact(Recover t top Stop Al Grow (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte (W _ _ _ (conj B(conj T A)) Gr')).
- refine(cold_catalog_grows s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top os fs warm
M Catalog L _ Stop (proj1 Grow) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [B|[T|[Msg|(r & b & len & In & S & C)]]];apply(W _ _ _ (conj Block(conj Tx Warm)) Gr);unfold lookup_layout_cell;try tauto.
right;right;right;exists r,b,len;repeat split;try assumption;try apply C;apply in_or_app;auto.
+ intros ps rs zs D b len P a C;apply Keep;right;left;exists ps,rs,zs,b,len;auto.
+ intros ix Name Ready b len S a C;apply Keep;right;right;exists ix,b,len;auto.
Qed.
End Footprint.
End Qz165a.

Module Qz165b.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz670 Qzd60 Qz6a8 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Lemma message_prefix_region bs pl rows n bo arr tx log builder msg_fence first:
message_table_regions bs pl rows n bo arr tx log builder msg_fence first (n2w 88)(w2n bs+80-88).
Proof. left;left;do 5 right;auto. Qed.
Lemma table_segment_above_prefix {F}(s:state 64 F)hp r (bs:word 64) base len:
reusable_instance_ready s hp r ->instance_segments r base len ->
segment_apart(n2w 88)(w2n bs+80-88)base len ->w2n bs<=w2n base.
Proof.
intros(Base & Width & Wide & Rep) Seg Sep.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(Low & Pos & _).
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma runtime_below_block_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len (message_prefix_region bs pl rows n bo arr tx log builder fence first) Seg).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End Qz165b.

Module Qz165c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15c6 Qz165a Qz15bf Qz165b Qz15c5 Qzd5b Qz1321 Qz1342 Qzc06 Qz378 Qz1390 Qz1180 Qz111f Qz15bc Qz114b Qz18 Qz4f Qz8b2 Qz15c3 Qzf0d Qz6aa Qz159 Qzd5d Qz54 Qzde Qzc0c.
Import Qz114a Qzc09 Qze99 Qz107e Qze97 Qz670.
Open Scope N_scope.
Theorem registered_heap_above {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes lo:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n heap_limit ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M (G & Cat) Prefix Low Floor Arr Keys Dom Byte Words.
destruct G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact H).
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply Words;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
destruct Ready as(Base & _ & Str & Live).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Str b len Seg).
apply Words;lia. }
split.
- assert(G:runtime_tables_owning s bs tx msg fence first owns)by(exists hp,old,fresh,warm;exact L).
destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs D Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ D b len Piece);destruct D as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
apply Words;unfold contained_word in C;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
apply Words;unfold contained_word in C;lia.
Qed.
End Qz165c.

Module Qz165d.
Import Base.
Import words.
Import string.
Import mlstring.
Import Qze6b Qze6a.
Open Scope N_scope.
Definition blob_effect f:=stack_effect f ||bool_decide(f=strlit "calculate_blob_gas_price").
Example blob_opcode_checked:opcode_effect_check blob_effect 3(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz165d.

Module Qz165e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e Qz48f Qz490.
Fixpoint primitive_evm_error_free (allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>primitive_evm_error_free allow a && primitive_evm_error_free allow b
|Dec _ _ _ q|While _ q=>primitive_evm_error_free allow q
|panLang.Call None f _|panLang.Call (Some(_,None)) f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && primitive_evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Primitive _ _ _|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma primitive_evm_error_free_sound {F} allow: (forall f,allow f=true ->@callee_avoids F f) ->
forall p,primitive_evm_error_free allow p=true ->@avoids_evm_error F p.
Proof.
intros Env p;induction p;intro B;cbn [primitive_evm_error_free] in B.
all:try solve[intros s t err C;exact(nonthrowing_loop_sound (_,s) B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _)in E|]|];discriminate E].
all:try solve[apply avoids_dec;auto|apply avoids_loop;auto|apply avoids_shared_store|apply avoids_external_call].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_branch;auto].
all:try solve[apply avoids_foreign_raise;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_bound;auto].
destruct o as[[dst [[tag[key h]]|]]|];[discriminate B|apply avoids_plain_call;auto|apply avoids_tail_call;auto].
Qed.
Fixpoint primitive_evm_safe_callee (fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP guest_table name with
|Some(_, (p,_))=>primitive_evm_error_free(primitive_evm_safe_callee k)p|None=>false end end.
Lemma primitive_evm_safe_callee_sound {F} fuel name:primitive_evm_safe_callee fuel name=true ->@callee_avoids F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn [primitive_evm_safe_callee] in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP guest_table name) as[[ps[b sh]]|] eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(primitive_evm_error_free_sound _ (fun f=>IH f) b H).
Qed.

Import Qz121e.
Example blob_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)blob_price_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma blob_price_avoids_error {F}:@avoids_evm_error F blob_price_body.
Proof. exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 11) _ blob_cannot_raise_evm). Qed.
End Qz165e.

Module Qz165f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Open Scope N_scope.
Import Parameters.
Import Qz173 Qz1 Qz81 Qz3 Qz5 Qz40 Qz18 Qz54 Qz476 Qz47f Qze75 Qza1 Qz2c Qz1a9 Qz1b3 Qz480 Qz470 Qze3 Qz899 Qz1b0.
Local Opaque evaluate guest_table.
Lemma call_handler_return {F} root (start s z:state 64 F) op ret:
op=244 \/op=250 -> code s=guest_table ->has_word s(strlit "op")(n2w op) ->
reached root start dispatcher s -> evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->
exists en t value,reached root start(function_body(opcode_decl op))en /\
state_frame en=state_frame s /\evaluate(function_body(opcode_decl op),en)=(Some(panSem.Return value),t) /\state_frame z=state_frame t.
Proof.
intros Op C O At Run.
assert(Route:exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(activation_name op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n & R).
pose proof(reached_dispatch_route _ _ _ _ _ _ _ R O At)as Leaf.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Same & _);rewrite Same in Run.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & val & t & [= <-] & L & Body & Post).
assert(Fn:FLOOKUP guest_table(activation_name op)=Some([], (function_body(opcode_decl op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body) as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn [evaluate_body extra.OPT_MMAP] in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:Qz81.entry_call s(activation_name op)[](function_body(opcode_decl op))ls sh)by(exists [];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _ <-;reflexivity]].
Qed.

Lemma normal_call_has_clock {F} kind f args (s t:state 64 F) :
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z. rewrite evaluate_eqn in E. cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate E].
rewrite Z in E;discriminate E.
Qed.
Lemma reached_dispatch_entry {F} root(start s t:state 64 F) op:
code s=guest_table ->reached root start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
evaluate(frame_dispatch_call,s)=(None,t) ->reached root start dispatcher(dispatch_entry s op).
Proof.
intros C At Fetch E.
assert(Fn:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY |+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite C,Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
assert(Tick:clock s<>0).
{ exact(normal_call_has_clock _ _ _ s t E). }
assert(Enter:Qz81.entry_call s(strlit "op_dispatch")[frame_opcode_fetch] dispatcher(FEMPTY |+ (strlit "op",ValWord op))One).
{ exists [ValWord op];split;[cbn[extra.OPT_MMAP];rewrite Fetch;reflexivity|exact(conj L Tick)]. }
eapply reached_child;[exact At|apply(called_run _ _ _ _ _ _ _ Enter)].
Qed.
End Qz165f.

Module Qz1660.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz121e Qz11c7 Qz624 Qz625 Qz927 Qzd2a Qz18 Qz1e Qz5 Qz3 Qz23 Qz450 Qz81 Qz159 Qz4f.
Import Parameters.
Import Qz1580 Qz1577 Qz157d Qze68 Qze6a Qze6b Qz1576 Qz165d Qze72 Qze6f Qze93 Qz2b5 Qz165e Qz165f Qzd4 Qzde Qz4a Qz3d2 Qz479 Qz2ac Qze3 Qz54 Qz55 Qz8c Qzc Qz173 Qz1 Qz17c ProtectedGlobal Qz8b1 Qz1a9 Qz1b3 Qze1 Qz473 Qz2c Qzc08 Qz1b0 Qz42 Qz4f9 Qz2e9 Qz31e.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Definition blob_words_above {F}(initial:state 64 F)lo:=forall en t rv,
reached Qz1e.entry_call initial blob_price_body en ->
evaluate(blob_price_body,en)=(Some(panSem.Return rv),t) ->
forall a,lo<=w2n a ->memory t a=memory en a.
Example blob_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 10)blob_price_body)
(catalog_leaf_keys++[strlit "scratch_ptr";strlit "frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem blob_interval_dispatch {F}(initial s t:state 64 F) ev rec lo:
mapped initial ->reached Qz1e.entry_call initial frame_dispatch_call s ->blob_words_above initial lo ->lo<=scratchStart ->
eval s frame_opcode_fetch=Some(ValWord(n2w 74)) ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Words Low Fetch Fr Rec Gap St Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(dispatch_frame_interval s t ev rec _ lo Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(reached_dispatch_entry _ initial s t (n2w 74)(proj1 Ms) Site Fetch Call)as At.
set(P:=fun x=>catalog_interval s x ev rec lo).
intros z r Run Good.
refine(checked_opcode_effects Qz1e.entry_call initial P
(fun x y D _ _=>catalog_interval_data s x y ev rec lo D) blob_effect _ M 3 (n2w 74)
(dispatch_entry s(n2w 74)) z r blob_opcode_checked eq_refl At (conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl))) Run Good).
intros site f args Check Here x p ls rt o u Visit (Sx & Kx & Wx) Enter Body Flow.
apply orb_true_iff in Check as[Basic|Price].
- destruct(stack_call_catalog_observation Qz1e.entry_call initial x ev rec M Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
- apply bool_decide_spec in Price;subst f.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached Qz1e.entry_call initial blob_price_body en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(blob_price_avoids_error en u ex(proj1 Mx) Body). }
pose proof(Words en u v Inside Body)as W.
assert(Key:forall k,List.In k(catalog_leaf_keys++[strlit "scratch_ptr";strlit "frame_mem_ptr"]) ->
FLOOKUP(globals u)k=FLOOKUP(globals x)k).
{ intros k I;pose proof(proj1(forallb_forall _ _) blob_catalog_keys k I)as Checked.
exact(full_globals_sound k _ (preserves_key_sound k 10) _ Checked en u _ (proj1 Mx) Body). }
assert(Field:forall off,off<=232 ->gas_cell u ev off=gas_cell x ev off).
{ intros off H;apply W;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Key by(cbn;tauto);exact Ex|split;[rewrite Key by(cbn;tauto);exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Key by(cbn;tauto);exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Key by(cbn;tauto);auto.
+ split;[intros k I;rewrite Key by(apply in_or_app;auto);exact(Kx k I)|].
intros a A Bnd;exact(eq_trans(W a A)(Wx a A Bnd)).
Qed.
End Qz1660.

Module Qz1661.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Open Scope N_scope.

Theorem registered_catalog_data_words {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->heap_ptr_at a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->memaddrs out=memaddrs a ->be out=be a ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Dom Byte Keys Words Reg.
pose proof(proj1 Reg)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
- refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros x W;destruct(Fits _ _ Owned)as(_ & _ & Limit);pose proof(Before x W);apply Words;lia.
Qed.

Theorem registered_catalog_dispatch_words {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->heap_ptr_at a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->evaluate(frame_dispatch_call,a)=(None,out) ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Body Keys Words.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
eapply registered_catalog_data_words;eassumption.
Qed.
End Qz1661.

Module RegisteredStackPhrase.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Section RegisteredStackPhrase.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition registered_stack_observation(s:state 64 F):=reg s /\ startup_stack s ev rec /\
forall x,watch x ->memory s x=memory origin x.
Lemma registered_stack_frame s t:state_frame t=state_frame s ->
registered_stack_observation s ->registered_stack_observation t.
Proof.
intros Frame (R & St & W);split;[exact(registered_message_frame s t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Frame R)|split].
- apply(startup_stack_data s t ev rec);[exact(f_equal (@memory_globals F) Frame)|exact St].
- intros x X;exact(eq_trans(f_equal(fun z=>memory z x)Frame)(W x X)).
Qed.
Theorem registered_stack_phrase stmt s t o fuel:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_stack_observation s ->evaluate(stmt,s)=(o,t) ->launch_flow o ->registered_stack_observation t.
Proof.
intros Check M Fr Owned Room Before (R & St & W) Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel o Check M Fr St Run Flow)as(St1 & Keys & Low).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(registered_catalog_data_words s t hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M Ptr Owned Room Before Dom Byte (fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low p(N.le_trans _ _ _ B Max)) R)as(R1 & W1).
split;[exact R1|split;[exact St1|intros a A;exact(eq_trans(W1 a A)(W a A))]].
Qed.
End RegisteredStackPhrase.
End RegisteredStackPhrase.

Module Qz1663.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qzf79 Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzc08 Qze99 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzd62 Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qzebc Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54 Qzdcd.
Local Opaque guest_table guestAst evaluate.
Lemma rt_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->state_frame t=state_frame s ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Rs Fr;exact(rt_same s t _ _ _ _ _ _ _ _ _ _ _ _ Rs(f_equal(@memory 64 F)Fr:memory t=memory s)(f_equal(@globals 64 F)Fr:globals t=globals s)
(f_equal(@memaddrs 64 F)Fr:memaddrs t=memaddrs s)(f_equal(@be 64 F)Fr:be t=be s)).
Qed.
(* The rollback decrement of journal_n keeps the runtime tables. *)
Lemma rt_jn {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first v:w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->state_frame t=state_frame(set_global journal_key v s) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Rs Fr;pose proof Rs as(h & _ & _ & _ & Py & Ay & Hy & _).
assert(Gt:globals t=globals s |+(journal_key,v))by exact(f_equal(@globals 64 F)Fr).
assert(Mt:memory t=memory s)by exact(f_equal(@memory 64 F)Fr).
refine(runtime_tables_across_journal s t bs pl rows n bo arr tx log builder msg fence first h h Rs Py _ Ay(conj(N.le_refl _)Hy)Before After _ _
(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(fun a _ _=>ltac:(rewrite Mt;reflexivity))).
- unfold heap_ptr_at in *;rewrite Gt,FLOOKUP_UPDATE;exact Py.
- rewrite Gt,FLOOKUP_UPDATE;reflexivity.
- rewrite Gt,FLOOKUP_UPDATE;reflexivity.
Qed.
(* The runtime tables at every rollback loop head, given that each rollback htab_set / htab_del keeps them. *)


(* caller_obl(state_restore) with the per-call runtime tables replaced by the tables at entry and the per-call preservation step. *)
End Qz1663.

Module Qz1664.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz54.
Import Qz1321 Qze9a Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz156b Qz145e Qz679 Qz6a3 Qze97.
Import Qz156c Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60 Qzc0c.
Import Qz156e Qzf7b Qzf7d Qzef0 Qz1378 Qz10bf Qz153e Qzf79 Qz66e Qz670.
Import Qz156f Qz154a Qzdcb Qzed5.
Import Qz1570 Qz1663 Qz1550.
Local Opaque guest_table guestAst evaluate.
(* The rollback loop for an arbitrary frame-invariant property, with each call's step seeing the loop head. *)


(* Owner-table rollback history at a state: each tx owner slot 16/48/64 holds a truncate-ready table apart from the journal,
   with retained journal keys for the current count. *)
Definition owner_hist {F}(w:state 64 F)(tx log:word 64):=
forall hp jn,heap_ptr_at w hp ->FLOOKUP(globals w)journal_key=Some(ValWord jn) ->
forall off,List.In off[16;48;64] ->exists r,gas_cell w tx off=Word(table_address r) /\truncate_row w hp r /\
apart_from(fun b n0=>b=log /\n0=journal_bytes)r /\retained_journal_keys w log(w2n jn)hp r.
(* The rollback owner set inside the loop: the current entry's table is the owner table at slot off; the key comes from
   slot 8 and its region from the head's retained history; the remaining count is count-1. *)
End Qz1664.

Module Qz1665.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qze9a Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz156b Qz145e Qz679 Qz6a3 Qze97.
Import Qz156c Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60.
Import Qz156e Qzf7b Qzf7d Qz1378 Qz10bf Qz153e Qzf79 Qz66e Qz670.
Import Qz156f Qz154a Qzed5.
Import Qz1663 Qz1550.
Import Qz1664 Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Local Opaque guest_table guestAst evaluate.
Lemma nodup_app_inv {A}(l1 l2:list A):List.NoDup(l1++l2) ->List.NoDup l1 /\List.NoDup l2.
Proof.
induction l1 as[|a l IH];intros N;cbn in N;[split;[constructor|exact N]|].
inversion N as[|x y Ni Nt];subst;destruct(IH Nt)as(N1 & N2);split;[constructor;[intro I;apply Ni;apply in_or_app;left;exact I|exact N1]|exact N2].
Qed.
(* The tx owner slots 16/48/64 hold three distinct fresh members of the runtime layout. *)
Lemma tx_owner_rows {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f16 f48 f64,List.In f16 fresh /\List.In f48 fresh /\List.In f64 fresh /\
gas_cell s tx 16=Word(table_address f16) /\gas_cell s tx 48=Word(table_address f48) /\gas_cell s tx 64=Word(table_address f64) /\
table_address f16<>table_address f48 /\table_address f16<>table_address f64 /\table_address f48<>table_address f64.
Proof.
intros Lay;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tl & _ & _ & ND & _).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(nodup_app_inv _ _ ND)as(ND1 & _);destruct(nodup_app_inv _ _ ND1)as(_ & Nf).
cbn[List.map]in Nf.
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst.
exists y1,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]].
split;[intro E;apply N1;rewrite E;cbn;tauto|split;[intro E;apply N1;rewrite E;cbn;tauto|intro E;apply N5;rewrite E;cbn;tauto]].
Qed.
Lemma owner_addr_distinct {F}(w:state 64 F) tx f16 f48 f64 off1 off2 r1 r2:
gas_cell w tx 16=Word(table_address f16) ->gas_cell w tx 48=Word(table_address f48) ->gas_cell w tx 64=Word(table_address f64) ->
table_address f16<>table_address f48 ->table_address f16<>table_address f64 ->table_address f48<>table_address f64 ->
List.In off1[16;48;64] ->List.In off2[16;48;64] ->off1<>off2 ->
gas_cell w tx off1=Word(table_address r1) ->gas_cell w tx off2=Word(table_address r2) ->table_address r1<>table_address r2.
Proof.
intros S16 S48 S64 D1 D2 D3 I1 I2 Ne E1 E2 E.
cbn[List.In]in I1,I2;destruct I1 as[<-|[<-|[<-|[]]]];destruct I2 as[<-|[<-|[<-|[]]]];try(apply Ne;reflexivity);
[rewrite S16 in E1;rewrite S48 in E2|rewrite S16 in E1;rewrite S64 in E2|rewrite S48 in E1;rewrite S16 in E2
|rewrite S48 in E1;rewrite S64 in E2|rewrite S64 in E1;rewrite S16 in E2|rewrite S64 in E1;rewrite S48 in E2];
injection E1 as E1;injection E2 as E2;rewrite<-E1,<-E2 in E;auto.
Qed.
Lemma owner_in_items {F}(w:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
runtime_lookup_layout w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In off[16;48;64] ->gas_cell w tx off=Word(table_address r0) ->truncate_row w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Tr;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
destruct(tx_owner_rows w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & I16 & I48 & I64 & S16 & S48 & S64 & _).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[]]]];
[rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];
injection S as E;rewrite(reusable_address_unique w hp hp r0 _(proj1 Tr)(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
(* The full rollback owner set: the runtime tables and the owner history of all three owner slots at the remaining count. *)
Theorem owner_set_full {F}(w en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first count rv off:
runtime_message_tables w bs pl rows n bo arr tx log builder msg fence first ->owner_hist w tx log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n count<=journal_capacity ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)) ->
FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)) ->
(exists value,has_word en(strlit "value")value) ->mapped en ->
List.In off[16;48;64] ->gas_cell w(journal_slot log(count-n2w 1)%w)0=gas_cell w tx off ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos FrEn T K(value & V) Me Ioff Target Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp count H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Hist _ Lt ltac:(rewrite Target;exact Sr))as(key & Kw & JK).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After
(rt_same w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:truncate_row en hp r)by exact(truncate_row_data w en hp r Mem Dom Byt Tr).
assert(Ten:has_word en(strlit "t")(table_address r))by(unfold has_word;rewrite T,Target,Sr;reflexivity).
assert(Ken:has_word en(strlit "key")key)by(unfold has_word;rewrite K,Kw;reflexivity).
assert(Hen':retained_journal_keys en log(w2n(count-n2w 1)%w)hp r).
{ refine(retained_keys_transport w en log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 _ _;unfold gas_cell;rewrite Mem;reflexivity. }
assert(LogHp:w2n log+journal_bytes<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(owner_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->
contained_word base bytes a ->memory fin a=memory w a).
{ intros base bytes a B1 B2 B3 Out Cell;rewrite<-Mem;apply(separated_row_set_word en fin hp r key value rv a(proj1 Tren)Hen Lim Me Ten Ken V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->gas_cell fin tx o0=gas_cell w tx o0).
{ intros o0 O;unfold gas_cell;destruct(Bnd tx 72 Otx)as(L1 & L2 & L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(apart_as_segments _ r)ApO tx 72 Otx)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->gas_cell fin(journal_slot log i)o0=gas_cell w(journal_slot log i)o0).
{ intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(FS log journal_bytes);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(apart_as_segments _ r)Ap log journal_bytes(conj eq_refl eq_refl))|].
unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia. }
destruct(owner_rollback_keys en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields
(match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end)
r hp key value rv(w2n(count-n2w 1)%w)Ren ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)
ltac:(cbn[owner_record];unfold gas_cell in *;rewrite Mem;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)
Tren Hen Al Lim JK Ap Low LogHp ltac:(lia)Hen' Me Ten Ken V Run)
as(Rf & stop & r' & Pst & Grow & Ida & Tf & Kf & ApJ' & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(heap_fold fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp count H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(owner_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(tx_owner_rows w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(owner_addr_distinct w tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+ apply(widen_truncate_row fin hp stop r2 Grow).
apply(truncate_row_segments w fin hp r2 Tr2 ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments w hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(FS b len x Lb Ln Eb(proj1(apart_as_segments _ r)A12 b len Seg)Cell).
+ split;[exact Ap2|].
refine(retained_keys_transport w fin log(w2n(count-n2w 1)%w)(w2n count)hp stop r2 r2 ltac:(lia)eq_refl _
(fun k Rg=>journal_key_region_grow hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
End Qz1665.

Module Qz1666.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60.
Import Qz156e Qzf7b Qzf7d Qz1378 Qz10bf Qz153e Qzf79 Qz66e Qz670.
Import Qz156f Qz154a Qzed5.
Import Qz1663 Qz1550.
Import Qz1664 Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qze9f Qz378.
Local Opaque guest_table guestAst evaluate.
(* owner_hist carries to a later state that keeps the owner tables' segments, the tx record and the journal cells,
   with the heap pointer growing and the count one lower. *)
Lemma owner_hist_keep {F}(w fin:state 64 F) tx log hp count stop:
heap_ptr_at w hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->owner_hist w tx log ->
heap_ptr_at fin stop ->w2n hp<=w2n stop ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
memaddrs fin=memaddrs w ->be fin=be w ->
(forall off r0,List.In off[16;48;64] ->gas_cell w tx off=Word(table_address r0) ->truncate_row w hp r0 ->
forall b len x,instance_segments r0 b len ->contained_word b len x ->memory fin x=memory w x) ->
(forall o0,o0+8<=72 ->gas_cell fin tx o0=gas_cell w tx o0) ->
(forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->gas_cell fin(journal_slot log i)o0=gas_cell w(journal_slot log i)o0) ->
owner_hist fin tx log.
Proof.
intros H Count Pos OH Pst Grow Cf D B SegKeep TxKeep JKeep hp' jn' H' C' off Ioff.
pose proof(heap_fold fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(OH hp count H Count off Ioff)as(r0 & S0 & T0 & A0 & K0).
exists r0;split;[rewrite TxKeep by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);exact S0|].
split;[exact(widen_truncate_row fin hp stop r0 Grow(truncate_row_segments w fin hp r0 T0 D B(SegKeep off r0 Ioff S0 T0)))|].
split;[exact A0|].
refine(retained_keys_transport w fin log(w2n(count-n2w 1)%w)(w2n count)hp stop r0 r0 ltac:(lia)eq_refl _
(fun k Rg=>journal_key_region_grow hp r0 k stop Rg Grow)K0).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
(* A rollback set/delete on a registered inner storage table keeps the runtime tables and the complete owner history. *)
Theorem inner_step_hist {F}(w en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):
runtime_message_tables w bs pl rows n bo arr tx log builder msg fence first ->owner_hist w tx log ->
inner_extended w bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n count<=journal_capacity ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")key ->(deleting=false ->exists value,has_word en(strlit "value")value) ->
mapped en ->evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log.
Proof.
intros Rw OH Ext Ir LogOwn Before After Low Cap Count Pos FrEn Ten Ken V Me Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & ND & Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After
(rt_same w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Layen:runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:reusable_instance_group en hp owns(inners++items))
by exact(runtime_group_data_frame w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Exten:inner_extended en bs pl rows n bo arr tx log builder msg fence first inners).
{ intros hq o2 f2 w2 Lay2.
pose proof Layen as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold en hp hq Hen Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x items ->reusable_instance_ready en hp x)by(intros x I;exact(proj1(proj1 Gen x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready en hp x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique en bs _ hp hp o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique en tx _ hp hp f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique en msg _ hp hp w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gen Ne). }
split;[exact(inner_rollback_extended en fin bs pl rows n bo arr tx log builder msg fence first inners r key rv deleting Exten Ir Ren Me Ten Ken V Run)|].
assert(Iri:List.In r(inners++items))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
(* memory kept by the call outside r's segments below hp *)
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,instance_segments r c k ->segment_apart b len c k) ->
contained_word b len x ->memory fin x=memory w x).
{ intros b len x B1 B2 B3 Ap Cell;rewrite<-Mem.
destruct deleting.
- apply(runtime_delete_writes en fin r hp rv Ready(proj1 Me)Ten Run);intros(c & k & Seg & Cin).
pose proof(Ap c k Seg)as Sp;unfold segment_apart,contained_word in *;lia.
- destruct(V eq_refl)as(value & Vv);apply(separated_row_set_word en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(apart_as_segments(fun b0 n0=>b0=b /\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
assert(OwnKeep:forall b len x,owns b len ->contained_word b len x ->memory fin x=memory w x).
{ intros b len x O Cell;destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
assert(Hfin:exists stop,heap_ptr_at fin stop /\w2n hp<=w2n stop).
{ destruct deleting.
- exists hp;split;[unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|lia].
- destruct(setter_layout_globals en fin hp rv Me Hen Al Lim Run)as(_ & stop & Pst & _ & Span);exists stop;exact(conj Pst(proj1 Span)). }
destruct Hfin as(stop & Pst & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(owner_hist_keep w fin tx log hp count stop H Count Pos OH Pst Grow Cf ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
pose proof(owner_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0 Lay Ioff S0 T0)as I0.
assert(I0':List.In r0(inners++items))by(apply in_or_app;right;exact I0).
pose proof(proj2 Gen r r0 Iri I0'(Ne r r0 Ir I0)b len)as A0.
destruct(proj1 T0)as(L & W & Wide & Rep);destruct(reusable_table_contents_segments w hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(Keep b len x Lb Ln Eb(fun c k Sr=>A0 c k Seg Sr)Cell).
- intros o0 O;unfold gas_cell;apply(OwnKeep tx 72);[left;right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(OwnKeep log journal_bytes _ LogOwn);unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia.
Qed.
End Qz1666.

Module Qz1667.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663 Qz1550.
Import Qz1664 Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qze9f Qz378.
Import Qz1666 Qz156e Qzeb3 Qz1378 Qz153e Qzed5 Qz11b8.
Local Opaque guest_table guestAst evaluate.
Lemma apart_sym a b:apart_from(instance_segments a)b ->apart_from(instance_segments b)a.
Proof. intros H x n0 c k Sb Sa;exact(apart_flip _ _ _ _(H c k x n0 Sa Sb)). Qed.
Lemma group_cons {F}(s:state 64 F) hp owns x rws:reusable_instance_group s hp owns rws ->reusable_instance_ready s hp x ->apart_from owns x ->
(forall q,List.In q rws ->table_address x<>table_address q ->apart_from(instance_segments q)x /\apart_from(instance_segments x)q) ->
reusable_instance_group s hp owns(x::rws).
Proof.
intros(A & B) Rx Ox P;split.
- intros r[<-|I];[exact(conj Rx Ox)|exact(A r I)].
- intros r q[<-|Ir][<-|Iq] Ne.
+ contradiction.
+ exact(proj1(P q Iq Ne)).
+ exact(proj2(P r Ir(fun E=>Ne(eq_sym E)))).
+ exact(B r q Ir Iq Ne).
Qed.
(* A rollback set/delete on a registered inner table carries inner_extended to the exit, with the inner table replaced by its
   (possibly relocated) instance: two consecutive inner operations are supported. *)
Theorem inner_step_ext {F}(w en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):
runtime_message_tables w bs pl rows n bo arr tx log builder msg fence first ->
inner_extended w bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
(forall hp,heap_ptr_at w hp ->truncate_row w hp r) ->(deleting=false ->forall hp,heap_ptr_at w hp ->journal_key_region hp r key) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")key ->(deleting=false ->exists value,has_word en(strlit "value")value) ->
mapped en ->evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
exists r',table_address r'=table_address r /\
inner_extended fin bs pl rows n bo arr tx log builder msg fence first(r'::List.filter(fun q=>negb(bool_decide(table_address q=table_address r)))inners).
Proof.
intros Rw Ext Ir TrW JKW Before After FrEn Ten Ken V Me Run.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & ND & Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:reusable_instance_group en hp owns(inners++items))
by exact(runtime_group_data_frame w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Iri:List.In r(inners++items))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Tren:truncate_row en hp r)by exact(truncate_row_data w en hp r Mem Dom Byt(TrW hp H)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,instance_segments r c k ->segment_apart b len c k) ->
contained_word b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 Ap Cell.
destruct deleting.
- apply(runtime_delete_writes en fin r hp rv Ready(proj1 Me)Ten Run);intros(c & k & Seg & Cin).
pose proof(Ap c k Seg)as Sp;unfold segment_apart,contained_word in *;lia.
- destruct(V eq_refl)as(value & Vv);apply(separated_row_set_word en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(apart_as_segments(fun b0 n0=>b0=b /\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
(* the post state: heap pointer, globals, and the inner table's new instance *)
assert(Post:exists stop r',heap_ptr_at fin stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
table_address r'=table_address r /\truncate_row fin stop r' /\
forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
{ destruct deleting.
- destruct(linked_member_delete en fin hp r rv Ready(proj2 Tren)(proj1 Me)Ten Run)as(Cont & Link).
exists hp,r;split;[unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[exact Al|split;[lia|]].
split;[exact(Qze9f.delete_global_read en fin(strlit "bs")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[exact(Qze9f.delete_global_read en fin(strlit "ts")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[reflexivity|split;[|intros X AX _;exact AX]].
destruct Ready as(B1 & B2 & B3 & _);exact(conj(conj B1(conj B2(conj B3 Cont)))Link).
- destruct(V eq_refl)as(value & Vv).
destruct(setter_layout_globals en fin hp rv Me Hen Al Lim Run)as(Names & stop & Pst & Alt & Span).
destruct(resident_query_truncate_result en fin hp r key value rv Tren Hen Al Lim(journal_region_query hp r key(JKW eq_refl hp H))Me Ten Ken Vv Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
+ exists stop,r;refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))(conj eq_refl(conj _ _)))))));
[exact(widen_truncate_row fin hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
+ unfold heap_ptr_at in Hp2,Pst;rewrite Pst in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))(conj eq_refl(conj Grown _)))))));
intros X AX BX;exact(apart_relocated fin X r hp stop ns ord AX BX Grown). }
destruct Post as(stop & r' & Pst & Alt & Span & Gbs & Gts & Ida & Tr' & ApT).
set(others:=List.filter(fun q=>negb(bool_decide(table_address q=table_address r)))inners++items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\table_address q<>table_address r).
{ intros q I;apply in_app_or in I as[I|I].
- apply filter_In in I as(I & Q);split;[apply in_or_app;left;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q].
- split;[apply in_or_app;right;exact I|intro E;exact(Ne r q Ir I(eq_sym E))]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,instance_segments q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:reusable_instance_group fin stop owns others).
{ apply(runtime_group_data_frame en fin hp stop owns others(group_sub en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1 & L2 & L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:reusable_instance_group fin stop owns(r'::others)).
{ apply(group_cons fin stop owns r' others Gothers(proj1 Tr')).
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(instance_segments q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
exists r';split;[exact Ida|].
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len /\contained_word b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold contained_word in *;lia]. }
destruct Ow as(b & len & O & Cell);destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(layout_rebuild en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layen Pst Alt Span Gbs Gts Dfin Rec).
apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;right;apply in_or_app;right;exact I. }
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x items ->reusable_instance_ready fin stop x)
by(intros x I;exact(proj1(proj1 Gnew x(or_intror(in_or_app _ _ _(or_intror I)))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique fin bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique fin tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique fin msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gnew|].
intros q m[<-|Iq] Im.
- rewrite Ida;intro E;exact(Ne r m Ir Im E).
- apply filter_In in Iq as(Iq & _);exact(Ne q m Iq Im).
Qed.
End Qz1667.

Module Qz1668.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663 Qz1550.
Import Qz1664 Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qz1667 Qze9f Qzeb3.
Local Opaque guest_table guestAst evaluate.
(* The rollback owner delete: the runtime tables (runtime_message_delete, its contents premise from linked_member_delete) and the
   complete owner history at count-1 (the target is not relocated; the rest lies outside its cells). *)
Theorem owner_del_full {F}(w en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first count rv off:
runtime_message_tables w bs pl rows n bo arr tx log builder msg fence first ->owner_hist w tx log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n count<=journal_capacity ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)) ->mapped en ->
List.In off[16;48;64] ->gas_cell w(journal_slot log(count-n2w 1)%w)0=gas_cell w tx off ->
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos FrEn T Me Ioff Target Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp count H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After
(rt_same w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:truncate_row en hp r)by exact(truncate_row_data w en hp r Mem Dom Byt Tr).
assert(Ten:has_word en(strlit "t")(table_address r))by(unfold has_word;rewrite T,Target,Sr;reflexivity).
assert(LogHp:w2n log+journal_bytes<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(owner_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
set(row:=match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end).
assert(Irow:List.In row(owner_rows transaction_fields))by(unfold row;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto).
assert(Field:gas_cell en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(table_address r))
by(unfold row;cbn[owner_record];unfold gas_cell in *;rewrite Mem;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr).
destruct(linked_member_delete en fin hp r rv(proj1 Tren)(proj2 Tren)(proj1 Me)Ten Run)as(Cont & Link).
destruct(runtime_message_delete en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row(table_address r)rv Ren Irow Field Me Ten Run)
as(Rf & _ & _).
{ intros _ hq r0 Hq Rep Rd.
pose proof(heap_fold en hp hq Hen Hq)as E;subst hq.
destruct Rep as((_ & S0) & _);rewrite Field in S0;injection S0 as E0.
rewrite(reusable_address_unique en hp hp r0 r Rd(proj1 Tren)(eq_sym E0));exact Cont. }
split;[exact Rf|].
pose proof(runtime_delete_writes en fin r hp rv(proj1 Tren)(proj1 Me)Ten Run)as Writes.
assert(Keep:forall b len x,(forall c k,instance_segments r c k ->segment_apart b len c k) ->contained_word b len x ->memory fin x=memory w x).
{ intros b len x A Cell;rewrite<-Mem;apply Writes;intros(c & k & Seg & Cin);pose proof(A c k Seg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Hfin:heap_ptr_at fin hp).
{ unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Otx:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->gas_cell fin tx o0=gas_cell w tx o0).
{ intros o0 O;unfold gas_cell;apply(Keep tx 72);[intros c k Seg;exact(ApO tx 72 c k Otx Seg)|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(Bnd tx 72 Otx);lia. }
assert(JKeep:forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->gas_cell fin(journal_slot log i)o0=gas_cell w(journal_slot log i)o0).
{ intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(Keep log journal_bytes);[intros c k Seg;exact(Ap log journal_bytes c k(conj eq_refl eq_refl)Seg)|].
unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia. }
intros hp' jn' H' C' off2 Ioff2.
pose proof(heap_fold fin hp hp' Hfin H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r;split;[rewrite TxKeep by(exact(O8 off Ioff));exact Sr|].
split;[destruct(proj1 Tren)as(B1 & B2 & B3 & _);exact(conj(conj B1(conj B2(conj B3 Cont)))Link)|split;[exact Ap|]].
refine(retained_keys_transport w fin log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
- destruct(OH hp count H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(owner_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(tx_owner_rows w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(owner_addr_distinct w tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split;[apply(truncate_row_segments w fin hp r2 Tr2 ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt));intros b len x Seg Cell;exact(Keep b len x(fun c k Sr0=>A12 b len c k Seg Sr0)Cell)|].
split;[exact Ap2|].
refine(retained_keys_transport w fin log(w2n(count-n2w 1)%w)(w2n count)hp hp r2 r2 ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist2).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
End Qz1668.

Module Qz1669.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663 Qz1550.
Import Qz1664 Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qz1667 Qze9f Qzeb3.
Import Qz1668.
Local Opaque guest_table guestAst evaluate.
(* tx slot 32 (the outer storage table) holds a fresh member distinct from the owner slots 16/48/64. *)
Lemma tx_outer_row {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f32,List.In f32 fresh /\gas_cell s tx 32=Word(table_address f32) /\
forall off r0,List.In off[16;48;64] ->gas_cell s tx off=Word(table_address r0) ->table_address r0<>table_address f32.
Proof.
intros Lay;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tl & _ & _ & ND & _).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(nodup_app_inv _ _ ND)as(ND1 & _);destruct(nodup_app_inv _ _ ND1)as(_ & Nf).
cbn[List.map]in Nf.
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst.
exists y3;split;[cbn;tauto|split;[exact(proj2(proj1 R3))|]].
intros off r0 Io S E;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]].
- pose proof(proj2(proj1 R1))as G1;cbn[record_offset]in G1;rewrite G1 in S;injection S as S;apply N1;rewrite S,E;cbn;tauto.
- pose proof(proj2(proj1 R5))as G5;cbn[record_offset]in G5;rewrite G5 in S;injection S as S;apply N3;rewrite<-E,<-S;cbn;tauto.
- pose proof(proj2(proj1 R7))as G7;cbn[record_offset]in G7;rewrite G7 in S;injection S as S;apply N3;rewrite<-E,<-S;cbn;tauto.
Qed.
Lemma outer_in_items {F}(w:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:
runtime_lookup_layout w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
gas_cell w tx 32=Word(table_address r0) ->truncate_row w hp r0 ->List.In r0((old++fresh)++warm) /\
forall off r1,List.In off[16;48;64] ->gas_cell w tx off=Word(table_address r1) ->table_address r1<>table_address r0.
Proof.
intros Lay S Tr;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
destruct(tx_outer_row w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f32 & I32 & S32 & D).
rewrite S32 in S;injection S as E.
assert(If:List.In f32((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact I32).
rewrite(reusable_address_unique w hp hp r0 f32(proj1 Tr)(proj1(proj1 Gr f32 If))(eq_sym E));split;[exact If|exact D].
Qed.
(* The rollback set / delete on the outer storage table (tx slot 32), with its truncate_row, journal apartness and retained keys
   taken from the reached directory: the runtime tables and the owner history of 16/48/64 at count-1. *)
Theorem outer_step_full {F}(w en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first count rv r(deleting:bool):
runtime_message_tables w bs pl rows n bo arr tx log builder msg fence first ->owner_hist w tx log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n count<=journal_capacity ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
gas_cell w tx 32=Word(table_address r) ->(forall hp,heap_ptr_at w hp ->truncate_row w hp r) ->
apart_from(fun b n0=>b=log /\n0=journal_bytes)r ->(forall hp,heap_ptr_at w hp ->retained_journal_keys w log(w2n count)hp r) ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)) ->
FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)) ->
(deleting=false ->exists value,has_word en(strlit "value")value) ->mapped en ->
gas_cell w(journal_slot log(count-n2w 1)%w)0=gas_cell w tx 32 ->
evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos Sr TrW Ap HistW FrEn T K V Me Target Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
pose proof(TrW hp H)as Tr;pose proof(HistW hp H)as Hist.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After
(rt_same w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:truncate_row en hp r)by exact(truncate_row_data w en hp r Mem Dom Byt Tr).
assert(Ten:has_word en(strlit "t")(table_address r))by(unfold has_word;rewrite T,Target,Sr;reflexivity).
assert(LogHp:w2n log+journal_bytes<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(outer_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Sr Tr)as(Ir & Dout).
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(Irow:List.In(Build_record_table 32 20 24 8)(owner_rows transaction_fields))by(cbn;tauto).
assert(Field:gas_cell en(owner_record transaction_fields bs tx msg)(record_offset(Build_record_table 32 20 24 8))=Word(table_address r))
by(cbn[owner_record record_offset];unfold gas_cell in *;rewrite Mem;exact Sr).
(* memory kept by the call outside r's segments, the heap pointer at exit, and the runtime tables *)
assert(Post:exists stop,heap_ptr_at fin stop /\w2n hp<=w2n stop /\runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,instance_segments r c k ->segment_apart b len c k) ->
contained_word b len x ->memory fin x=memory w x).
{ destruct deleting.
- destruct(linked_member_delete en fin hp r rv(proj1 Tren)(proj2 Tren)(proj1 Me)Ten Run)as(Cont & Link).
destruct(runtime_message_delete en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields _(table_address r)rv Ren Irow Field Me Ten Run)as(Rf & _ & _).
{ intros _ hq r0 Hq Rep Rd;pose proof(heap_fold en hp hq Hen Hq)as E;subst hq.
destruct Rep as((_ & S0) & _);rewrite Field in S0;injection S0 as E0.
rewrite(reusable_address_unique en hp hp r0 r Rd(proj1 Tren)(eq_sym E0));exact Cont. }
exists hp;split;[unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[lia|split;[exact Rf|]].
intros b len x _ _ _ A Cell;rewrite<-Mem;apply(runtime_delete_writes en fin r hp rv(proj1 Tren)(proj1 Me)Ten Run);intros(c & k & Seg & Cin).
pose proof(A c k Seg)as Sp;unfold segment_apart,contained_word in *;lia.
- destruct(V eq_refl)as(value & Vv).
destruct(Hist _ Lt ltac:(rewrite Target;exact Sr))as(key & Kw & JK).
assert(Ken:has_word en(strlit "key")key)by(unfold has_word;rewrite K,Kw;reflexivity).
assert(Hen':retained_journal_keys en log(w2n(count-n2w 1)%w)hp r).
{ refine(retained_keys_transport w en log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 _ _;unfold gas_cell;rewrite Mem;reflexivity. }
destruct(owner_rollback_keys en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 32 20 24 8)
r hp key value rv(w2n(count-n2w 1)%w)Ren Irow Field Tren Hen Al Lim JK Ap Low LogHp ltac:(lia)Hen' Me Ten Ken Vv Run)
as(Rf & stop & r' & Pst & Grow & _ & _ & _ & _ & _).
exists stop;split;[exact Pst|split;[exact Grow|split;[exact Rf|]]].
intros b len x B1 B2 B3 A Cell;rewrite<-Mem;apply(separated_row_set_word en fin hp r key value rv x(proj1 Tren)Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(apart_as_segments(fun b0 n0=>b0=b /\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(A c k Seg))b len(conj eq_refl eq_refl)). }
destruct Post as(stop & Pst & Grow & Rf & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
split;[exact Rf|].
apply(owner_hist_keep w fin tx log hp count stop H Count Pos OH Pst Grow Cf ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
pose proof(owner_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0 Lay Ioff S0 T0)as I0.
pose proof(proj2 Gr r r0 Ir I0(fun E=>Dout off r0 Ioff S0(eq_sym E)))as A0.
destruct(proj1 T0)as(L & W & Wide & Rep);destruct(reusable_table_contents_segments w hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(Keep b len x Lb Ln Eb(fun c k Sr0=>A0 b len c k Seg Sr0)Cell).
- intros o0 O;unfold gas_cell;assert(Otx:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
destruct(Bnd tx 72 Otx)as(L1 & L2 & L3).
apply(Keep tx 72 _ L1 L2 L3(fun c k Seg=>ApO tx 72 c k Otx Seg));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(Keep log journal_bytes _ Low ltac:(change(24<=16777216);lia)LogHp(fun c k Seg=>Ap log journal_bytes c k(conj eq_refl eq_refl)Seg)).
unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia.
Qed.
End Qz1669.

Module Qz166a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663 Qz1550.
Import Qz1664 Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Local Opaque guest_table guestAst evaluate.
Definition rep_inst(r r' q:table_instance):=if bool_decide(table_address q=table_address r)then r' else q.
Lemma rep_addr r r' q:table_address r'=table_address r ->table_address(rep_inst r r' q)=table_address q.
Proof. intros E;unfold rep_inst;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;congruence|reflexivity]. Qed.
Lemma map_rep_rep {F}(s:state 64 F) base r r' rws:forall xs,List.Forall2(represents_block_row s base)rws xs ->
(forall q,List.In q xs ->table_address q=table_address r ->q=r) ->
table_address r'=table_address r ->table_bytes r'=table_bytes r ->table_stride r'=table_stride r ->
List.Forall2(represents_block_row s base)rws(List.map(rep_inst r r')xs).
Proof.
intros xs Fx Uq Ea Eb Es;induction Fx as[|row x rws' xs' Rx Fx IH];[constructor|cbn[List.map];constructor].
- unfold rep_inst;destruct(bool_decide _)eqn:B;[|exact Rx].
apply bool_decide_spec in B;pose proof(Uq x(or_introl eq_refl)B)as ->.
unfold represents_block_row in *;rewrite Ea,Eb,Es;exact Rx.
- apply IH;intros q I;apply Uq;right;exact I.
Qed.
(* Rebuild the runtime layout at fin from given member lists. *)
Lemma layout_rebuild2 {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm old' fresh' warm':
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old' ->List.Forall2(represents_block_row t tx)tx_rows fresh' ->
List.Forall2(represents_block_row t msg)message_access_rows warm' ->
reusable_instance_group t top(message_table_regions bs pl rows n bo arr tx log builder fence first)((old'++fresh')++warm') ->
List.NoDup(List.map table_address((old'++fresh')++warm')) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top old' fresh' warm'.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & _ & _ & _ & _ & _ & Bounds) Stop Al Span BG TG Fo Ft Fw Gt ND.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split;[exact Fo|split;[exact Ft|split;[exact Fw|split;[exact Gt|split;[exact ND|intros b len O;specialize(Bounds b len O);lia]]]]].
Qed.
(* Member replacement: a step that changes one live member r into r' (same address, bytes and stride; ready at the new heap
   pointer; apart from everything below hp) and keeps memory apart from r carries inner_extended to the exit. *)
Theorem ext_member_replace {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->table_address q<>table_address m) ->
List.In r items ->
heap_ptr_at fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,instance_segments r c k ->segment_apart b len c k) ->
contained_word b len x ->memory fin x=memory en x) ->
table_address r'=table_address r ->table_bytes r'=table_bytes r ->table_stride r'=table_stride r ->reusable_instance_ready fin stop r' ->
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') ->
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Uq:forall q,List.In q items ->table_address q=table_address r ->q=r).
{ intros q I E;exact(reusable_address_unique en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(table_address q=table_address r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\table_address q<>table_address r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I & Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,instance_segments q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:reusable_instance_group fin stop owns others).
{ apply(runtime_group_data_frame en fin hp stop owns others(group_sub en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1 & L2 & L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:reusable_instance_group fin stop owns(r'::others)).
{ apply(group_cons fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(instance_segments q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len /\contained_word b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold contained_word in *;lia]. }
destruct Ow as(b & len & O & Cell);destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(represents_block_row fin bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(represents_block_row fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(represents_block_row fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=rep_inst r r').
assert(UqO:forall q,List.In q old ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q & <- & Iq).
unfold rp,rep_inst;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,rep_inst;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(layout_rebuild2 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(map_rep_rep fin bs r r' _ old Bo UqO Ea Eb Es)(map_rep_rep fin tx r r' _ fresh To UqF Ea Eb Es)(map_rep_rep fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>table_address(rp x))table_address(fun q=>rep_addr r r' q Ea));exact ND. }
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tl' & Wl' & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->reusable_instance_ready fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(rows_unique fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(rows_unique fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(rows_unique fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0 & <- & Im0).
unfold rp;rewrite(rep_addr r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End Qz166a.

Module Qz166b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663 Qz1550.
Import Qz1664 Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Local Opaque guest_table guestAst evaluate.
(* A rollback set/delete on a live member (owner or outer table) carries inner_extended to the exit. *)
Theorem member_step_ext {F}(w en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):
runtime_message_tables w bs pl rows n bo arr tx log builder msg fence first ->
inner_extended w bs pl rows n bo arr tx log builder msg fence first inners ->
(forall hp old fresh warm,runtime_lookup_layout w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm)) ->
(forall hp,heap_ptr_at w hp ->truncate_row w hp r) ->(deleting=false ->forall hp,heap_ptr_at w hp ->journal_key_region hp r key) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")key ->(deleting=false ->exists value,has_word en(strlit "value")value) ->
mapped en ->evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros Rw Ext IrW TrW JKW Before After FrEn Ten Ken V Me Run.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & ND & Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
pose proof(IrW hp old fresh warm Lay)as Ir.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:reusable_instance_group en hp owns(inners++items))
by exact(runtime_group_data_frame w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Tren:truncate_row en hp r)by exact(truncate_row_data w en hp r Mem Dom Byt(TrW hp H)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,instance_segments r c k ->segment_apart b len c k) ->
contained_word b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 Ap Cell.
destruct deleting.
- apply(runtime_delete_writes en fin r hp rv Ready(proj1 Me)Ten Run);intros(c & k & Seg & Cin).
pose proof(Ap c k Seg)as Sp;unfold segment_apart,contained_word in *;lia.
- destruct(V eq_refl)as(value & Vv);apply(separated_row_set_word en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(apart_as_segments(fun b0 n0=>b0=b /\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
assert(Post:exists stop r',heap_ptr_at fin stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row fin stop r' /\
forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
{ destruct deleting.
- destruct(linked_member_delete en fin hp r rv Ready(proj2 Tren)(proj1 Me)Ten Run)as(Cont & Link).
exists hp,r;split;[unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[exact Al|split;[lia|]].
split;[exact(Qze9f.delete_global_read en fin(strlit "bs")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[exact(Qze9f.delete_global_read en fin(strlit "ts")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|intros X AX _;exact AX]]]].
destruct Ready as(B1 & B2 & B3 & _);exact(conj(conj B1(conj B2(conj B3 Cont)))Link).
- destruct(V eq_refl)as(value & Vv).
destruct(setter_layout_globals en fin hp rv Me Hen Al Lim Run)as(Names & stop & Pst & Alt & Span).
destruct(resident_query_truncate_result en fin hp r key value rv Tren Hen Al Lim(journal_region_query hp r key(JKW eq_refl hp H))Me Ten Ken Vv Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
+ exists stop,r;refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))
(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))))));
[exact(widen_truncate_row fin hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
+ unfold heap_ptr_at in Hp2,Pst;rewrite Pst in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))
(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))))));
intros X AX BX;exact(apart_relocated fin X r hp stop ns ord AX BX Grown). }
destruct Post as(stop & r' & Pst & Alt & Span & Gbs & Gts & Ea & Eb & Es & Tr' & ApT).
exact(ext_member_replace en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin
Keep Ea Eb Es(proj1 Tr')ApT).
Qed.
End Qz166b.

Module Qz166c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Local Opaque guest_table guestAst evaluate.
(* restore_inv_heads with the set branch's value local passed to the step. *)


(* inner_extended restricts to any list whose members are, by address, ready instances of the original list. *)
Lemma ext_sub_addr {F}(u:state 64 F) bs pl rows n bo arr tx log builder msg fence first(L M:list table_instance):
inner_extended u bs pl rows n bo arr tx log builder msg fence first L ->
(forall q,List.In q M ->exists q',List.In q' L /\table_address q'=table_address q) ->
(forall q hp,List.In q M ->heap_ptr_at u hp ->reusable_instance_ready u hp q) ->
inner_extended u bs pl rows n bo arr tx log builder msg fence first M.
Proof.
intros Ext Sub Rd hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
pose proof Lay as(H & _).
assert(In:forall q,List.In q M ->List.In q L).
{ intros q I;destruct(Sub q I)as(q' & I' & E).
rewrite(reusable_address_unique u hp hp q q'(Rd q hp I H)(proj1(proj1 Gr q'(in_or_app _ _ _(or_introl I'))))(eq_sym E));exact I'. }
split.
- apply(group_sub u hp _(L++(old++fresh)++warm));[|exact Gr].
intros x I;apply in_app_or in I as[I|I];apply in_or_app;[left;exact(In x I)|right;exact I].
- intros q m Iq Im;exact(Ne q m(In q Iq)Im).
Qed.
Lemma hist_frame {F}(x y:state 64 F) tx log:state_frame y=state_frame x ->owner_hist x tx log ->owner_hist y tx log.
Proof.
intros E Hx hp jn H C off Io.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
destruct(Hx hp jn ltac:(unfold heap_ptr_at in *;rewrite<-Gl;exact H)ltac:(rewrite<-Gl;exact C)off Io)as(r & S & T & A & K).
exists r;split;[unfold gas_cell in *;rewrite Mem;exact S|split;[exact(truncate_row_data x y hp r Mem Dom Byt T)|split;[exact A|]]].
refine(retained_keys_transport x y log(w2n jn)(w2n jn)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)K).
intros i o0 _ _;unfold gas_cell;rewrite Mem;reflexivity.
Qed.
Lemma ext_frame {F}(x y:state 64 F) bs pl rows n bo arr tx log builder msg fence first L:state_frame y=state_frame x ->
inner_extended x bs pl rows n bo arr tx log builder msg fence first L ->inner_extended y bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros E Hx hp old fresh warm Lay.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
pose proof Lay as(H & Al & Lim & _).
assert(Layx:runtime_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame y x bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
ltac:(unfold heap_ptr_at in *;rewrite<-Gl;exact H)Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity)
(eq_sym Dom)(eq_sym Byt)_).
intros a _;rewrite Mem;reflexivity. }
destruct(Hx hp old fresh warm Layx)as(Gx & Ne);split;[|exact Ne].
exact(runtime_group_data_frame x y hp hp _ _ Gx(N.le_refl _)Dom Byt(fun r0 b n0 a _ _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qz166c.

Module Qz166d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Local Opaque guest_table guestAst evaluate.
(* The inner rows of any reached storage directory (32-byte rows, registry equal to prior) extend the runtime group. *)
Definition dir_ext {F}(w:state 64 F) bs pl rows n bo arr tx log builder msg fence first kbuf address prior:=
forall hp outer rws,heap_ptr_at w hp ->table_address outer=address ->
(forall ptr,registered_storage_table rws ptr <->registered_storage_table prior ptr) ->
transaction_storage_directory w tx hp log kbuf outer rws ->
inner_extended w bs pl rows n bo arr tx log builder msg fence first(List.filter(fun r=>bool_decide(table_bytes r=32))rws).
Lemma dir_ext_frame {F}(x y:state 64 F) bs pl rows n bo arr tx log builder msg fence first kbuf address prior:
w2n tx+72<=w2n address ->state_frame y=state_frame x ->
dir_ext x bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->dir_ext y bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros Ord E Dx hp outer rws H Id Reg Dir.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
pose proof Dir as(_ & _ & _ & Al & _ & Lim & _ & _ & (Ro & _) & _).
pose proof(row_segments_below _ hp outer _ _ Ro(or_introl(conj eq_refl eq_refl)))as Header.
assert(Hx:heap_ptr_at x hp)by(unfold heap_ptr_at in *;rewrite<-Gl;exact H).
apply(ext_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ E).
apply(Dx hp outer rws Hx Id Reg).
refine(transaction_storage_directory_frame y x tx hp hp log kbuf outer rws Dir ltac:(rewrite<-Id in Ord;lia)Hx Al(conj(N.le_refl _)Lim)_
(eq_sym Dom)(eq_sym Byt)_).
- intros k _;rewrite Gl;reflexivity.
- intros b n0 a _ _;rewrite Mem;reflexivity.
Qed.
Definition roll_inv {F}(w:state 64 F) bs pl rows n bo arr tx log builder msg fence first kbuf address prior:=
runtime_message_tables w bs pl rows n bo arr tx log builder msg fence first /\owner_hist w tx log /\
dir_ext w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
(* One rollback call keeps roll_inv: the slot-0 target is an owner slot, the outer table or a registered inner row
   (known_journal_table at the reached head), with the directory and inner-key history of that head. *)


(* The rollback caller obligation from the state_restore entry, with roll_inv carried over the whole loop. *)
End Qz166d.

Module Qz166e.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d Qz1542 Qzf0d.

Import Qz1556 Qz8c5 Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz1564 Qz1565 Qz155e.
Theorem rollback_record_updates_inner_registry {F}(s t:state 64 F)tx hp log buf outer prior src i count key rv:
transaction_storage_directory s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->88<=w2n log ->
mapped s ->w2n i<count ->count<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
(forall r,List.In r prior ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys s log count hp r) ->
gas_cell s(journal_slot log i)0=Word(table_address src) ->gas_cell s(journal_slot log i)8=Word key ->
has_word s(strlit "t")(table_address src) ->has_word s(strlit "key")key ->
((exists v,has_word s(strlit "value")v /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top rows,w2n hp<=w2n top /\inner_registry_layout hp prior top rows /\(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) /\transaction_storage_directory t tx top log buf outer rows /\
preserves_rollback_records s t tx log /\(forall r,List.In r rows ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys t log(w2n i)top r).
Proof.
intros Dir Member Tx Low M Lt Cap Fit Hist Tab K0 T K Op.
destruct(Hist src Member)as(Order & Keys);destruct(Keys i Lt Tab)as(actual & Read & Reg);rewrite K0 in Read;injection Read as <-.
assert(Act:(exists addr v,has_word s(strlit "key")addr /\has_word s(strlit "value")v /\journal_key_region hp src addr /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t)).
{ destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]. }
destruct(inner_rollback_table_update s t tx hp log buf outer prior src rv Dir Member Tx Order Low M T Act)as(top & row & Grow & Form & New & After & Frame).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Ready & _) & _).
destruct(Ready src Member)as(R & (Width & _) & _).
pose proof(row_segments_below s hp src _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Run:table_restore_run s t rv)by(destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]).
assert(Keep:preserves_rollback_records s t tx log).
{ intros x [Cell|Cell];[|exact(Frame x Cell)];refine(rollback_frames_transaction s t tx hp log buf outer prior rv Dir Tx ltac:(lia) M _ Run x Cell).
right;exists src;auto. }
assert(Ids:table_address row=table_address src /\table_bytes row=32)by(destruct Form as[->|(ns & ord & ->)];exact(conj eq_refl Width)).
exists top,(row::keep_other_storage_rows row prior);refine(conj Grow(conj(updated_inner_registry_layout t hp prior src top row Member Grow Form New)(conj(updated_inner_registry prior src row Member(proj1 Ids)(proj2 Ids)Width)(conj After(conj Keep _))))).
exact(updated_rollback_key_history s t tx log (w2n i)count hp top prior src row ltac:(lia) Cap Fit Keep Member Grow Form New Hist).
Qed.
End Qz166e.

Module Qz166f.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d Qz1560 Qz155e.
Import Qz1562 Qz166e Qz1566 Qz1565.
Lemma nonouter_key_update {F}(en fin:state 64 F)tx hp log buf outer rows count i tab key rv:
transaction_storage_directory en tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->
w2n log+journal_bytes<=w2n hp ->mapped en ->w2n i<count ->count<=journal_capacity ->inner_key_history en tx log count hp rows ->
gas_cell en(journal_slot log i)0=Word tab ->gas_cell en(journal_slot log i)8=Word key ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(external_rollback_target en tx hp log outer rows \/exists src,List.In src rows /\table_address src=tab) ->
((exists v,has_word en(strlit "value")v /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) ->
exists top rs,w2n hp<=w2n top /\(forall ptr,registered_storage_table rs ptr <->registered_storage_table rows ptr) /\
transaction_storage_directory fin tx top log buf outer rs /\preserves_rollback_records en fin tx log /\inner_key_history fin tx log(w2n i)top rs.
Proof.
intros Dir Tx Ord Low Bound M Lt Cap Hist Target Copy T K Kind Op;destruct Kind as[Ext|(src & I & <-)].
- assert(Act:table_restore_run en fin rv)by(destruct Op as[(v & V & E)|E];[left;exists key,v;auto|right;exact E]).
destruct(external_rollback_table en fin tx hp log buf outer rows rv Dir Tx Ord Low Bound M Ext Act)as(top & Grow & After & Save).
assert(Keep:preserves_rollback_records en fin tx log)by(intros x[Cell|Cell];[exact(rollback_frames_transaction en fin tx hp log buf outer rows rv Dir Tx Ord M(or_introl Ext)Act x Cell)|exact(Save x Cell)]).
exists top,rows;refine(conj Grow(conj(fun ptr=>iff_refl _)(conj After(conj Keep _)))).
exact(surviving_inner_key_history en fin tx log (w2n i) count hp top rows rows ltac:(lia) Cap ltac:(pose proof(w2n_lt hp);lia)Keep Hist(inner_registry_unchanged hp rows top Grow)).
- destruct(rollback_record_updates_inner_registry en fin tx hp log buf outer rows src i count key rv Dir I Tx Low M Lt Cap ltac:(pose proof(w2n_lt hp);lia) Hist Target Copy T K Op)
as(top & rs & Grow & Move & Registry & After & Saved & Post).
exists top,rs;auto 8.
Qed.
End Qz166f.

Module Qz1670.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d Qz1560 Qz155e.
Import Qz166f Qz1566.



Import FunctionalExtensionality PropExtensionality.
Definition f32(rws:list table_instance):=List.filter(fun r=>bool_decide(table_bytes r=32))rws.
Lemma in_f32 q rws:List.In q(f32 rws) <->List.In q rws /\table_bytes q=32.
Proof. unfold f32;rewrite filter_In;split;intros(I & B);split;[exact I|apply bool_decide_spec in B;exact B|exact I|apply bool_decide_spec;exact B]. Qed.
Lemma reg_f32 rws:registered_storage_table(f32 rws)=registered_storage_table rws.
Proof.
apply functional_extensionality;intros p;apply propositional_extensionality;split.
- intros(src & I & A & B);exists src;exact(conj(proj1(proj1(in_f32 src rws)I))(conj A B)).
- intros(src & I & A & B);exists src;exact(conj(proj2(in_f32 src rws)(conj I B))(conj A B)).
Qed.
(* Normalize the directory witness to its 32-byte rows. *)
Lemma dir_normalize {F}(u:state 64 F) tx floor log buf address prior c:
full_journal_directory u tx floor log buf address prior c ->
exists hp outer rows,(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) /\
w2n floor<=w2n hp /\table_address outer=address /\transaction_storage_directory u tx hp log buf outer rows /\
retained_journal_pointers u log c outer rows /\retained_journal_keys u log c hp outer /\inner_key_history u tx log c hp rows /\
forall r,List.In r rows ->table_bytes r=32.
Proof.
intros(hp & outer & rows & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
exists hp,outer,(f32 rows);rewrite reg_f32.
split;[exact Reg|split;[exact Grow|split;[exact Id|]]].
split.
- destruct Dir as(Ts & Os & Bs & Al & H & Lim & J & C & (Ro & OL & Rows & Ap) & Own).
refine(conj Ts(conj Os(conj Bs(conj Al(conj H(conj Lim(conj J(conj C(conj(conj Ro(conj OL(conj _ _)))_))))))))).
+ intros r I;exact(Rows r(proj1(proj1(in_f32 r rows)I))).
+ intros r q Ir Iq;exact(Ap r q(proj1(proj1(in_f32 r rows)Ir))(proj1(proj1(in_f32 q rows)Iq))).
+ rewrite reg_f32;exact Own.
- split;[unfold retained_journal_pointers in *;rewrite reg_f32;exact Ptr|split;[exact Keys|split]].
+ intros r I;exact(Inner r(proj1(proj1(in_f32 r rows)I))).
+ intros r I;exact(proj2(proj1(in_f32 r rows)I)).
Qed.
Theorem full_catalog_iteration_local32 {F}(s u v:state 64 F)tx floor log buf address prior (n:word 64) cnt (A:word 64 -> word 64 -> Prop):
mapped s ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n n<=journal_capacity ->
journal_targets s log(w2n n) A ->
(forall (deleting:bool) en hp outer rows tab key,reached journal_body u(function_body(if deleting then guestFn_htab_del else guestFn_htab_set))en ->
state_frame en=state_frame(set_global journal_key(ValWord(cnt-n2w 1)%w)u) ->(forall r,List.In r rows ->table_bytes r=32) ->
transaction_storage_directory en tx hp log buf outer rows ->table_address outer=address ->
(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) ->preserves_rollback_records s en tx log ->tab<>address ->A tab key ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(external_rollback_target en tx hp log outer rows \/exists src,List.In src rows /\tab=table_address src)) ->
reached(function_body guestFn_state_restore)s journal_body u ->
FLOOKUP(globals u)journal_key=Some(ValWord cnt) ->0<w2n cnt<=w2n n ->
full_journal_directory u tx floor log buf address prior(w2n cnt) ->preserves_rollback_records s u tx log ->
evaluate(journal_body,u)=(None,v) ->
preserves_rollback_records u v tx log /\full_journal_directory v tx floor log buf address prior(w2n(cnt-n2w 1)%w).
Proof.
intros M Tx Ord Low Cap Hist Targets Visit Cnt Range Seed Keep Body.
destruct(classic(gas_cell u(journal_slot log(cnt-n2w 1)%w)0=Word address))as[Target|Other].
{ exact(rollback_outer_key_directory u v tx floor log buf address prior cnt (path_mapped _ _ _ _ M Visit) Tx Ord Low ltac:(lia) Cnt Seed Target Body). }
destruct(dir_normalize u tx floor log buf address prior _ Seed)as(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner & W32).
pose proof(path_mapped _ _ _ _ M Visit)as Mu;pose proof Dir as(_ & _ & _ & _ & _ & _ & J & _ & (R & L & _) & _).
pose proof(row_segments_below u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite <-Id in Ord;lia).
destruct(restore_physical_table_update u v log cnt(proj1 Mu)J Cnt(proj1 Range)Body)as(en & fin & out & T & K & Before & After & Branch).
pose proof(journal_targets_prefix s u log (w2n cnt)(w2n n) A Hist ltac:(lia) Cap ltac:(pose proof(w2n_lt hp);lia) (fun x Cell=>Keep x(or_intror Cell)))as Current.
assert(Lt:w2n(cnt-n2w 1)%w<w2n cnt)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cnt);lia);change(w2n cnt-1<w2n cnt);lia).
destruct(Current _ Lt)as(tab & key & val & Tab0 & Key0 & Val0 & Allowed).
rewrite Tab0 in T;rewrite Key0 in K;assert(Distinct:tab<>address)by(congruence).
assert(Off:~has_word en(strlit "t")address).
{ unfold has_word;rewrite T;intro E;injection E as E;congruence. }
pose proof(decrement_keeps_directory u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:preserves_rollback_records s en tx log).
{ intros x Cell;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)Before)(Keep x Cell)). }
assert(Mem:memory en=memory u)by(exact(f_equal (@memory 64 F)Before)).
assert(HistEn:inner_key_history en tx log(w2n cnt)hp rows)by(unfold inner_key_history,retained_journal_keys,gas_cell;rewrite Mem;exact Inner).
assert(RecT:gas_cell en(journal_slot log(cnt-n2w 1)%w)0=Word tab)by(unfold gas_cell;rewrite Mem;exact Tab0).
assert(RecK:gas_cell en(journal_slot log(cnt-n2w 1)%w)8=Word key)by(unfold gas_cell;rewrite Mem;exact Key0).
assert(Result:exists top rs,w2n hp<=w2n top /\(forall ptr,registered_storage_table rs ptr <->registered_storage_table rows ptr) /\
transaction_storage_directory fin tx top log buf outer rs /\preserves_rollback_records en fin tx log /\inner_key_history fin tx log(w2n(cnt-n2w 1)%w)top rs).
{ destruct Branch as[(At & Del)|(At & SetRun & V)].
all:pose proof(path_mapped _ _ _ _ Mu At)as Me.
- pose proof(Targets true en hp outer rows tab key At Before W32 Den Id Registry Entry Distinct Allowed T K)as Kind.
apply(nonouter_key_update en fin tx hp log buf outer rows(w2n cnt)(cnt-n2w 1)%w tab key out Den Tx TxEnd Low ltac:(lia) Me Lt ltac:(lia) HistEn RecT RecK T K).
+ destruct Kind as[E|(src & I & EQ)];[left;exact E|right;exists src;auto].
+ right;exact Del.
- rewrite Val0 in V;pose proof(Targets false en hp outer rows tab key At Before W32 Den Id Registry Entry Distinct Allowed T K)as Kind.
apply(nonouter_key_update en fin tx hp log buf outer rows(w2n cnt)(cnt-n2w 1)%w tab key out Den Tx TxEnd Low ltac:(lia) Me Lt ltac:(lia) HistEn RecT RecK T K).
+ destruct Kind as[E|(src & I & EQ)];[left;exact E|right;exists src;auto].
+ left;exists val;auto. }
destruct Result as(top & rs & More & Reg & Done & Saved & FinalKeys).
assert(Word:preserves_rollback_records u v tx log).
{ intros x Cell;change(memory(state_frame v)x=memory u x);rewrite After;change(memory fin x=memory u x);rewrite(Saved x Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(Below:w2n(cnt-n2w 1)%w<w2n cnt)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cnt);lia);change(w2n cnt-1<w2n cnt);lia).
split;[exact Word|];exists top,outer,rs;refine(conj _ (conj(N.le_trans _ _ _ Grow More)(conj Id(conj(transaction_directory_same_frame fin v _ _ _ _ _ _ After Done)(conj _ (conj _ _)))))).
- intro p;rewrite Reg;apply Registry.
- pose proof(retained_journal_frame u v log(w2n cnt)outer rows ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) (fun x Cell=>Word x(or_intror Cell)) Ptr)as Pres.
intros i I Target Flag;destruct(Pres i ltac:(lia)Target Flag)as(p & E & O);exists p;split;[exact E|apply(proj2(Reg p));exact O].
- refine(retained_keys_transport u v log (w2n(cnt-n2w 1)%w) (w2n cnt) hp top outer outer ltac:(lia)eq_refl _ _ Keys).
+ intros i off I Offs;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Pos & End).
unfold gas_cell;apply Word;right;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct Offs;lia.
+ intros k0 Region;exact(journal_key_region_grow hp outer k0 top Region More).
- unfold inner_key_history,retained_journal_keys,gas_cell in FinalKeys|-*;rewrite(f_equal (@memory 64 F)After:memory v=memory fin);exact FinalKeys.
Qed.


(* The original theorem as a corollary: a target proof for every reached call gives one for the iteration's call. *)
End Qz1670.

Module Qz1671.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1670.
Local Opaque guest_table guestAst evaluate.
Definition head_facts {F}(e w:state 64 F) tx floor log buf address prior(rn:word 64):=
reached(function_body guestFn_state_restore)e restore_loop w /\memaddrs w=memaddrs e /\
exists count,w2n count<=w2n rn /\FLOOKUP(globals w)journal_key=Some(ValWord count) /\preserves_rollback_records e w tx log /\
full_journal_directory w tx floor log buf address prior(w2n count).
(* Simultaneous induction over the rollback loop: the directory facts and an invariant Q, where each iteration's target
   premise is derived from Q at its head (no premise about future calls). *)
Theorem restore_heads_inv {F}(e:state 64 F)(Q:state 64 F->Prop) tx floor log buf address prior rn(A:word 64->word 64->Prop):
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log buf address prior(w2n rn) ->
journal_targets e log(w2n rn)A ->
(forall x y,state_frame y=state_frame x ->Q x ->Q y) ->Q e ->
(forall w count,witer Qz1ba.journal_guard journal_body e w ->head_facts e w tx floor log buf address prior rn ->Q w ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
forall (deleting:bool) en hp outer rows tab key,reached journal_body(dec_clock w)(function_body(if deleting then guestFn_htab_del else guestFn_htab_set))en ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->(forall r,List.In r rows ->table_bytes r=32) ->
transaction_storage_directory en tx hp log buf outer rows ->table_address outer=address ->
(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) ->preserves_rollback_records e en tx log ->tab<>address ->A tab key ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(external_rollback_target en tx hp log outer rows \/exists src,List.In src rows /\tab=table_address src)) ->
(forall w count en fin rv(deleting:bool),witer Qz1ba.journal_guard journal_body e w ->head_facts e w tx floor log buf address prior rn ->Q w ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)) ->
FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)) ->
(deleting=false ->exists value,has_word en(strlit "value")value) ->
reached journal_body(dec_clock w)(function_body(if deleting then guestFn_htab_del else guestFn_htab_set))en ->
evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->Q fin) ->
forall w,witer Qz1ba.journal_guard journal_body e w ->head_facts e w tx floor log buf address prior rn /\Q w.
Proof.
intros M Tx Ord Low Cap N Seed Hist QF Qe TQ Step w Wi.
induction Wi as[|w wv r u Wi IH G Nz Tick B Rr].
- split;[|exact Qe].
split;[change(reached(Seq restore_loop(panLang.Return(Const(n2w 0))))e restore_loop e);eapply reached_child;[apply reached_root|apply seq_left_run]|].
split;[reflexivity|exists rn;split;[lia|split;[exact N|split;[intros x _;reflexivity|exact Seed]]]].
- destruct IH as(Hw & Qw);pose proof Hw as(At & Dw & count & Le & Count & Keep & Dir).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
assert(Visit:reached(function_body guestFn_state_restore)e journal_body(dec_clock w))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ _ G Nz Tick)]).
destruct(journal_guard_live w wv G Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as Em;subst m.
pose proof(path_mapped _ _ _ _ M Visit)as Mv.
destruct(full_catalog_iteration_local32 e(dec_clock w)u tx floor log buf address prior rn count A M Tx Ord Low Cap Hist
ltac:(intros d en hp outer rows tab key At2 Fr2 W2;exact(TQ w count Wi Hw Qw Count ltac:(lia)d en hp outer rows tab key At2 Fr2 W2))
Visit Count ltac:(lia)(full_directory_frame w(dec_clock w)_ _ _ _ _ _ _ eq_refl Dir)Keep B)as(Delta & After).
assert(Hu:head_facts e u tx floor log buf address prior rn).
{ split;[exact(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))|].
split;[destruct(evaluate_invariants _ _ _ _ B)as(Du & _);rewrite Du;exact Dw|].
exists(count-n2w 1)%w.
split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<=w2n rn);lia|].
split;[exact(restore_iteration_count _ _ count Mv Count B)|split;[intros x Cell;exact(eq_trans(Delta x Cell)(Keep x Cell))|exact After]]. }
split;[exact Hu|].
pose proof Dir as(hp & outer & rws & _ & _ & _ & Dr & _).
pose proof Dr as(_ & _ & _ & _ & _ & _ & Jl & _).
pose proof(path_mapped _ _ _ _ M At)as Mw.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
pose proof(restore_iteration_count _ _ count Mv Count B)as Cu.
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w))by(rewrite<-(f_equal(@globals 64 F)FrU:globals u=globals fin);exact Cu).
apply(QF fin u FrU).
destruct Branch as[(Reach & Run)|(Reach & Run & Vl)].
+ exact(Step w count en fin rv true Wi Hw Qw Count ltac:(lia)FrEn T K ltac:(discriminate)Reach Run Cf).
+ refine(Step w count en fin rv false Wi Hw Qw Count ltac:(lia)FrEn T K _ Reach Run Cf).
intros _;lazymatch type of Vl with FLOOKUP _ _=Some(Val ?g)=>exists(theWord g);unfold has_word;rewrite Vl;destruct g;reflexivity end.
Qed.
End Qz1671.

Module Qz1672.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1670.
Import Qz1671 Qz1540 Qz1532.
Local Opaque guest_table guestAst evaluate.
(* Premise 4 from roll_inv at the head: the iteration's call target is an external rollback target (owner slot) or a directory
   row (registered). *)
Theorem targets_from_inv {F}(e w en:state 64 F) tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first
hp outer rws tab key:
w2n tx+72<=w2n address ->head_facts e w tx floor log kbuf address prior rn ->
roll_inv w bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->(forall r,List.In r rws ->table_bytes r=32) ->
transaction_storage_directory en tx hp log kbuf outer rws ->table_address outer=address ->
(forall ptr,registered_storage_table rws ptr <->registered_storage_table prior ptr) ->preserves_rollback_records e en tx log ->tab<>address ->
known_journal_table e tx address prior tab key ->has_word en(strlit "t")tab ->
external_rollback_target en tx hp log outer rws \/exists src,List.In src rws /\tab=table_address src.
Proof.
intros Ord Hf(Rw & OH & DE) Count FrEn W32 Dir Id Reg Pres Ne Known T.
destruct Known as[(off & Ioff & _ & Sl)|[Eo|Rg]];[|contradiction|].
2:{ right;destruct(proj2(Reg tab)Rg)as(src & I & A & _);exists src;exact(conj I(eq_sym A)). }
left.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
pose proof Dir as(_ & Os & _ & Al & He & Lim & _ & _ & (Ro & OL & Rows & ApR) & _).
assert(Hw:heap_ptr_at w hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE in He;exact He).
pose proof Rw as(hq & old & fresh & warm & Lay).
pose proof Lay as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _ & Bnd).
pose proof(heap_fold w hp hq Hw Hq)as E;subst hq.
destruct(OH hp count Hw Count off Ioff)as(r & Sr & Tr & Ap & _).
assert(Txw:forall o0,o0+8<=72 ->gas_cell en tx o0=gas_cell e tx o0).
{ intros o0 O;unfold gas_cell;apply Pres;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt address);lia);lia. }
assert(O8:off+8<=72)by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia).
assert(Er:tab=table_address r).
{ pose proof(Txw off O8)as X;rewrite Sl in X;unfold gas_cell in X,Sr;rewrite Mem,Sr in X;injection X as X;exact(eq_sym X). }
subst tab.
exists r;split;[exact T|split;[exact(proj1(truncate_row_data w en hp r Mem Dom Byt Tr))|]].
pose proof(owner_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
assert(Trout:truncate_row w hp outer)by exact(truncate_row_data en w hp outer(eq_sym Mem)(eq_sym Dom)(eq_sym Byt)Ro).
assert(Osw:gas_cell w tx 32=Word(table_address outer))by(unfold gas_cell in *;rewrite<-Mem;exact(proj2 Os)).
destruct(outer_in_items w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay Osw Trout)as(Io & Dout).
assert(Dirw:transaction_storage_directory w tx hp log kbuf outer rws).
{ pose proof(row_segments_below _ hp outer _ _ Ro(or_introl(conj eq_refl eq_refl)))as Header.
refine(transaction_storage_directory_frame en w tx hp hp log kbuf outer rws Dir ltac:(rewrite<-Id in Ord;lia)Hw Al(conj(N.le_refl _)Lim)_
(eq_sym Dom)(eq_sym Byt)_).
- intros k Ik;rewrite Gl,FLOOKUP_UPDATE;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]];reflexivity.
- intros b0 n0 a _ _;rewrite Mem;reflexivity. }
destruct(DE hp outer rws Hw Id Reg Dirw hp old fresh warm Lay)as(Gx & Nx).
intros b len c k Rg0 Seg.
destruct Rg0 as[[(-> & ->)|[So|(r0 & I0 & S0)]]|(-> & ->)].
- assert(Otx:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
exact(proj2(proj1 Gr r Ir)tx 72 c k Otx Seg).
- exact(proj2 Gr r outer Ir Io(Dout off r Ioff Sr)b len c k So Seg).
- assert(If0:List.In r0(List.filter(fun q=>bool_decide(table_bytes q=32))rws))by(apply filter_In;split;[exact I0|apply bool_decide_spec;exact(W32 r0 I0)]).
assert(Ir':List.In r(List.filter(fun q=>bool_decide(table_bytes q=32))rws++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
assert(I0':List.In r0(List.filter(fun q=>bool_decide(table_bytes q=32))rws++(old++fresh)++warm))by(apply in_or_app;left;exact If0).
exact(proj2 Gx r r0 Ir' I0'(fun E0=>Nx r0 r If0 Ir(eq_sym E0))b len c k S0 Seg).
- exact(Ap log journal_bytes c k(conj eq_refl eq_refl)Seg).
Qed.
End Qz1672.

Module Qz1673.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz66e Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz1570 Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz1666 Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1671 Qz1672.
Local Opaque guest_table guestAst evaluate.
Theorem rollback_step_core {F}(e w en fin:state 64 F) tx floor log kbuf address prior rn count rv(deleting:bool) bs pl rows n bo arr builder msg fence first:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witer Qz1ba.journal_guard journal_body e w ->head_facts e w tx floor log kbuf address prior rn ->roll_inv w bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)) ->
FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)) ->
(deleting=false ->exists value,has_word en(strlit "value")value) ->
evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
roll_inv fin bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf(Rw & OH & DE) Count Pos FrEn T K V Run Cf.
destruct Hf as(At & Dw & cnt & Le & Cnt & Keep & Dfull).
rewrite Count in Cnt;injection Cnt as Ec;subst cnt.
destruct Dfull as(hp & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & OutSlot & Base & Al & H & Lim & Jl & JC & SD & Owned).
pose proof SD as(Ro & OuterLog & RowsF & ApartR).
set(f32:=List.filter(fun r=>bool_decide(table_bytes r=32))).
pose proof(DE hp outer rws H Id Reg Dir)as Ext.
assert(InF:forall q,List.In q(f32 rws) <->List.In q rws /\table_bytes q=32)
by(intros q;unfold f32;rewrite filter_In;split;intros(I & B);split;[exact I|apply bool_decide_spec in B;exact B|exact I|apply bool_decide_spec;exact B]).
pose proof(path_mapped _ _ _ _ M At)as Mw.
assert(Me:mapped en)by(split;[exact(eq_trans(f_equal(@code 64 F)FrEn:code en=code w)(proj1 Mw))|exact(eq_trans(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs w)(proj2 Mw))]).
assert(CapC:w2n count<=journal_capacity)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt(table_address outer));lia).
pose proof(journal_targets_prefix e(dec_clock w)log(w2n count)(w2n rn)_ Hist Le Cap Fit(fun x Cx=>Keep x(or_intror Cx)))as Hd.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Hd _ Lt)as(tab & key & old & Tab & Key & _ & Known).
assert(Tab':gas_cell w(journal_slot log(count-n2w 1)%w)0=Word tab)by exact Tab.
assert(Key':gas_cell w(journal_slot log(count-n2w 1)%w)8=Word key)by exact Key.
assert(Tt:has_word en(strlit "t")tab)by(unfold has_word;rewrite T,Tab';reflexivity).
assert(Ken:has_word en(strlit "key")key)by(unfold has_word;rewrite K,Key';reflexivity).
assert(Region:forall r0 hp0,retained_journal_keys w log(w2n count)hp0 r0 ->table_address r0=tab ->journal_key_region hp0 r0 key).
{ intros r0 hp0 Rk Ea;destruct(Rk _ Lt ltac:(rewrite Tab',Ea;reflexivity))as(k0 & K0 & G0);rewrite Key' in K0;injection K0 as Ek;subst k0;exact G0. }
assert(DirFin:forall L,inner_extended fin bs pl rows n bo arr tx log builder msg fence first L ->
(forall q,List.In q(f32 rws) ->exists q',List.In q' L /\table_address q'=table_address q) ->
dir_ext fin bs pl rows n bo arr tx log builder msg fence first kbuf address prior).
{ intros L ExtL Cover hpf outerf rwsf Hf Idf Regf Dirf.
apply(ext_sub_addr fin _ _ _ _ _ _ _ _ _ _ _ _ L _ ExtL).
- intros q Iq;apply filter_In in Iq as(Iq & Bq);apply bool_decide_spec in Bq.
assert(Rq:registered_storage_table rwsf(table_address q))by(exists q;exact(conj Iq(conj eq_refl Bq))).
destruct(proj2(Reg _)(proj1(Regf _)Rq))as(q0 & I0 & A0 & B0).
destruct(Cover q0(proj2(InF q0)(conj I0 B0)))as(q' & I' & A');exists q';split;[exact I'|rewrite A',A0;reflexivity].
- intros q hq Iq Hq;apply filter_In in Iq as(Iq & _);pose proof Dirf as(_ & _ & _ & _ & Hf' & _ & _ & _ & (_ & _ & RowsFf & _) & _).
pose proof(heap_fold fin hpf hq Hf' Hq)as E;subst hq;exact(proj1(proj1(RowsFf q Iq))). }
assert(SameCover:forall q,List.In q(f32 rws) ->exists q',List.In q' (f32 rws) /\table_address q'=table_address q)by(intros q I;exists q;auto).
destruct Known as[(off & Ioff & _ & Sl)|[Eo|Rg]].
- (* owner slot *)
assert(Txe:gas_cell w tx off=Word tab).
{ unfold gas_cell;rewrite Keep;[exact Sl|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt address);cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);
cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
assert(Target:gas_cell w(journal_slot log(count-n2w 1)%w)0=gas_cell w tx off)by(rewrite Tab',Txe;reflexivity).
destruct(OH hp count H Count off Ioff)as(r & Sr & Tr & Ap & HistR).
assert(Er:table_address r=tab)by(rewrite Txe in Sr;injection Sr as E;exact(eq_sym E)).
assert(RfO:runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log).
{ destruct deleting;[exact(owner_del_full w en fin bs pl rows n bo arr tx log builder msg fence first count rv off Rw OH Before After Low CapC Count Pos FrEn T Me Ioff Target Run Cf)|].
exact(owner_set_full w en fin bs pl rows n bo arr tx log builder msg fence first count rv off Rw OH Before After Low CapC Count Pos FrEn T K(V eq_refl)Me Ioff Target Run Cf). }
destruct RfO as(Rf & OHf);split;[exact Rf|split;[exact OHf|]].
apply(DirFin(f32 rws));[|exact SameCover].
refine(member_step_ext w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)r key deleting Rw Ext _ _ _ Before After FrEn
ltac:(rewrite Er;exact Tt)Ken V Me Run).
+ intros hq o f wa Lay;pose proof Lay as(Hq & _);pose proof(heap_fold w hp hq H Hq)as E;subst hq.
exact(owner_in_items w bs pl rows n bo arr tx log builder msg fence first hp o f wa off r Lay Ioff Sr Tr).
+ intros hq Hq;pose proof(heap_fold w hp hq H Hq)as E;subst hq;exact Tr.
+ intros _ hq Hq;pose proof(heap_fold w hp hq H Hq)as E;subst hq;exact(Region r hp HistR Er).
- (* outer table *)
assert(Er:table_address outer=tab)by(rewrite Id;exact(eq_sym Eo)).
assert(Os:gas_cell w tx 32=Word(table_address outer))by exact(proj2 OutSlot).
assert(Target:gas_cell w(journal_slot log(count-n2w 1)%w)0=gas_cell w tx 32)by(rewrite Tab',Os,Er;reflexivity).
assert(TrW:forall hq,heap_ptr_at w hq ->truncate_row w hq outer)by(intros hq Hq;pose proof(heap_fold w hp hq H Hq)as E;subst hq;exact Ro).
assert(Ap:apart_from(fun b n0=>b=log /\n0=journal_bytes)outer)by exact(journal_before_linked_row w hp log outer Ro OuterLog).
assert(HW:forall hq,heap_ptr_at w hq ->retained_journal_keys w log(w2n count)hq outer)by(intros hq Hq;pose proof(heap_fold w hp hq H Hq)as E;subst hq;exact Keys).
destruct(outer_step_full w en fin bs pl rows n bo arr tx log builder msg fence first count rv outer deleting Rw OH Before After Low CapC Count Pos
Os TrW Ap HW FrEn T K V Me Target Run Cf)as(Rf & OHf).
split;[exact Rf|split;[exact OHf|]].
apply(DirFin(f32 rws));[|exact SameCover].
refine(member_step_ext w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)outer key deleting Rw Ext _ TrW _ Before After FrEn
ltac:(rewrite Er;exact Tt)Ken V Me Run).
+ intros hq o f wa Lay;pose proof Lay as(Hq & _);pose proof(heap_fold w hp hq H Hq)as E;subst hq.
exact(proj1(outer_in_items w bs pl rows n bo arr tx log builder msg fence first hp o f wa outer Lay Os Ro)).
+ intros _ hq Hq;pose proof(heap_fold w hp hq H Hq)as E;subst hq;exact(Region outer hp Keys Er).
- (* registered inner row *)
destruct(proj2(Reg tab)Rg)as(src & Isrc0 & Asrc & Bsrc).
assert(Isrc:List.In src(f32 rws))by exact(proj2(InF src)(conj Isrc0 Bsrc)).
assert(Ts':has_word en(strlit "t")(table_address src))by(rewrite Asrc;exact Tt).
destruct(inner_step_hist w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)src key deleting Rw OH Ext Isrc LogOwn Before After Low CapC
Count Pos FrEn Ts' Ken V Me Run Cf)as(Rf & OHf).
split;[exact Rf|split;[exact OHf|]].
destruct(inner_step_ext w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)src key deleting Rw Ext Isrc
ltac:(intros hq Hq;pose proof(heap_fold w hp hq H Hq)as E;subst hq;exact(proj1(RowsF src Isrc0)))
ltac:(intros _ hq Hq;pose proof(heap_fold w hp hq H Hq)as E;subst hq;exact(Region src hp(proj2(Inner src Isrc0))Asrc))
Before After FrEn Ts' Ken V Me Run)as(r' & Ida & ExtF).
apply(DirFin _ ExtF).
intros q Iq;destruct(bool_decide(table_address q=table_address src))eqn:B.
+ apply bool_decide_spec in B;exists r';split;[left;reflexivity|rewrite Ida,B;reflexivity].
+ exists q;split;[right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]|reflexivity].
Qed.
(* The rollback caller obligation without the future-call target premise: the simultaneous induction carries the directory and
   roll_inv, each iteration's target coming from roll_inv at its head. *)
End Qz1673.

Module Qz1674.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1671 Qz1672.
Import Qz1673 Qz1570 Qz1666 Qz66e.
Local Opaque guest_table guestAst evaluate.
Theorem owner_set_keys {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->
apart_from(fun b n0=>b=log /\n0=journal_bytes)r ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->c<=journal_capacity ->
retained_journal_keys s log c hp r ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
exists stop r',heap_ptr_at t stop /\w2n hp<=w2n stop /\table_address r'=table_address r /\truncate_row t stop r' /\
retained_journal_keys t log c stop r' /\apart_from(fun b n0=>b=log /\n0=journal_bytes)r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split;[exact(runtime_resident_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit JK M T K V Run)|].
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off I Off;unfold gas_cell;apply(separated_row_set_word s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
exists log,journal_bytes;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(apart_as_segments _ r)Away log journal_bytes(conj eq_refl eq_refl)).
- unfold contained_word;rewrite frame_slot_offset by lia;destruct Off as[->| ->];lia. }
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(resident_query_truncate_result s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(widen_truncate_row t hp stop r(proj1 Span)Same)|]]]].
split;[exact(retained_keys_transport s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>journal_key_region_grow hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(retained_keys_transport s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame
(fun k Rg=>journal_key_region_relocate t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(apart_relocated t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(apart_relocated t X r hp stop ns ord AX BX Grown).
Qed.
Lemma owner_hist_keep_c {F}(w fin:state 64 F) tx log hp count stop c:
heap_ptr_at w hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n c<=w2n count ->owner_hist w tx log ->
heap_ptr_at fin stop ->w2n hp<=w2n stop ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->
memaddrs fin=memaddrs w ->be fin=be w ->
(forall off r0,List.In off[16;48;64] ->gas_cell w tx off=Word(table_address r0) ->truncate_row w hp r0 ->
forall b len x,instance_segments r0 b len ->contained_word b len x ->memory fin x=memory w x) ->
(forall o0,o0+8<=72 ->gas_cell fin tx o0=gas_cell w tx o0) ->
(forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->gas_cell fin(journal_slot log i)o0=gas_cell w(journal_slot log i)o0) ->
owner_hist fin tx log.
Proof.
intros H Count Le OH Pst Grow Cf D B SegKeep TxKeep JKeep hp' jn' H' C' off Ioff.
pose proof(heap_fold fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
destruct(OH hp count H Count off Ioff)as(r0 & S0 & T0 & A0 & K0).
exists r0;split;[rewrite TxKeep by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);exact S0|].
split;[exact(widen_truncate_row fin hp stop r0 Grow(truncate_row_segments w fin hp r0 T0 D B(SegKeep off r0 Ioff S0 T0)))|].
split;[exact A0|].
refine(retained_keys_transport w fin log(w2n c)(w2n count)hp stop r0 r0 Le eq_refl _
(fun k Rg=>journal_key_region_grow hp r0 k stop Rg Grow)K0).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
Import Qz1665.
(* A forward owner-table set (the jset's internal htab_set on an owner slot, with the writer's resident key) keeps the runtime
   tables and the owner history at the unchanged count. *)
Theorem owner_set_fwd {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first c rv off key value:
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n c<=journal_capacity ->
FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] ->
(forall hp r,heap_ptr_at en hp ->gas_cell en tx off=Word(table_address r) ->truncate_row en hp r ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r)) ->
has_word en(strlit "t")(theWord(gas_cell en tx off)) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->mapped en ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Ioff RQ T0 K V Me Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp c H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(T:has_word en(strlit "t")(table_address r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+journal_bytes<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(owner_in_items en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->
contained_word base bytes a ->memory fin a=memory en a).
{ intros base bytes a B1 B2 B3 Out Cell;apply(separated_row_set_word en fin hp r key value rv a(proj1 Tr)H Lim Me T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->gas_cell fin tx o0=gas_cell en tx o0).
{ intros o0 O;unfold gas_cell;destruct(Bnd tx 72 Otx)as(L1 & L2 & L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(apart_as_segments _ r)ApO tx 72 Otx)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->gas_cell fin(journal_slot log i)o0=gas_cell en(journal_slot log i)o0).
{ intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(FS log journal_bytes);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(apart_as_segments _ r)Ap log journal_bytes(conj eq_refl eq_refl))|].
unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia. }
destruct(owner_set_keys en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields
(match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end)
r hp key value rv(w2n c)Rw ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)
ltac:(cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)
Tr H Al Lim(RQ hp r H Sr Tr)Ap Low LogHp Cap Hist Me T K V Run)
as(Rf & stop & r' & Pst & Grow & Ida & Tf & Kf & ApJ' & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(heap_fold fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp c H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(owner_in_items en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(tx_owner_rows en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(owner_addr_distinct en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+ apply(widen_truncate_row fin hp stop r2 Grow).
apply(truncate_row_segments en fin hp r2 Tr2 Dfin Bfin).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(FS b len x Lb Ln Eb(proj1(apart_as_segments _ r)A12 b len Seg)Cell).
+ split;[exact Ap2|].
refine(retained_keys_transport en fin log(w2n c)(w2n c)hp stop r2 r2(N.le_refl _)eq_refl _
(fun k Rg=>journal_key_region_grow hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
End Qz1674.

Module Qz1675.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz156e Qz1378 Qz153e Qzed5.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1671 Qz1672.
Import Qz1673 Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Local Opaque guest_table guestAst evaluate.
(* The owner history at the jset's internal set entry, count n+1, from the history before the jset, the prefix frame at the
   publish point z, and the retained-key transfer for every tracked table. *)
Lemma owner_hist_at_entry {F}(s z en:state 64 F) tx log hp top n:
owner_hist s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->heap_ptr_at s hp ->
journal_older_frame s z hp log ->memaddrs z=memaddrs s ->be z=be s ->heap_ptr_at z top ->w2n hp<=w2n top ->
w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n hp ->
(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)top outer) ->
state_frame en=state_frame(set_global journal_key(ValWord(n+n2w 1)%w)z) ->w2n n+1<dimword 64 ->
owner_hist en tx log.
Proof.
intros OH Cs Hs Older Dz Bz Hz Grow LogTx TxHp RetZ FrEn Fit hq jn Hq Cq off Ioff.
assert(Mem:memory en=memory z)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs z)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be z)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals z |+(journal_key,ValWord(n+n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:heap_ptr_at en top)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact Hz).
pose proof(heap_fold en top hq Hen Hq)as E;subst hq.
rewrite Gl,FLOOKUP_UPDATE in Cq;injection Cq as Ej;subst jn.
destruct(OH hp n Hs Cs off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(Keep:forall b len x,(forall c k,instance_segments r c k ->True) ->w2n b+len<=w2n hp ->segment_apart b len log journal_bytes ->
contained_word b len x ->memory en x=memory s x).
{ intros b len x _ Bl Sp Cell;rewrite Mem;apply Older;[unfold contained_word in Cell;lia|intro Q;unfold segment_apart,contained_word in *;lia]. }
assert(O8:off+8<=72)by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia).
exists r;split.
- unfold gas_cell in *;rewrite(Keep tx 72 _(fun _ _ _=>I)TxHp ltac:(unfold segment_apart;lia));[exact Sr|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact Ap|]].
+ apply(widen_truncate_row en hp top r Grow).
apply(truncate_row_segments s en hp r Tr ltac:(rewrite Dom;exact Dz)ltac:(rewrite Byt;exact Bz)).
intros b len x Seg Cell;destruct(proj1 Tr)as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(Keep b len x(fun _ _ _=>I)Eb(apart_flip _ _ _ _(Ap log journal_bytes b len(conj eq_refl eq_refl)Seg))Cell).
+ assert(Wn:w2n(n+n2w 1)%w=w2n n+1)by(rewrite frame_slot_offset by lia;reflexivity).
rewrite Wn;refine(retained_keys_transport z en log(w2n n+1)(w2n n+1)top top r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)(RetZ r Tr Hist)).
intros i o0 _ _;unfold gas_cell;rewrite Mem;reflexivity.
Qed.
Import Qzdcb Qz8f Qz1531 Qz17c Qz6ad Qz1382.
Definition jn_family f:=after_init_name f && negb(existsb(fun m=>bool_decide(f=strlit m))["state_fresh_tx";"jset";"jdel";"state_restore";"process_withdrawals";
"set_account";"set_storage";"destroy_storage";"set_transient_storage";"set_code";"frame_epilogue";"finish_child";"process_message";"process_create_message";
"process_unchecked_system_transaction";"process_checked_system_transaction";"process_transaction";"execute_block";"destroy_account";"modify_state_commit";
"clear_account_preserving_balance";"op_sstore";"op_tstore";"set_delegation";"run_frames";"start_child";"create_finish";"process_message_call";
"process_general_purpose_requests";"move_ether";"create_ether";"set_account_balance";"increment_nonce";"op_dispatch";"depth0_prepare";"generic_create";
"generic_call";"op_selfdestruct";"frame_prologue";"op_create";"op_create2";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"frame_start"]).
Example jn_set_check:forallb(Qz17c.entry_ok journal_key jn_family)(functions guestAst) && keeps_key journal_key jn_family(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma set_keeps_jn {F}(en u:state 64 F) r:code en=guest_table ->evaluate(function_body guestFn_htab_set,en)=(r,u) ->
FLOOKUP(globals u)journal_key=FLOOKUP(globals en)journal_key.
Proof. intros C Run;pose proof jn_set_check as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(run_keeps_key _ _ Closed(_,en)C Checked _ _ Run). Qed.
Lemma hist_eqs {F}(x y:state 64 F) tx log:memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->owner_hist x tx log ->owner_hist y tx log.
Proof.
intros Mem Gl Dom Byt Hx hp jn H C off Io.
destruct(Hx hp jn ltac:(unfold heap_ptr_at in *;rewrite<-Gl;exact H)ltac:(rewrite<-Gl;exact C)off Io)as(r & S & T & A & K).
exists r;split;[unfold gas_cell in *;rewrite Mem;exact S|split;[exact(truncate_row_data x y hp r Mem Dom Byt T)|split;[exact A|]]].
refine(retained_keys_transport x y log(w2n jn)(w2n jn)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)K).
intros i o0 _ _;unfold gas_cell;rewrite Mem;reflexivity.
Qed.
Lemma assign_jn {F}(z z1:state 64 F) nj:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj) ->
evaluate(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]),z)=(None,z1) ->
state_frame z1=state_frame(set_global journal_key(ValWord(nj+n2w 1)%w)z) /\locals z1=locals z /\code z1=code z.
Proof.
intros N E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(Ad:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(nj+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite Ad in E;destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
split;[reflexivity|split;reflexivity].
Qed.
(* The jset owner-history transfer: given the same-witness prefix package at the publish point z, the owner history and the
   runtime tables pass from s to t, with the internal set handled by a callback (owner_set_fwd for owner targets). *)



Import Qz1533.
Lemma hdel_lookup:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Example jn_del_check:forallb(Qz17c.entry_ok journal_key jn_family)(functions guestAst) && keeps_key journal_key jn_family(function_body guestFn_htab_del)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma del_keeps_jn {F}(en u:state 64 F) r:code en=guest_table ->evaluate(function_body guestFn_htab_del,en)=(r,u) ->
FLOOKUP(globals u)journal_key=FLOOKUP(globals en)journal_key.
Proof. intros C Run;pose proof jn_del_check as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(run_keeps_key _ _ Closed(_,en)C Checked _ _ Run). Qed.
End Qz1675.

Module Qz1676.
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
Import Qz8c Qz184 Qz158 Qz680 Qze1 Qz67 Qz55 Qz4f5 Qz82 Qz3 Qz67e Qzd4.
Import Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qz890 Qz173 Qz1c6 Qz3b8.
Import Qz677 Qz378 Qz4a Qz51.
Import Qz1533.
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Import Qz4a.
Import Qz153e Qz5ad Qz189 Qz184 Qz67.
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.

Import Qz154a.
Import Qz1533 Qz1547 Qz1544 Qzdd2 Qz1545 Qz1535 Qzdca Qz55 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz1534 Qz154b Qz154c Qz154d Qzdcd Qzad2 Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem published_journal_payload_frame {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_append_record deleting tail)s ->evaluate(journal_append_record deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
globals z=globals s /\journal_payload z(journal_slot log n)table copy(record_flag deleting flag)old /\
(forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell z(journal_slot log i)off=gas_cell s(journal_slot log i)off) /\writes_within(journal_record_cells(journal_slot log n))(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
unfold journal_append_record in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Sh & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
destruct(journal_append_payload root start en last deleting tail (journal_slot log n)table copy flag old ret ltac:(lia)
ltac:(apply bind_same) ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z & Next & Final & Names & Payload & Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
split;[|exact Away].
intros i off Earlier Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(I & Ei).
unfold gas_cell;apply Away;unfold journal_record_cells;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz1676.

Module Qz1677.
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
Import Qz8c Qz184 Qz158 Qz680 Qze1 Qz67 Qz55 Qz4f5 Qz82 Qz3 Qz67e Qzd4.
Import Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qz890 Qz173 Qz1c6 Qz3b8.
Import Qz677 Qz378 Qz4a Qz51.
Import Qz1533.
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Import Qz4a.
Import Qz153e Qz5ad Qz189 Qz184 Qz67.
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.

Import Qz154a.
Import Qz1533 Qz1547 Qz1544 Qzdd2 Qz1545 Qz1535 Qzdca Qz55 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz1534 Qz154b Qz154c Qz154d Qzdcd Qzad2 Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1676.
Definition publication_arguments {F}(s t:state 64 F):=forall arg,List.In arg [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals t)arg=FLOOKUP(locals s)arg.
Lemma journal_append_payload_locals {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:
w2n slot+32<=dimword 64 ->has_word s(strlit "r")slot ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_store_list (record_fields deleting) tail)s ->evaluate(journal_store_list (record_fields deleting) tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s /\globals z=globals s /\journal_payload z slot table copy (record_flag deleting flag) old /\
writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:record_fields deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(record_flag deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[record_flag eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[journal_store_list fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At =>
let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in
destruct(returning_sequence (Store(journal_address off)exp) _ st t ret eq_refl Run)as(u & Write & Tail);
let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;
let A:=fresh "Address" in assert(A:eval st(journal_address off)=Some(ValWord(slot+n2w off)%w))by
(apply journal_address_eval;unfold has_word in *;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;exact R);
let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;reflexivity]);
let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(stored_scalar _ _ _ _ _ _ A V Write)as(_ & Hit & Miss);
let Global:=fresh "G" in pose proof(proj2(store_keeps_bindings _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(store_keeps_bindings _ _ _ _ Write))as Eq;clear Run At Write A V)
in repeat lazymatch goal with Run:evaluate(Seq(Store(journal_address ?off)?e)?q,?st)=_, At:reached ?root ?start (Seq(Store(journal_address ?off)?e)?q)?st |- _ =>
lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e (record_flag deleting flag) Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z, Ev:evaluate(tail,?z)=_ |- _=>exists z;refine(conj At(conj Ev(conj _ (conj _ (conj _ _)))))end.
all:try solve[congruence].
all:try solve[unfold journal_payload,gas_cell;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia) end]].
all:intros a Outside;unfold journal_record_cells in Outside;
repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intros ->;apply Outside;rewrite frame_slot_offset by lia;lia) end].
Qed.
Theorem published_journal_payload_arguments {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_append_record deleting tail)s ->evaluate(journal_append_record deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
globals z=globals s /\journal_payload z(journal_slot log n)table copy(record_flag deleting flag)old /\
(forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell z(journal_slot log i)off=gas_cell s(journal_slot log i)off) /\writes_within(journal_record_cells(journal_slot log n))(memory s)(memory z) /\publication_arguments s z.
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
unfold journal_append_record in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Sh & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
destruct(journal_append_payload_locals root start en last deleting tail (journal_slot log n)table copy flag old ret ltac:(lia)
ltac:(apply bind_same) ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z & Next & Final & Loc & Names & Payload & Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
split;[|split;[exact Away|]].
2:{ intros arg I;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
intros i off Earlier Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(I & Ei).
unfold gas_cell;apply Away;unfold journal_record_cells;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem guarded_append_key_arguments {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s journal_key_length=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit /\heap_ptr_at z(heap_next hp bytes) /\(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer) /\journal_older_frame s z hp log /\globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes)) /\publication_arguments s z.
Proof.
intros M H Fit LogEnd J N Room T O Align At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }
destruct(published_journal_payload_arguments root start mid done_ deleting tail log n (panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z & fin & Next & Pub & Fz & Names & (Target & Copy & _ ) & Keep & Away & ArgsZ).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold heap_ptr_at;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
split;[|split;[|split;[exact(eq_trans Names G)|]]].
3:{ intros arg I;rewrite(ArgsZ arg I),L;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
2:{ intros a Low Out;rewrite(Away a);[exact(W a(or_introl Low))|].
unfold journal_record_cells;destruct(journal_slot_range log n Room Bound);lia. }
intros outer Row Past i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key & K0 & Reg);exists key;split.
+ rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+ exact(journal_key_region_grow hp outer key(heap_next hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(newly_copied_journal_key s hp outer (heap_next hp bytes) Row Align).
+ unfold heap_next;apply aligned_align.
+ rewrite Id in T;rewrite <-(journal_lookup_key_width s hp outer bytes Row T Read);exact Span.
Qed.
Theorem jset_records_with_arguments {F} root(start s t:state 64 F)hp log n tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
aligned 3 hp ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)top outer) /\journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\publication_arguments s z.
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(guarded_append_key_arguments root start b last false publish_journal hp log n tab (Word x)(Word y)ret Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe & Older & Globals & Params).
assert(Post:(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer) /\journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes)) /\publication_arguments s z).
{ split;[intros r Row Past;apply(Safe r (truncate_row_data s b hp r Mem Dom Byte Row));unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(reached_domain _ _ _ _ Next')(eq_sym(reached_domain _ _ _ _ At)))|split;[exact(eq_trans(Qzad2.reached_byte_order _ _ _ _ Next')(eq_sym(Qzad2.reached_byte_order _ _ _ _ At)))|split;[rewrite Globals,G;reflexivity|intros arg I;rewrite(Params arg I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity]]]. }
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Post))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
Theorem jdel_records_with_arguments {F} root(start s t:state 64 F)hp log n tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
aligned 3 hp ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/exists top z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)top outer) /\journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\publication_arguments s z.
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:state_frame last=state_frame b ->memory_globals t=memory_globals s).
{ intro Fm;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn delete_if_missing)in Body;
cbn[delete_if_missing no_old_leaf evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(early_delete_exit_state root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(guarded_append_key_arguments root start b last true publish_delete hp log n tab (Word x)(Word y)ret Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe & Older & Globals & Params).
assert(Post:(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer) /\journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes)) /\publication_arguments s z).
{ split;[intros r Row Past;apply(Safe r (truncate_row_data s b hp r Mem Dom Byte Row));unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(reached_domain _ _ _ _ Next')(eq_sym(reached_domain _ _ _ _ At)))|split;[exact(eq_trans(Qzad2.reached_byte_order _ _ _ _ Next')(eq_sym(Qzad2.reached_byte_order _ _ _ _ At)))|split;[rewrite Globals,G;reflexivity|intros arg I;rewrite(Params arg I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity]]]. }
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Post))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz1677.

Module Qz1678.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz8c5 Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665 Qz156b Qz1569 Qz156c.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1671 Qz1672.
Import Qz1673 Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Local Opaque guest_table guestAst evaluate.
(* A forward owner-table delete (the jdel's internal htab_del on an owner slot) keeps the runtime tables and the owner history
   at the unchanged count. *)
Theorem owner_del_fwd {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first c rv off:
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
w2n log+journal_bytes<=w2n tx ->w2n c<=journal_capacity ->
FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] ->
has_word en(strlit "t")(theWord(gas_cell en tx off)) ->mapped en ->
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\owner_hist fin tx log.
Proof.
intros Rw OH After Cap Count Ioff T0 Me Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp c H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(Ten:has_word en(strlit "t")(table_address r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+journal_bytes<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(owner_in_items en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
set(row:=match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end).
assert(Irow:List.In row(owner_rows transaction_fields))by(unfold row;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto).
assert(Field:gas_cell en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(table_address r))
by(unfold row;cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr).
destruct(linked_member_delete en fin hp r rv(proj1 Tr)(proj2 Tr)(proj1 Me)Ten Run)as(Cont & Link).
destruct(runtime_message_delete en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row(table_address r)rv Rw Irow Field Me Ten Run)
as(Rf & _ & _).
{ intros _ hq r0 Hq Rep Rd;pose proof(heap_fold en hp hq H Hq)as E;subst hq.
destruct Rep as((_ & S0) & _);rewrite Field in S0;injection S0 as E0.
rewrite(reusable_address_unique en hp hp r0 r Rd(proj1 Tr)(eq_sym E0));exact Cont. }
split;[exact Rf|].
pose proof(runtime_delete_writes en fin r hp rv(proj1 Tr)(proj1 Me)Ten Run)as Writes.
assert(Keep:forall b len x,(forall c0 k,instance_segments r c0 k ->segment_apart b len c0 k) ->contained_word b len x ->memory fin x=memory en x).
{ intros b len x A Cell;apply Writes;intros(c0 & k & Seg & Cin);pose proof(A c0 k Seg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Hfin:heap_ptr_at fin hp).
{ unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact H. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Otx:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->gas_cell fin tx o0=gas_cell en tx o0).
{ intros o0 O;unfold gas_cell;apply(Keep tx 72);[intros c0 k Seg;exact(ApO tx 72 c0 k Otx Seg)|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(Bnd tx 72 Otx);lia. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->gas_cell fin(journal_slot log i)o0=gas_cell en(journal_slot log i)o0).
{ intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(Keep log journal_bytes);[intros c0 k Seg;exact(Ap log journal_bytes c0 k(conj eq_refl eq_refl)Seg)|].
unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia. }
intros hp' jn' H' C' off2 Ioff2.
pose proof(heap_fold fin hp hp' Hfin H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r;split;[rewrite TxKeep by(exact(O8 off Ioff));exact Sr|].
split;[destruct(proj1 Tr)as(B1 & B2 & B3 & _);exact(conj(conj B1(conj B2(conj B3 Cont)))Link)|split;[exact Ap|]].
refine(retained_keys_transport en fin log(w2n c)(w2n c)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
- destruct(OH hp c H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(owner_in_items en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(tx_owner_rows en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(owner_addr_distinct en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split;[apply(truncate_row_segments en fin hp r2 Tr2 Dfin Bfin);intros b len x Seg Cell;exact(Keep b len x(fun c0 k Sr0=>A12 b len c0 k Seg Sr0)Cell)|].
split;[exact Ap2|].
refine(retained_keys_transport en fin log(w2n c)(w2n c)hp hp r2 r2(N.le_refl _)eq_refl _(fun k Rg=>Rg)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
(* A forward set/delete on a table g apart from the tx record, the journal and every owner table keeps the owner history. *)
Theorem nonowner_hist_fwd {F}(en fin:state 64 F) tx log c hp g key rv(deleting:bool):
owner_hist en tx log ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals en)journal_key=Some(ValWord c) ->mapped en ->
reusable_instance_ready en hp g ->has_word en(strlit "t")(table_address g) ->has_word en(strlit "key")key ->
(deleting=false ->exists value,has_word en(strlit "value")value) ->
88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->w2n c<=journal_capacity ->
apart_from(fun b n0=>b=tx /\n0=72)g ->apart_from(fun b n0=>b=log /\n0=journal_bytes)g ->
(forall off r0,List.In off[16;48;64] ->gas_cell en tx off=Word(table_address r0) ->truncate_row en hp r0 ->apart_from(instance_segments r0)g) ->
evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord c) ->owner_hist fin tx log.
Proof.
intros OH H Al Lim Count Me Ready T K V Tx TxHp Low LogHp Cap ApTx ApJ ApOwn Run Cf.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c0 k,instance_segments g c0 k ->segment_apart b len c0 k) ->
contained_word b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 A Cell.
destruct deleting.
- apply(runtime_delete_writes en fin g hp rv Ready(proj1 Me)T Run);intros(c0 & k & Seg & Cin).
pose proof(A c0 k Seg)as Sp;unfold segment_apart,contained_word in *;lia.
- destruct(V eq_refl)as(value & Vv);apply(separated_row_set_word en fin hp g key value rv x Ready H Lim Me T K Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(apart_as_segments(fun b0 n0=>b0=b /\n0=len)g)ltac:(intros b0 n0 c0 k[-> ->]Seg;exact(A c0 k Seg))b len(conj eq_refl eq_refl)). }
assert(Post:exists stop,heap_ptr_at fin stop /\w2n hp<=w2n stop).
{ destruct deleting.
- exists hp;split;[unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact H|lia].
- destruct(setter_layout_globals en fin hp rv Me H Al Lim Run)as(_ & stop & Pst & _ & Span);exists stop;exact(conj Pst(proj1 Span)). }
destruct Post as(stop & Pst & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
apply(owner_hist_keep_c en fin tx log hp c stop c H Count(N.le_refl _)OH Pst Grow Cf Dfin Bfin).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
destruct(proj1 T0)as(L & W & Wide & Rep);destruct(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(Keep b len x Lb Ln Eb(fun c0 k Sg=>ApOwn off r0 Ioff S0 T0 b len c0 k Seg Sg)Cell).
- intros o0 O;unfold gas_cell;apply(Keep tx 72 _ Tx ltac:(lia)TxHp(fun c0 k Sg=>ApTx tx 72 c0 k(conj eq_refl eq_refl)Sg)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold gas_cell;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
apply(Keep log journal_bytes _ Low ltac:(change(24<=16777216);lia)LogHp(fun c0 k Sg=>ApJ log journal_bytes c0 k(conj eq_refl eq_refl)Sg)).
unfold contained_word;rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia.
Qed.
Import Qz1669 Qz156b.
(* The apartness premises of nonowner_hist_fwd for the outer table (a live member at tx slot 32) and for a registered inner table. *)
End Qz1678.

Module Qz1679.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qz8c5 Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665 Qz156b Qz1569 Qz156c.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Local Opaque guest_table guestAst evaluate.
(* dir_ext from inner_extended over a list covering every registered prior address. *)
Theorem dir_ext_from_ext {F}(w:state 64 F) bs pl rows n bo arr tx log builder msg fence first kbuf address prior L:
inner_extended w bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
dir_ext w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros Ext Cover hp outer rws H Id Reg Dir.
apply(ext_sub_addr w _ _ _ _ _ _ _ _ _ _ _ _ L _ Ext).
- intros q Iq;apply filter_In in Iq as(Iq & Bq);apply bool_decide_spec in Bq.
destruct(Cover(table_address q)(proj1(Reg _)(ex_intro _ q(conj Iq(conj eq_refl Bq)))))as(q' & I' & A');exists q';exact(conj I' A').
- intros q hq Iq Hq;apply filter_In in Iq as(Iq & _);pose proof Dir as(_ & _ & _ & _ & H' & _ & _ & _ & (_ & _ & Rows & _) & _).
pose proof(heap_fold w hp hq H' Hq)as E;subst hq;exact(proj1(proj1(Rows q Iq))).
Qed.
(* The cover extends when the first publication registers a fresh 32-byte table. *)


(* The restore-entry contract at the driver: the state_restore caller obligation from the entry facts, the runtime tables, the
   owner history and inner_extended over a list covering the registered prior rows. *)
End Qz1679.

Module Qz167a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665 Qz156b Qz1569 Qz156c.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz1679 Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Local Opaque guest_table guestAst evaluate.
(* owner_hist at the initialized empty journal: the three owner slots hold fresh empty tables of the runtime group. *)
Theorem owner_hist_init {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
(forall off,List.In off[16;48;64] ->exists tab,gas_cell s tx off=Word tab /\root_known_empty s tab) ->
owner_hist s tx log.
Proof.
intros(hq & old & fresh & warm & Lay) LogOwn C0 Empty hp jn H C off Ioff.
pose proof Lay as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
pose proof(heap_fold s hp hq H Hq)as E;subst hq.
rewrite C0 in C;injection C as Ej;subst jn.
destruct(tx_owner_rows s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & I16 & I48 & I64 & S16 & S48 & S64 & _).
assert(Pick:exists f,List.In f fresh /\gas_cell s tx off=Word(table_address f)).
{ cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];auto. }
destruct Pick as(f & If & Sf).
assert(If':List.In f((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact If).
destruct(proj1 Gr f If')as(Ready & ApO).
destruct(Empty off Ioff)as(tab & St & Et).
rewrite Sf in St;injection St as Ea.
exists f;split;[exact Sf|split;[split;[exact Ready|left;rewrite Ea;exact Et]|split]].
- intros b n0 c k[-> ->]Seg;exact(ApO log journal_bytes c k LogOwn Seg).
- intros i I;change(w2n(n2w 0:word 64))with 0 in I;lia.
Qed.

(* Every row stored by an ordered record initializer holds an empty table. *)
Lemma records_rows_empty {F}(t:state 64 F) base:forall rws lo hi,records_in_order t base lo hi rws ->
forall r,List.In r rws ->exists tab,gas_cell t base(record_offset r)=Word tab /\root_known_empty t tab.
Proof.
induction rws as[|r0 more IH];intros lo hi Ord r I;[destruct I|].
destruct Ord as(tab & stop & _ & (Slot & _ & (ks & ns & ord & half & _ & _ & Em & _)) & _ & Rest).
destruct I as[<-|I];[exists tab;exact(conj(proj2 Slot)Em)|exact(IH stop hi Rest r I)].
Qed.
(* The actual fresh owner slots: after the checked transaction record initializer, slots 16/48/64 hold empty tables. *)


(* The checked tx_record_init run gives them directly. *)
End Qz167a.

Module Qz167b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz1679 Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Local Opaque guest_table guestAst evaluate.
(* A writer that keeps memory below the old heap pointer (fresh allocation and scratch writes), grows the heap and keeps bs/ts,
   domain and endianness carries the runtime tables and inner_extended (same lists). *)
Theorem below_hp_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first L hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(hq & old & fresh & warm & Lay) Ext H Pt At Span Gbs Gts Dom Byt Keep.
pose proof Lay as(Hq & _).
pose proof(heap_fold s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Gbs Gts Dom Byt).
intros a La;apply Keep;exact(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Lay a La). }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;destruct(proj1(proj1 Gr r I))as(B & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide b len Seg)as(_ & _ & End);unfold contained_word in Cell;lia. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
Import Qz1674 Qzdcb.
(* The same writers keep the owner history: the owner tables, the tx record and the journal all lie below the heap pointer. *)
Theorem owner_hist_below {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp stop c:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
FLOOKUP(globals s)journal_key=Some(ValWord c) ->FLOOKUP(globals t)journal_key=Some(ValWord c) ->w2n c<=journal_capacity ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->
owner_hist t tx log.
Proof.
intros Rs OH H Pt Grow Cs Ct Cap Before After Dom Byt Keep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq H Hq)as E;subst hq.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(owner_hist_keep_c s t tx log hp c stop c H Cs(N.le_refl _)OH Pt Grow Ct Dom Byt).
- intros off r0 _ _ T0 b len x Seg Cell;apply Keep;destruct(proj1 T0)as(B & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide b len Seg)as(_ & _ & End);unfold contained_word in Cell;lia.
- intros o0 O;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold gas_cell;apply Keep;destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
rewrite frame_slot_offset by lia;destruct Oo as[->| ->];lia.
Qed.
End Qz167b.

Module Qz167c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Local Opaque guest_table guestAst evaluate.
Definition restore_arg:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");Const(n2w 24)]).




(* Inside frame_epilogue, the only call is state_restore(Load(cur_cont+24)) at the entry state, guarded by a nonzero ev+160 flag. *)


(* The state_restore entry from that call: restore_body with snap bound to the loaded snapshot word, same memory and globals. *)



(* Site (b): every state_restore call launched by a frame_epilogue whose entry has the frame of mid (memory, globals, domain)
   meets the builder caller obligation, from the rollback premises stated at mid; the restore argument is the
   snapshot word at cur_cont+24 and the count is the current journal_n of mid, not that snapshot. *)
End Qz167c.

Module Qz167d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.

Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167c Qz167b Qz166c Qz1663 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd.
Local Opaque guest_table guestAst evaluate.
(* The rollback facts that the frame_epilogue restore needs, as a frame invariant of run_frames. *)
Definition rollback_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first:=
exists rn prior L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory x tx floor log kbuf address prior(w2n rn) /\
journal_targets x log(w2n rn)(known_journal_table x tx address prior) /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\owner_hist x tx log /\
inner_extended x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p).
Lemma rollback_live_frame {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
state_frame y=state_frame x ->rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
rollback_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Fr(rn & prior & L & N & Cap & D & T & R & O & E & Cv).
exists rn,prior,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(full_directory_frame x y _ _ _ _ _ _ _ Fr D).
- change(journal_targets(state_frame y)log(w2n rn)(known_journal_table(state_frame y)tx address prior));rewrite Fr;exact T.
- exact(rt_frame x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(hist_frame x y _ _ Fr O).
- exact(ext_frame x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.
(* Journal cells below the transaction record survive writes above the heap pointer. *)
Lemma journal_cell_keep {F}(x y:state 64 F)(log tx hp i:word 64) off:
w2n i<journal_capacity ->w2n log+journal_bytes<=w2n tx ->w2n tx<w2n hp ->off+8<=32 ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->gas_cell y(journal_slot log i)off=gas_cell x(journal_slot log i)off.
Proof.
intros I After Below O Keep;assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(journal_slot_range log i I Fit)as(Ps & Es);unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma rjk_heap {F}(x y:state 64 F)(log tx hp stop:word 64) c r:
retained_journal_keys x log c hp r ->c<=journal_capacity ->w2n log+journal_bytes<=w2n tx ->w2n tx<w2n hp ->w2n hp<=w2n stop ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->retained_journal_keys y log c stop r.
Proof.
intros K Cap After Below Grow Keep i I C0.
rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After Below ltac:(lia) Keep)in C0.
destruct(K i I C0)as(key & K8 & st & A1 & A2 & B1 & B2 & Sep).
exists key;split;[rewrite(journal_cell_keep x y log tx hp i 8 ltac:(lia) After Below ltac:(lia) Keep);exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
(* Writes above the heap pointer that keep the journal count and pointers keep the rollback invariant. *)
Theorem rollback_live_heap {F}(x y:state 64 F) hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros(rn & prior & L & N & Cap & D & T & R & O & E & Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(below_hp_frame x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry & Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(owner_hist_below x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,prior,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(transaction_storage_directory_frame x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;apply Keep;unfold contained_word in Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- lia.
-- pose proof(row_segments_below x hp outer b n0 Tro Seg);lia.
-- pose proof(row_segments_below x hp r b n0(proj1(Rws r Ir))Seg);lia.
+ intros i I C0 C16.
rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After ltac:(lia) ltac:(lia) Keep)in C0.
rewrite(journal_cell_keep x y log tx hp i 16 ltac:(lia) After ltac:(lia) ltac:(lia) Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(journal_cell_keep x y log tx hp i 24 ltac:(lia) After ltac:(lia) ltac:(lia) Keep);exact P24.
+ exact(rjk_heap x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(rjk_heap x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After ltac:(lia) ltac:(lia) Keep),(journal_cell_keep x y log tx hp i 8 ltac:(lia) After ltac:(lia) ltac:(lia) Keep),(journal_cell_keep x y log tx hp i 24 ltac:(lia) After ltac:(lia) ltac:(lia) Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell in *;rewrite Keep;[exact Gc|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
(* Site (b) from the invariant: the frame_epilogue restore launched at a rollback_live state meets the caller obligation. *)
End Qz167d.

Module Qz167e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz81 Qze1 Qz54 Qz3 Qz5 Qzdf Qz8f Qz173 Qz36d Qz8aa Qz1c6 Qzf0 Qz1 Qz18 Qz51 Qz50 Qz4a Qze3 Qz8b1 Qz8b0 Qzdc2 Qz8b2 Qz8af Qz899.
Open Scope N_scope.
Import Parameters.
Import Qz11fb.
Lemma witer_cons {F} g p(s s1 t:state 64 F) wv r:eval s g=Some(ValWord wv) ->wv<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,s1) ->
(r=None \/r=Some panSem.Continue) ->witer g p s1 t ->witer g p s t.
Proof.
intros G N C E R W;induction W as[|w wv' r' u W IH G' N' C' E' R'].
- exact(wi1 g p s s wv r s1(wi0 g p s)G N C E R).
- exact(wi1 g p s w wv' r' u IH G' N' C' E' R').
Qed.
Lemma while_exit {F} g p(s t:state 64 F):(forall(x y:state 64 F),evaluate(p,x)<>(Some panSem.Break,y)) ->
evaluate(While g p,s)=(None,t) ->witer g p s t /\eval t g=Some(ValWord(n2w 0)).
Proof.
intros NB;remember(clock s)as c eqn:Ec;revert s t Ec;induction c as[c IH]using(well_founded_induction N.lt_wf_0);intros s t Ec Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[wv]| |]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(wv=n2w 0)))eqn:B.
- destruct(clock s=?0)eqn:Cz;[discriminate Run|].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[r s1]eqn:E.
assert(N:wv<>n2w 0)by(intro Z;assert(T:bool_decide(wv=n2w 0)=true)by(apply bool_decide_spec;exact Z);rewrite T in B;discriminate B).
apply N.eqb_neq in Cz.
assert(Lt:clock s1<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as K;cbn[dec_clock clock]in K|-*;unfold dec_clock in K;cbn in K;lia).
destruct r as[res|].
+ destruct res;try discriminate Run;[exfalso;exact(NB _ _ E)|].
destruct(IH(clock s1)ltac:(lia)s1 t eq_refl Run)as(W & Z);split;[|exact Z].
exact(witer_cons g p s s1 t wv _ G N Cz E(or_intror eq_refl)W).
+ destruct(IH(clock s1)ltac:(lia)s1 t eq_refl Run)as(W & Z);split;[|exact Z].
exact(witer_cons g p s s1 t wv _ G N Cz E(or_introl eq_refl)W).
- injection Run as <-;split;[apply wi0|].
destruct(bool_decide(wv=n2w 0))eqn:B2;[apply bool_decide_spec in B2;subst wv;exact G|discriminate B].
Qed.
Import Qz73.
Lemma while_ordinary {F} g p(s t:state 64 F) r:(forall(x y:state 64 F) r0,evaluate(p,x)=(r0,y) ->ordinary_exit r0) ->
evaluate(While g p,s)=(r,t) ->ordinary_exit r.
Proof.
intros Ok;remember(clock s)as c eqn:Ec;revert s t r Ec;induction c as[c IH]using(well_founded_induction N.lt_wf_0);intros s t r Ec Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[wv]| |]|];try(injection Run as <- _;exact Logic.I).
destruct(negb _);[|injection Run as <- _;exact Logic.I].
destruct(clock s=?0)eqn:Cz;[injection Run as <- _;exact Logic.I|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(p,dec_clock s))as[r0 s1]eqn:E.
apply N.eqb_neq in Cz.
assert(Lt:clock s1<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as K;unfold dec_clock in K;cbn in K;lia).
pose proof(Ok _ _ _ E)as O.
destruct r0 as[res|];[destruct res;cbn in O;try contradiction O;injection Run as <- _;exact Logic.I|exact(IH(clock s1)ltac:(lia)s1 t r eq_refl Run)].
Qed.
End Qz167e.

Module Qz167f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz167c Qz167e Qz1ba Qzdc2 Qz8f Qzf0 Qz46d.
Local Opaque guest_table guestAst evaluate.
Lemma restore_shape:function_body guestFn_state_restore=Seq restore_loop(panLang.Return(Const(n2w 0))).
Proof. vm_compute;reflexivity. Qed.
(* A returning state_restore ends at a loop head whose guard is 0 (journal_n <= snap), with its locals emptied. *)
Lemma restore_exit {F}(e z:state 64 F) ret:evaluate(function_body guestFn_state_restore,e)=(Some(panSem.Return ret),z) ->
exists w,witer journal_guard journal_body e w /\eval w journal_guard=Some(ValWord(n2w 0)) /\z=empty_locals w.
Proof.
rewrite restore_shape;intros Run.
destruct(seq_return_after _ _ _ _ _(fun x y v H=>while_ordinary journal_guard journal_body x y _(falls_through_sound journal_body eq_refl)H)Run)as(w & L & R).
destruct(while_exit journal_guard journal_body e w(fun x y H=>falls_through_sound journal_body eq_refl x y _ H)L)as(W & G).
exists w;split;[exact W|split;[exact G|]].
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;destruct(_<=?_)in R;[injection R as _ <-;reflexivity|discriminate R].
Qed.
(* The epilogue either keeps the frame (no restore) or runs state_restore from an entry e with mid's frame and snap,
   ending at the final loop head w, whose frame the epilogue's exit state has. *)
Theorem epilogue_exit {F}(mid ep:state 64 F):code mid=guest_table ->evaluate(epilogue_call,mid)=(None,ep) ->
state_frame ep=state_frame mid \/
exists e w sw,state_frame e=state_frame mid /\has_word e(strlit "snap")sw /\
eval(set_locals(locals e)mid)restore_arg=Some(ValWord sw) /\
witer journal_guard journal_body e w /\eval w journal_guard=Some(ValWord(n2w 0)) /\state_frame ep=state_frame w.
Proof.
intros C Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in *.
cbv[function_body guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _(fun x y v H=>falls_through_sound p eq_refl x y _ H)Body)as(m & Choose & End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- right;destruct(ordinary_call_exit _ _ _ _ _ Choose Logic.I)as(vs2 & b2 & ls2 & rt2 & rv2 & z2 & Args & L2 & Body2 & _ & ->).
cbn[extra.OPT_MMAP]in Args;match type of Args with context[eval en ?a]=>destruct(eval en a)as[v|]eqn:A end;[|discriminate Args];cbn in Args;injection Args as <-.
assert(Fr:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
assert(Cen:code en=guest_table)by exact C.
unfold lookup_code in L2;rewrite Cen,Fr in L2;match type of L2 with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection L2 as <- <- _|discriminate L2].
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct v as[[w0]| |];cbn in Sh;try discriminate Sh.
destruct(restore_exit _ _ _ Body2)as(w & W & G & ->).
exists(set_locals(FEMPTY |++ [(strlit "snap",ValWord w0)])(dec_clock en)),w,w0.
split;[reflexivity|split;[unfold has_word;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact A|split;[exact W|split;[exact G|reflexivity]]]]].
- left;rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity.
Qed.
End Qz167f.
