From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0014 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0018 ProofBatch0003 ProofBatch0008 ProofBatch0015 ProofBatch0001 ProofBatch0016 ProofBatch0010 ProofBatch0013 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.

Module Qzo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Definition destination_slot n:=QU.increment (strlit "e") (n2w n).
Definition source_slot n:=QU.increment (strlit "msg") (n2w n).
Fixpoint copy_message_fields (fields:list(N*N)) (tail:prog 64) :=
match fields with []=>tail|(dst,src)::rest=>
Seq (Store (destination_slot dst) (panLang.Load One (source_slot src))) (copy_message_fields rest tail) end.
Definition copy_fields_memory (e msg:word 64) (fields:list(N*N)) :=
fun (mem:word 64->word_lab 64) =>
List.fold_left (fun m f=>fun a=>if decide(a=(e+n2w(fst f))%w) then m (msg+n2w(snd f))%w else m a) fields mem.
Lemma message_copy_step {F} (s t:state 64 F) e msg dst src :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
evaluate(Store (destination_slot dst) (panLang.Load One (source_slot src)),s)=(None,t) ->
memory t=copy_fields_memory e msg [(dst,src)] (memory s).
Proof.
intros De Sr E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
unfold destination_slot,source_slot in E;rewrite (increment_eval _ _ _ _ De) in E.
cbn [eval] in E;rewrite (increment_eval _ _ _ _ Sr) in E.
cbn [ValWord mem_load mem_load_f is_wf_shape] in E;destruct (classical_dec _) in E;try discriminate E.
cbn [flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec _) in E;try discriminate E.
injection E as <-;apply functional_extensionality;intro a.
cbn [set_memory memory copy_fields_memory List.fold_left fst snd];rewrite combin.APPLY_UPDATE_THM;repeat destruct (decide _);congruence.
Qed.
Lemma message_copies_run {F} fields tail (s t:state 64 F) e msg ret :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
evaluate(copy_message_fields fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ memory u=copy_fields_memory e msg fields (memory s) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as [|[dst src] rest IH];intros s De Sr E.
- exists s;auto.
- destruct (return_after_store _ _ _ _ _ _ E) as (v & W & T).
destruct (store_keeps_bindings _ _ _ _ W) as (L & G).
pose proof (message_copy_step _ _ _ _ _ _ De Sr W) as M.
assert (V:has_word v (strlit "e") e /\ has_word v (strlit "msg") msg) by (unfold has_word;rewrite L;auto).
destruct V as [V1 V2];destruct (IH _ V1 V2 T) as (u & Lu & Gu & Mu & Finish).
exists u;rewrite Lu,Gu,Mu,L,G,M;auto.
Qed.

Fixpoint after_memory_allocation (p:prog 64):prog 64:=
match p with DecCall k _ _ _ q => if bool_decide(k=strlit "mem") then q else after_memory_allocation q
| Seq _ q | Dec _ _ _ q => after_memory_allocation q | _ => Skip end.
Definition copied_header:=after_stores 3 (after_memory_allocation (function_body guestFn_frame_new)).
Definition after_header:=after_stores 4 copied_header.
Definition header_offsets:list(N*N):=[(48,112);(56,120);(64,40);(72,48)].
Lemma actual_header_copies : copied_header=copy_message_fields header_offsets after_header.
Proof. reflexivity. Qed.
Theorem installed_header_disjoint {F} (s t:state 64 F) e msg gas bank ret :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
w2n e+280<=dimword 64 ->
(w2n msg+176<=w2n e \/ w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(copied_header,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\
gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
(forall addr,(w2n addr<w2n e \/ w2n e+280<=w2n addr) -> memory u addr=memory s addr) /\
evaluate(after_header,u)=(Some(panSem.Return ret),t).
Proof.
intros E M Bounds Sep Room G B;rewrite actual_header_copies;intro Run.
destruct (message_copies_run header_offsets after_header s t e msg ret E M Run) as (u & L & Gl & Mem & Tail).
exists u;split;[exact L|split;[exact Gl|]].
assert (Eoff:forall i,i<=72 -> w2n(e+n2w i)%w=w2n e+i) by (intros;apply frame_slot_offset;lia).
assert (Moff:forall i,i<=120 -> w2n(msg+n2w i)%w=w2n msg+i) by (intros;apply frame_slot_offset;lia).
unfold gas_cell in *;rewrite Mem.
cbn [copy_fields_memory header_offsets List.fold_left fst snd].
Ltac slot_decide Eoff Moff := repeat match goal with
| |- context [decide (?a = ?b)] => let Eq:=fresh in let Ne:=fresh in destruct (decide(a=b)) as [Eq|Ne];
[try solve [pose proof (f_equal w2n Eq) as Bad;repeat rewrite Eoff in Bad by lia;repeat rewrite Moff in Bad by lia;lia]|try contradiction]
end.
split;[slot_decide Eoff Moff;exact G|split;[slot_decide Eoff Moff;exact B|]].
split;[intros addr Above;slot_decide Eoff Moff;reflexivity|exact Tail].
Qed.



Import QaF QaO QgT QcG QL4.
Fixpoint copy_steps (fields:list(N*N)) : N:=
match fields with []=>0 |(dst,src)::rest=>
1+statement_steps (Store (destination_slot dst) (panLang.Load One (source_slot src)))+copy_steps rest end.
End Qzo.

Module QqD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QgP Qhh.
Open Scope N_scope.













Lemma release_updates_pointer {F} (s t:state 64 F) key mark value :
has_word s (strlit "m") mark ->
evaluate(Seq (Assign Global key (Var Local (strlit "m"))) (panLang.Return (Const (n2w 0))),s)=
(Some(panSem.Return value),t) ->
globals t=globals s |+ (key,ValWord mark).
Proof.
intros arg E;rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite arg in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.







Import Qae Qjg QZ QlF QaT.
Import alignment.
Import lemmas.
Lemma arena_pointer_finish {F} field (s t:state 64 F) p q value :
has_word s (strlit "p") p -> has_word s (strlit "q") q ->
evaluate(Seq (Assign Global (field) (Var Local (strlit "q")))
(panLang.Return (Var Local (strlit "p"))),s)=(Some(panSem.Return value),t) ->
value=ValWord p /\ memory t=memory s /\ globals t=globals s |+ (field,ValWord q).
Proof.
intros P Q E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Q in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_kvar set_global globals locals set_globals] in E.
rewrite P in E;destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate E].
Qed.
End QqD.

Module Qih.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qzo QqD.
Import QQ.
Import Qax Qae.
Import Parameters.
Import QcX.
Definition safe_scratch_mark (fp m:word 64):=w2n fp<=w2n m /\ w2n m<=scratchEnd /\ aligned 3 m.
Definition safe_frame_mark (sp m:word 64):=scratchStart<=w2n m /\ w2n m<=w2n sp /\aligned 3 m.
Theorem restored_scratch_arenas {F} (s t:state 64 F) hp fp sp m rv:
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "m") m ->safe_scratch_mark fp m ->
evaluate(function_body guestFn_scratch_release,s)=(Some(panSem.Return rv),t) ->
arena_pointers t hp fp m /\ordered_arenas hp fp m.
Proof.
intros (Hp & Fp & Sp) Ord M Safe Run;pose proof(release_updates_pointer s t (strlit "scratch_ptr") m rv M Run) as G.
split;[unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;auto|unfold ordered_arenas,safe_scratch_mark in *;tauto].
Qed.
Theorem restored_frame_arenas {F} (s t:state 64 F) hp fp sp m rv:
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "m") m ->safe_frame_mark sp m ->
evaluate(function_body guestFn_frame_mem_release,s)=(Some(panSem.Return rv),t) ->
arena_pointers t hp m sp /\ordered_arenas hp m sp.
Proof.
intros (Hp & Fp & Sp) Ord M Safe Run;pose proof(release_updates_pointer s t (strlit "frame_mem_ptr") m rv M Run) as G.
split;[unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;auto|unfold ordered_arenas,safe_frame_mark in *;tauto].
Qed.
End Qih.

Module QOL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qzo QqD.
Import QQ.
Import Qax Qae.
Import Parameters.
Lemma rounded_frame_growth p n sp:w2n p<=w2n sp ->w2n sp<=scratchEnd ->w2n n<=w2n(sp-p)%w ->
w2n p+w2n n<=w2n(heap_next p n).
Proof.
intros P Top Bytes;rewrite word_sub_w2n in Bytes by(apply WORD_LS;assumption).
change scratchEnd with 2965299200 in Top;unfold heap_next;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64)) with 7;change(dimword 64) with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3) with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Theorem frame_allocation_ordered {F} (s t:state 64 F) val:code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->guest_arenas t.
Proof.
intros C (hp & fp & sp & (Hp & Fp & Sp) & Low & Hcap & Floor & Order & End & Ah & Af & As0) E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv) in P;rewrite Fp in P;injection P as <-.
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct(cmp_lower_false _ _ _ Test) as (avail & n & Diff & Narg & Enough).
destruct(subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim)) in High;rewrite Sp in High;injection High as <-.
cbn [eval set_var set_locals locals] in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(heap_next fp n)) by(unfold heap_next;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & Done).
destruct(cmp_lower_false _ _ _ Test2) as (z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z)) in High2;rewrite Sp in High2;injection High2 as <-.
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(arena_pointer_finish _ _ _ fp (heap_next fp n) _) in Done;
try solve[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as (_ & Mem & G);exists hp,(heap_next fp n),sp;split.
- unfold arena_pointers;cbn [globals set_locals];rewrite G,!FLOOKUP_UPDATE;auto.
- pose proof(rounded_frame_growth fp n sp Order End Enough) as Grow.
unfold ordered_arenas;repeat split;try assumption;try lia;unfold heap_next;apply aligned_align.
Qed.
End QOL.

Module Qc7i.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx QqZ QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkT QTs QaB.
Import Qgu Qrz.

Import QaM QOp.
Import QRs QcG QaF QaO.
Theorem indexed_byte_window_fine {F} name key rhs body b :
nested_stride name body=Some 0 -> nested_stride key body=Some 1 ->
(forall (s t:state 64 F),mapped s -> evaluate(body,s)=(None,t) ->
exists v,eval s (LoadByte(indexed_address name key 1))=Some v) ->
@fine_budget F statement_steps body b ->
let p:=While (Cmp Lower (Var Local key) rhs) body in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+b)*window_budget 1).
Proof.
intros frame step inside price p s r t k M E nt W.
set (rank:=fun st:state 64 F=>1+match eval st (indexed_address name key 1) with Some(Val(Word w))=>arena_rank w 1|_=>0 end).
unfold p in *;clear p.
set (g:=Cmp Lower (Var Local key) rhs:exp 64) in *.
assert (cost:k<=statement_steps (While g body)+(statement_steps (While g body)+b)*rank s).
{ eapply (ranked_fine_work statement_steps g body (fun st j=>mapped st /\ j=rank st) b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u [Map ->] G nz clk B good.
destruct (lower_true _ _ _ _ G nz) as (i & up & I & U & L).
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta.
split;[intros h H;exact (price (dec_clock st) _ _ h Map B good H)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia|contradiction].
destruct (inside (dec_clock st) u Map B) as (val & Read).
destruct (loaded_inside true _ (dec_clock st) _ (proj2 Map) Read) as (w & A & valid).
destruct (indexed_inputs _ _ _ _ _ A) as (p & idx & P & Idx & Eq);injection Eq as ->.
change (has_word st key idx) in Idx;unfold has_word in Idx,I;rewrite I in Idx;injection Idx as <-.
pose proof(nested_stride_sound _ _ _ frame (dec_clock st) p P) as same;rewrite B,(proj1 WORD_ADD_0) in same.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite (indexed_eval u name key p _ 1 same delta),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold window_budget.
destruct(eval s _) as [[[w]| | ]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End Qc7i.

Module Qc7j.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qc7i Qgu QaOG QdG QcG QT QN QaF QaO QQ QkT.
Open Scope N_scope.
Lemma length_loop_reads {F} (s t:state 64 F): evaluate(snd length_loop,s)=(None,t) ->
exists v,eval s (LoadByte(indexed_address (strlit "p") (strlit "i") 1))=Some v.
Proof.
set (ld:=LoadByte(indexed_address (strlit "p") (strlit "i") 1)).
set (sh:=panLang.Shift ast.Lsl (Var Local (strlit "v")) (Const(n2w 8)):exp 64).
destruct(eval s ld) eqn:L;[eauto|].
intro Run;change (evaluate(Seq (Assign Local (strlit "v") (Op Or [sh;ld])) (Assign Local (strlit "i") (Op Add [Var Local (strlit "i");Const(n2w 1)])),s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body] in Run.
assert(B:eval s (Op Or [sh;ld])=None) by (cbn [eval extra.OPT_MMAP];destruct(eval s sh);now rewrite ?L).
rewrite B in Run;discriminate.
Qed.
Definition length_window_extra callee g b:=option_map (fun price=>(statement_steps(While g b)+price)*window_budget 1) (normal_quote callee b).
Lemma length_window_price {F} callee n: @normal_env F callee ->
normal_quote_using (length_window_extra callee) callee (function_body guestFn_rlp_read_length)=Some n ->
@fine_budget F statement_steps (function_body guestFn_rlp_read_length) n.
Proof.
intro Env;apply normal_quote_using_sound;[exact Env|].
cbn [function_body guestFn_rlp_read_length body loop_obligations];repeat split.
intros extra Q;unfold length_window_extra in Q.
change (option_map (fun price=>(statement_steps(While (fst length_loop) (snd length_loop))+price)*window_budget 1) (normal_quote callee (snd length_loop))=Some extra) in Q.
destruct(normal_quote callee (snd length_loop)) as [b|] eqn:Quote;[|discriminate];injection Q as <-.
apply (@indexed_byte_window_fine F (strlit "p") (strlit "i") (Var Local(strlit "n")) (snd length_loop) b);[reflexivity|reflexivity|intros;eapply length_loop_reads;eassumption|].
exact(normal_quote_sound _ Env _ _ Quote).
Qed.
End Qc7j.

Module QWx.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qc7j Qcc QrO QgF QyE QdG QagA QcJo Qhm QrL QN QT QcG QaF.
Open Scope N_scope.
Definition install_length (m:summary_map):=match normal_quote_using (length_window_extra (normal_lookup m))
(normal_lookup m) (function_body guestFn_rlp_read_length) with
|Some price=>m |+ (strlit "rlp_read_length",price) |None=>m end.
Lemma install_length_sound {F} m:@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (install_length m)).
Proof.
intro Env;unfold install_length;destruct(normal_quote_using _ _ _) as [n|] eqn:Q;[|exact Env].
exact(put_body_bound m _ _ _ _ n Env read_length_lookup (length_window_price _ _ Env Q)).
Qed.
Local Opaque guest_table traversal_quote normal_lookup.
Definition reprice_traversal (m:summary_map) f:summary_map:=
match FLOOKUP guest_table f with Some(args,(p,_))=>
match traversal_quote f args (normal_lookup m) p with
|Some n=>m |+ (f,n)|None=>m end |None=>m end.
Lemma reprice_traversal_sound {F} m f: @normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (reprice_traversal m f)).
Proof.
intro Env;unfold reprice_traversal;destruct(FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:D;[|exact Env].
destruct(traversal_quote f ps _ p) as [n|] eqn:Q;[|exact Env].
exact(put_body_bound m f ps p sh n Env D (traversal_quote_sound _ _ _ _ _ _ Env D Q)).
Qed.
Definition length_callers:=map strlit ["rlp_item_header";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";
"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"tx_scalar_item";
"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item";"tx_list_item"].
Definition length_decoder_table:=fold_left reprice_decoder bounded_decoders
(fold_left reprice_traversal length_callers (install_length decoder_table)).
Local Opaque install_length reprice_traversal reprice_decoder decoder_table.
Lemma length_decoder_table_sound {F}:@normal_env F (normal_lookup length_decoder_table).
Proof.
apply(fold_selected reprice_decoder (fun m=>@normal_env F (normal_lookup m)) bounded_decoders (@reprice_decoder_sound F));
[intros;assumption|].
apply(fold_selected reprice_traversal (fun m=>@normal_env F (normal_lookup m)) length_callers);
[intros;apply reprice_traversal_sound;assumption|intros;assumption|apply install_length_sound,decoder_table_sound].
Qed.
Definition mapped_decoder_price:=5760375972377554782940392174565145127918624695372098818900296729599450.
Example mapped_decoder_checked:normal_lookup length_decoder_table (strlit "decode_transaction")=Some mapped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Theorem mapped_decoder_budget {F}:@fine_budget F statement_steps (function_body guestFn_decode_transaction) mapped_decoder_price.
Proof.
eapply(@length_decoder_table_sound F (strlit "decode_transaction") [(strlit "p",One);(strlit "len",One)] _ One);
[vm_compute;reflexivity|exact mapped_decoder_checked].
Qed.
End QWx.

Module QaA4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx QqZ QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkT QTs QaB.
Import Qgu Qrz.

Import QOp QcG QaF.
Lemma indexed_fine_window {F} guard body base key scale stride byte b :
head_read body=Some(byte,indexed_address base key scale) ->
nested_stride base body=Some 0 -> nested_stride key body=Some stride ->
0<stride*scale<=32 -> @fine_budget F statement_steps body b ->
let cost:=statement_steps (While guard body) in @fine_budget F statement_steps (While guard body) (cost+(cost+b)*window_budget (stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set (rank:=fun st:state 64 F=>1+index_rank base key scale stride st).
assert (bound:h<=cost+(cost+b)*rank s).
{ eapply (ranked_fine_work statement_steps guard body (fun st k=>mapped st /\ k=rank st) b);
[|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u [Map ->] G nz clk B nt.
split;[intros j;exact (price (dec_clock st) res u j Map B nt)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia].
all: destruct (head_read_active _ _ _ _ _ _ read B ltac:(auto)) as [val V];
destruct (loaded_inside _ _ (dec_clock st) _ (proj2 Map) V) as (w & A & inside);
destruct (indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
- pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta;exact (False_ind _ delta).
- pose proof (nested_stride_sound _ _ _ base_fixed (dec_clock st) p P) as p';rewrite B,(proj1 WORD_ADD_0) in p'.
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as i';rewrite B in i'.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ scale p' i'),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;assumption.
}
unfold rank,index_rank in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold window_budget;destruct (eval s _) as [[[w]|fs|nm fs]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import string.
Import mlstring.
Import Ast.
Import QT QN QgF QyE QWx QdG.
Definition versioned_program:=function_body guestFn_is_valid_versioned_hashes.
Definition versioned_loop_parts:=match versioned_program with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While g b) _)))))))=>(g,b)
| _=>(Const(n2w 0),panLang.Skip) end.
Definition versioned_table:=add_normal length_decoder_table (strlit "tx_is_blob").
Definition versioned_row_quote:=counted_quote (normal_lookup versioned_table) 1 (snd versioned_loop_parts).
Definition versioned_row_price:=5760375972377554782940392174565145128012725467914448658134553160905133.
Example versioned_row_checked:versioned_row_quote=Some versioned_row_price.
Proof. vm_compute;reflexivity. Qed.
Lemma versioned_price_env {F}:@normal_env F (normal_lookup versioned_table).
Proof. exact(add_normal_sound _ _ (@length_decoder_table_sound F)). Qed.
Local Opaque versioned_table normal_lookup.
Lemma versioned_row_sound {F}:@fine_budget F statement_steps (snd versioned_loop_parts) versioned_row_price.
Proof.
exact(counted_quote_sound _ 1 versioned_price_env _ _ versioned_row_checked).
Qed.
Definition versioned_extra (g:exp 64)(b:prog 64):=Some((statement_steps(While g b)+versioned_row_price)*window_budget 16).
Definition versioned_scan_quote:=normal_quote_using versioned_extra (fun _=>None) versioned_program.
Lemma versioned_scan_sound {F} n:versioned_scan_quote=Some n ->@fine_budget F statement_steps versioned_program n.
Proof.
intro Q;refine(@normal_quote_using_sound F versioned_extra (fun _=>None) _ versioned_program n _ Q);[intros f args p sh k D H;discriminate H|].
unfold versioned_program,function_body;cbn [guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra [= <-];exact(@indexed_fine_window F (fst versioned_loop_parts) (snd versioned_loop_parts) (strlit "txs") (strlit "i") 16 1 false versioned_row_price eq_refl eq_refl eq_refl ltac:(split;reflexivity || discriminate) (@versioned_row_sound F)).
Qed.
Definition versioned_scan_price:=11198515775532184686996086594514917693225842687524903165283631176766436040362507.
Example versioned_scan_checked:versioned_scan_quote=Some versioned_scan_price.
Proof. vm_compute;reflexivity. Qed.
End QaA4.

Module QJw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

 
Definition open_cost:Type:=(N*list mlstring)%type.
Definition static_cost (n:N):open_cost:=(n,[]).
Definition add_open (x y:open_cost):open_cost:=(fst x+fst y,snd x++snd y).
Definition max_static (x y:open_cost):option open_cost:=match snd x,snd y with
|[],[]=>Some(static_cost(N.max(fst x)(fst y)))|_,_=>None end.
Definition join_open op (x y:option open_cost):option open_cost:=
match x,y with Some a,Some b=>op a b|_,_=>None end.
Definition sum_open:=join_open(fun a b=>Some(add_open a b)).
Definition prefix_open n:=option_map(fun x:open_cost=>(n+fst x,snd x)).
Fixpoint fine_open_quote (env:mlstring->option open_cost) (p:prog 64):option open_cost:=
prefix_open (statement_steps p) (match p with
|Dec _ _ _ q=>fine_open_quote env q
|Seq a b=>sum_open (fine_open_quote env a)(fine_open_quote env b)
|If _ a b=>join_open max_static (fine_open_quote env a)(fine_open_quote env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q)))) f _=>sum_open (env f)(fine_open_quote env q)
|panLang.Call _ f _=>env f
|While g b=>option_map static_cost (loop_extra_price statement_steps g b)
|_=>Some(static_cost 0) end).
Definition open_value (prices:mlstring->N) (x:open_cost):=fst x+fold_right N.add 0 (map prices(snd x)).
Definition quoted_by prices (x:option open_cost)(y:option N):=forall t,x=Some t ->y=Some(open_value prices t).
Lemma static_quoted prices v:quoted_by prices(option_map static_cost v)v.
Proof. destruct v as [n|];intros x;[intros [= <-];unfold open_value,static_cost;cbn;rewrite N.add_0_r;reflexivity|discriminate]. Qed.
Lemma prefix_quoted prices n a b:quoted_by prices a b ->quoted_by prices (prefix_open n a)(prefix_grade n b).
Proof.
intros A;destruct a as [x|];intros t;[|discriminate];intros [= <-];rewrite(A _ eq_refl);unfold prefix_grade,open_value;cbn [option_map fst snd];f_equal;lia.
Qed.
Lemma open_value_add prices x y:open_value prices(add_open x y)=open_value prices x+open_value prices y.
Proof.
destruct x as [a xs],y as [b ys];unfold open_value,add_open;cbn [fst snd];rewrite map_app,fold_right_app.
assert(Sum:forall l z,fold_right N.add z l=fold_right N.add 0 l+z) by (induction l;intros z;cbn;[lia|rewrite IHl;lia]).
rewrite Sum;lia.
Qed.
Lemma sum_quoted prices a b c d:quoted_by prices a c ->quoted_by prices b d ->quoted_by prices(sum_open a b)(sum_grades c d).
Proof.
intros A B;destruct a as [x|],b as [y|];intros t Q;try discriminate Q;injection Q as <-.
rewrite(A _ eq_refl),(B _ eq_refl),open_value_add;reflexivity.
Qed.
Lemma max_quoted prices a b c d:quoted_by prices a c ->quoted_by prices b d ->quoted_by prices(join_open max_static a b)(both_cost N.max c d).
Proof.
intros A B;destruct a as [[x xs]|],b as [[y ys]|];intros t Q;try discriminate Q.
destruct xs,ys;try discriminate Q;injection Q as <-;rewrite(A _ eq_refl),(B _ eq_refl).
unfold open_value,static_cost;cbn [fst snd map fold_right both_cost];rewrite !N.add_0_r;reflexivity.
Qed.
Theorem fine_open_correct prices env callee:(forall f,quoted_by prices (env f)(callee f)) ->
forall p,quoted_by prices (fine_open_quote env p)(normal_quote callee p).
Proof.
intros Calls;fix IH 1;intro p;destruct p;apply prefix_quoted;try solve[exact(static_quoted prices (Some 0))|apply static_quoted|apply IH|apply sum_quoted;apply IH|apply max_quoted;apply IH|apply sum_quoted;[apply Calls|apply IH]].
destruct o as [[dst [[tag [key h]]|]]|];try apply Calls;apply sum_quoted;[apply Calls|apply IH].
Qed.
End QJw.

Module QJU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Definition attempt_ticks:=header_costs |+ (strlit "validate_headers",validate_headers_ticks)
.
Lemma attempt_ticks_sound {F}:@term_sound F attempt_ticks.
Proof.
unfold attempt_ticks;apply put_term;[exact header_costs_sound|exact validate_headers_budget].
Qed.
Definition routine_price table f:=match FLOOKUP guest_table f,FLOOKUP table f with
|Some(args,(p,sh)),Some ticks=>if ALL_DISTINCT(List.map fst args) then Some(segment_price p ticks) else None
|_,_=>None end.
Lemma routine_price_sound {F} table:@term_sound F table ->@normal_env F (routine_price table).
Proof.
intros Env f args p sh n Decl;unfold routine_price;rewrite Decl;destruct(FLOOKUP table f) as [ticks|] eqn:T;[|discriminate].
destruct(ALL_DISTINCT _) eqn:Ok;[|discriminate];intros [= <-];exact(tick_callee_work f args p sh ticks Decl Ok (Env _ _ T)).
Qed.
Definition validation_deps:=List.map strlit ["u256_from_word";"mul64x64";"u256_mul";"u256_is_zero";"u256_add";"u256_mul_full";"trap_with";"u256_lt";"udivmod";"u256_to_digits";"digits_len";"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";"u256_div";"taylor_exponential";"calculate_blob_gas_price";"u256_gt";"udiv";"calculate_excess_blob_gas";"check_gas_limit";"u256_sub";"calculate_base_fee_per_gas";"u256_eq";"memeq";"heap_mark";"alloc";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"heap_release";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"bit_length64";"u256_bit_length";"u256_byte_length";"u256_limb";"u256_to_be_min";"rlp_put_u256";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";"encode_header";"header_hash";"validate_header"].
Definition validation_prices:=fold_left add_with_ticks validation_deps entry_prices.
Definition validation_prices_sound {F}:@normal_env F (normal_lookup validation_prices):=
fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) validation_deps
(fun a b H _=>add_with_ticks_sound a b H) validation_deps entry_prices (fun b H=>H) entry_prices_sound.
Definition attempt_fixed_prices f:=match normal_lookup validation_prices f with
|Some fine=>match routine_price attempt_ticks f with Some fallback=>Some(N.min fine fallback)|None=>Some fine end
|None=>routine_price attempt_ticks f end.
Lemma attempt_fixed_sound {F}:@normal_env F attempt_fixed_prices.
Proof.
intros f args p sh n D;unfold attempt_fixed_prices;pose proof(@routine_price_sound F _ attempt_ticks_sound) as Env.
destruct(normal_lookup validation_prices f) as [a|] eqn:A;[|exact(Env _ _ _ _ _ D)].
destruct(routine_price _ f) as [b|] eqn:B;[|intros [= <-];exact(validation_prices_sound _ _ _ _ _ D A)].
intros [= <-] s r t k M E Good W;apply N.min_glb;[exact(validation_prices_sound _ _ _ _ _ D A s r t k M E Good W)|exact(Env _ _ _ _ _ D B s r t k M E Good W)].
Qed.
Import QaA4.




Import QJw.
Definition pending_price (si ph eb:N) f:=
if bool_decide(f=strlit "execute_block") then eb else
if bool_decide(f=strlit "payload_header") then ph else si.


Definition fixed_attempt_work:=358531296895923429249071799423985120077309291951829286287985426715806731383808634138.






Example attempt_decls:
FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)) /\
FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(function_body guestFn_payload_header,One)) /\
FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(function_body guestFn_execute_block,One)) /\
FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(versioned_program,One)).
Proof. vm_compute;repeat split. Qed.
Local Opaque guest_table attempt_fixed_prices fixed_attempt_work.
End QJU.

Module QcsL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qax Qae Qat Qagz Qnt Qau QGH QpF QaJM QaAC.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKn Qaj QZ QaI QaC QZk QaAe QZv.
Import Ast.
Import Parameters.
Import QaT Qaj9 QaBx QayQ.
Import QaCA QbQ QaI4 Qbbs QaNK QaB0 QeR Qax9 Q2V QaxL Qli Qaih Qa0 QfG.
Import QaEf Qhx QtE Qrz Qaw1.
Definition scoped_budget {F} (need:bool) p n := forall (s:state 64 F) r t,
mapped s -> (need=true -> guest_arenas s) -> evaluate(p,s)=(r,t) -> r<>Some TimeOut -> clock s<=n+clock t.
Definition arena_callee {F} f n := forall (args:list (panSem.v 64)) p ls sh,lookup_code guest_table f args=Some(p,(ls,sh)) ->
@scoped_budget F true p n.

Lemma ordinary_budget {F} need p n : @terminating_budget F p n -> @scoped_budget F need p n.
Proof. intros P s r t M _;apply P,M. Qed.
Lemma ordinary_callee {F} f n : @terminating_callee F f n -> @arena_callee F f n.
Proof. intros P args p ls sh L;apply ordinary_budget,(P _ _ _ _ L). Qed.
Lemma arena_lookup {F} f args p shape n :
FLOOKUP guest_table f=Some(args,(p,shape)) -> @scoped_budget F true p n -> @arena_callee F f n.
Proof. intros D B vs body ls sh L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-;exact B|discriminate L]. Qed.
Lemma scoped_decl {F} need key sh e p n : @scoped_budget F need p n -> @scoped_budget F need (Dec key sh e p) n.

Proof. intros P s r t M A E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval s e); [|injection E as <- <-; lia]. destruct (bool_decide _); [|injection E as <- <-; lia].
destruct (evaluate (p,_)) as [o u] eqn:L. injection E as <- <-. match type of L with evaluate (_,?entry) = _ => exact (P entry _ _ M A L good) end.
Qed.
Lemma scoped_seq {F} need p q m n :
@scoped_budget F true p m -> @scoped_budget F need q n ->
(need=true -> forall (s t:state 64 F),mapped s -> guest_arenas s -> evaluate(p,s)=(None,t) -> guest_arenas t) ->
@scoped_budget F true (Seq p q) (m+n).
Proof.
intros P Q Keep s r t M A E good;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[exit|] u] eqn:L.
- injection E as <- <-;specialize (P _ _ _ M A L good);lia.
- specialize (P _ _ _ M A L ltac:(discriminate));specialize (Q _ _ _ (mapped_preserved _ _ _ _ L M) (fun H=>Keep H s u M (A eq_refl) L) E good);lia.
Qed.
Lemma scoped_bind {F} need key shape f args tail m n :
@arena_callee F f m -> @scoped_budget F need tail n ->
(need=true -> @frame_call F f) -> @scoped_budget F true (DecCall key shape f args tail) (1+m+n).
Proof.
intros P Q Keep s r t M Arena E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M Arena A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct o as [res|]; [|injection E as <- <-; lia].
destruct res; try solve [injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
destruct (_ && _)%bool; [|injection E as <- <-; lia].
match type of E with context [evaluate (tail,?u')] => destruct (evaluate (tail,u')) as [ret st] eqn:B end.
injection E as <- <-.
assert (Pres:need=true -> guest_arenas u).
{ intro Needed;destruct (Arena eq_refl) as (hp & fp & sp & Ptr & Ord).
assert (Fr:framed s (set_locals ls (dec_clock s)) hp fp sp) by (split;[exact M|split;[exact Ord|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (Keep Needed _ _ _ _ L _ _ _ _ _ _ _ Fr A) as (_ & Ot & Pt & _);exists hp,fp,sp;auto. }
match type of B with evaluate(_,?entry)=_=>specialize (Q entry _ _ (mapped_preserved _ _ _ _ A M) Pres B good) end.
cbn [clock set_var set_locals] in *; lia.
Qed.
Lemma scoped_caught {F} dest tag slot handler f args m n :
@arena_callee F f m -> @terminating_budget F handler n ->
@scoped_budget F true (panLang.Call (Some(dest,Some(tag,(slot,handler)))) f args) (1+m+n).
Proof.
intros P H s r t M Arena E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M Arena A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct o as [res|]; [destruct res|]; try solve [injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
- destruct (negb _); [injection E as <- <-; lia|]. destruct dest as [[kind key]|]; [|injection E as <- <-; cbn [clock set_locals]; lia].
destruct (is_valid_value _ _ _ _); [destruct kind|]; injection E as <- <-; cbn [clock set_kvar set_var set_global upd_locals set_locals set_globals]; lia.
- destruct (bool_decide _); [|injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
destruct (FLOOKUP _ _) as [shape|]; [|injection E as <- <-; lia]. destruct (_ && _)%bool; [|injection E as <- <-; lia].
match type of E with context [evaluate (handler,?u')] => specialize (H u' _ _ (mapped_preserved _ _ _ _ A M) E good) end.
cbn [clock set_var set_locals upd_locals] in H; lia.
Qed.
End QcsL.

Module Qbxx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qax Qae Qat Qagz Qnt Qau QGH QpF QaJM QaAC.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKn Qaj QZ QaI QaC QZk QaAe QZv.
Import Ast.
Import Parameters.
Import QaT Qaj9 QaBx QayQ.
Import QaI4 Qbbs QaNK QaB0 QeR Qax9 Q2V QaxL Qli Qaih Qa0 QfG.
Import QcsL QaEf Qhx QtE Qrz Qaw1 Qag Qcc QgO QaI.
Definition ordered_init_prices := fold_left add_nested init_dependencies
(witness_steps |+ (strlit "_decode_witness_node_body",ordered_witness_ticks)).
Definition ordered_function_ticks f := match FLOOKUP ordered_init_prices f with Some n=>n | None=>0 end.

Lemma ordered_body_price {F} : @arena_callee F (strlit "_decode_witness_node_body") ordered_witness_ticks.
Proof.
apply (arena_lookup _ [(strlit "db",One);(strlit "p",One);(strlit "n",One)] (function_body guestFn__decode_witness_node_body) One);[vm_compute;reflexivity|].
intros s r t M A E Nt;destruct (A eq_refl) as (hp & fp & sp & P & O).
refine (declaration_entry_budget _ _ _ _ r t E Nt).
eapply after_declarations_mono;[|exact (ordered_witness_entry s hp fp sp M P O)].
intros u Scan res z Run Good.
change (evaluate(Seq witness_scan (panLang.Return (Var Local (strlit "result"))),u)=(res,z)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(witness_scan,u)) as [[exit|] v] eqn:Loop;[injection Run as <- <-;exact (Scan _ _ Loop Good)|].
pose proof (Scan _ _ Loop ltac:(discriminate)) as Price;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _);[destruct (_<=?_)|];injection Run as <- <-;exact Price.
Qed.
Lemma mark_framed {F} : @frame_call F (strlit "scratch_mark").
Proof. eapply frame_entry;[exact mark_lookup|];apply frame_read;apply (read_only_sound _ no_reads_sound);reflexivity. Qed.

Lemma allocate_world_state {F} (s t:state 64 F) :
mapped s -> guest_arenas s -> evaluate(panLang.Call (Some(Some(Global,strlit "ws"),None)) (strlit "alloc") [panLang.Const(n2w 40)],s)=(None,t) -> guest_arenas t.
Proof.
intros M (hp & fp & sp & Ptr & O) E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;match type of E with context[lookup_code ?tab ?fn ?args]=>destruct (lookup_code tab fn args) as [[pc [ls sh]]|] eqn:L end;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct (alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) Ptr O L B) as (-> & _ & P & Ord & _).
exists (heap_next hp (n2w 40)),fp,sp;split;[|exact Ord];unfold arena_pointers;cbn [set_kvar set_global set_globals set_locals globals];rewrite !FLOOKUP_UPDATE;exact P.
Qed.
Lemma store_arenas {F} a e (s t:state 64 F) : mapped s -> guest_arenas s ->
evaluate(panLang.Store a e,s)=(None,t) -> guest_arenas t.
Proof. intros _ (hp & fp & sp & P & O) E;destruct (store_keeps_bindings _ _ _ _ E) as [_ G];exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact P|exact O]. Qed.
Lemma guard_arenas {F} g yes (s t:state 64 F) :
(forall (a b:state 64 F),code a=guest_table -> evaluate(yes,a)<>(None,b)) ->
mapped s -> guest_arenas s -> evaluate(If g yes panLang.Skip,s)=(None,t) -> guest_arenas t.
Proof. intros No M A E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[w]| | ]|];try discriminate E.
destruct (negb _);[exfalso;exact (No s t (proj1 M) E)|rewrite evaluate_eqn in E;injection E as <-;exact A]. Qed.

Lemma same_arena_price {F} f m n : @arena_callee F f m -> m=n -> @arena_callee F f n.
Proof. intros B <-;exact B. Qed.
Ltac ordinary_witness_price :=
match goal with |- @terminating_budget ?F ?p ?n =>
let price := eval vm_compute in (nested_quote witness_steps p) in
lazymatch price with Some ?m => eapply (nested_quote_sound witness_steps (@witness_steps_sound F) p m);vm_compute;reflexivity end end.
Ltac ordinary_witness_call :=
match goal with |- @arena_callee ?F ?f ?n =>
let price := eval vm_compute in (FLOOKUP witness_steps f) in
lazymatch price with Some ?m => apply ordinary_callee;exact (witness_steps_sound f m ltac:(vm_compute;reflexivity)) end end.
Ltac keep_prefix :=
first [apply allocate_world_state|apply store_arenas|apply guard_arenas;intros a b C;
first [exact (fun E=>mpt_fail_cannot_finish a b _ None C E I)|apply ends_path_sound;reflexivity]].
Ltac wrapper_price inner :=
first [apply ordinary_budget;ordinary_witness_price
|eapply scoped_decl;wrapper_price inner
|eapply (scoped_caught _ _ _ _ _ _ _ _);[exact inner|ordinary_witness_price]
|eapply (scoped_bind false);[exact inner|apply ordinary_budget;ordinary_witness_price|intros Bad;discriminate Bad]
|eapply (scoped_bind true);[ordinary_witness_call|wrapper_price inner|intros _;first [apply mark_framed|apply memeq_frame|apply database_lookup_frame]]
|eapply (scoped_seq false);[wrapper_price inner|apply ordinary_budget;ordinary_witness_price|intros Bad;discriminate Bad]
|eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price|wrapper_price inner|intros _ s0 t0;keep_prefix]].
Ltac price_wrapper d params result inner :=
eapply same_arena_price;[apply (arena_lookup _ params (function_body d) result);[vm_compute;reflexivity|unfold function_body;cbn [d body];wrapper_price inner]|vm_compute;reflexivity].

Theorem ordered_mpt_price {F} : @arena_callee F (strlit "_decode_witness_node_mpt") (ordered_function_ticks (strlit "_decode_witness_node_mpt")).
Proof. price_wrapper guestFn__decode_witness_node_mpt [(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)] One (@ordered_body_price F). Qed.
Theorem ordered_node_price {F} : @arena_callee F (strlit "_decode_witness_node") (ordered_function_ticks (strlit "_decode_witness_node")).
Proof. price_wrapper guestFn__decode_witness_node [(strlit "db",One);(strlit "p",One);(strlit "n",One)] One (@ordered_mpt_price F). Qed.
Theorem ordered_trie_price {F} : @arena_callee F (strlit "decode_witness_to_mpt") (ordered_function_ticks (strlit "decode_witness_to_mpt")).
Proof.
eapply same_arena_price.
2: shelve.
apply (arena_lookup _ [(strlit "db",One);(strlit "root_hash",One)] (function_body guestFn_decode_witness_to_mpt) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_decode_witness_to_mpt body].
eapply (scoped_bind true);[ordinary_witness_call| |intros _;apply memeq_frame].
eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply (scoped_bind true);[ordinary_witness_call| |intros _;apply database_lookup_frame].
eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply (scoped_bind false).
- exact (@ordered_node_price F).
- apply ordinary_budget. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
Theorem ordered_state_init_price {F} : @arena_callee F (strlit "state_init") (ordered_function_ticks (strlit "state_init")).
Proof.
eapply same_arena_price.
2: shelve.
apply (arena_lookup _ [(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)] (function_body guestFn_state_init) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_state_init body].
do 4 (eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix]).
eapply (scoped_bind false).
- exact (@ordered_trie_price F).
- apply ordinary_budget. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
End Qbxx.

Module QE5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QrO QagA Q1m QalO QFo Qgy QtU.
Import QJ QW0 Qlx QaLP.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qhg QbT1 QN1 QaYO QN2 QG Qak QS9 Qo0.
Import Qxl QJU.
Import Qbxx Qax QcsL Qah4.
Import list.
Definition init_segment_work:=segment_price (function_body guestFn_state_init)
(ordered_function_ticks(strlit "state_init")).
Lemma reached_state_init_price {F} root (start:state 64 F):
(forall s,reached root start (function_body guestFn_state_init) s -> mapped s -> guest_arenas s) ->
reached_budget root start (function_body guestFn_state_init) init_segment_work.
Proof.
intros Layout s r t k R M E Nt W.
pose proof (proj1 attempt_decls) as D.
set(args:=[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)]).
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code guest_table(strlit "state_init") vs=Some(function_body guestFn_state_init,(FEMPTY |++ ZIP(List.map fst args,vs),One))).
{ unfold lookup_code;rewrite D;change [(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)] with args.
assert(Dist:ALL_DISTINCT(List.map fst args)=true) by reflexivity;rewrite Dist.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite B end;reflexivity. }
pose proof (@ordered_state_init_price F vs _ _ One L s r t M (fun _=>Layout s R M) E Nt) as T.
pose proof (source_segment_bound _ s k (proj1(guest_segment_lookup _ _ _ _ D)) (proj1 M) W) as B.
rewrite E in B;cbn [snd] in B;unfold init_segment_work,segment_price;lia.
Qed.
End QE5.

Module QPS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx QqZ QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkT QTs QaB.
Import Qgu Qrz.

Import QOp QcG QaF.
Import QaA4 Qhh Qa0.
Import string.
Import mlstring.
Import Ast.
Import QT QN.
Definition trie_row_parts:=match function_body guestFn_build_mpt_indexed with
DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq (While g b) _)))=>(g,b)
| _=>(Const(n2w 0),panLang.Skip) end.
Definition trie_row:=snd trie_row_parts.
Definition trie_index:=indexed_address (strlit "slice_arr") (strlit "i") 16.
Lemma trie_row_reads {F} (s t:state 64 F):mapped s ->evaluate(trie_row,s)=(None,t) ->
exists w,eval s trie_index=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(normal_bind _ _ _ _ _ s t E) as (vs & p & ls & sh & val & z & u & Args & Look & Run & Tail & _).
destruct(seq_done _ _ _ _ Tail) as (v & Call & _).
set(mid:=set_var (strlit "klen") val (set_locals (locals s) z)) in *.
rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
match type of Call with context[extra.OPT_MMAP _ ?es]=>destruct (extra.OPT_MMAP (eval mid) es) eqn:All;[|discriminate Call] end.
change (extra.OPT_MMAP (eval mid)
[Var Local(strlit "m");Var Global(strlit "mpt_key_scratch");Var Local(strlit "klen");
panLang.Load One trie_index;panLang.Load One (Op Add [Var Local(strlit "slice_arr");Panop Mul [Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)])]=Some l) in All.
destruct(eval mid (panLang.Load One trie_index)) as [loaded|] eqn:Read.
2:{ cbn [extra.OPT_MMAP] in All;rewrite Read in All;
destruct(eval mid (Var Local(strlit "m"))), (eval mid (Var Global(strlit "mpt_key_scratch"))),
(eval mid (Var Local(strlit "klen")));discriminate All. }
assert(Map:mapped mid) by (exact(mapped_preserved _ _ _ _ Run M)).
destruct(loaded_inside false trie_index mid loaded (proj2 Map) Read) as (w & A & Inside).
destruct(indexed_inputs mid (strlit "slice_arr") (strlit "i") 16 _ A) as (base & idx & B & I & Eq);injection Eq as ->.
exists(indexed_word base idx 16);split;[|exact Inside].
unfold trie_index;apply indexed_eval;unfold has_word,mid in *;cbn [set_var set_locals locals] in B,I;
rewrite FLOOKUP_UPDATE in B,I;exact B || exact I.
Qed.

Definition trie_trip_limit:=window_budget 16.
Import QJ.
Theorem trie_rows_budget {F} root (start:state 64 F) b:reached_budget root start trie_row b ->
let g:=fst trie_row_parts in let c:=statement_steps (While g trie_row) in
reached_budget root start (While g trie_row) (c+(c+b)*trie_trip_limit).
Proof.
intros Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+index_rank (strlit "slice_arr") (strlit "i") 16 1 st).
assert (Bound:h<=c+(c+b)*rank s).
{ eapply (ranked_fine_work statement_steps g trie_row (fun st k=>mapped st /\ reached root start (While g trie_row) st /\ k=rank st) b);
[|exact(conj M (conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u [Map [At ->]] G nz clk B nt.
assert(Row:reached root start trie_row (dec_clock st)) by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price (dec_clock st) res u j Row Map B nt)|].
destruct res as [exit|];[destruct exit|];try solve [unfold rank;lia].
- exfalso;exact(no_continue_checked trie_row eq_refl _ _ B).
- destruct(trie_row_reads (dec_clock st) u Map B) as (w & A & Inside).
destruct(indexed_inputs (dec_clock st) (strlit "slice_arr") (strlit "i") 16 _ A) as (p & i & P & I & Eq);injection Eq as ->.
pose proof(nested_stride_sound (strlit "slice_arr") trie_row 0 eq_refl (dec_clock st) p P) as Fixed.
pose proof(nested_stride_sound (strlit "i") trie_row 1 eq_refl (dec_clock st) i I) as Step.
rewrite B,(proj1 WORD_ADD_0) in Fixed;rewrite B in Step.
exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with (w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ 16 Fixed Step),indexed_addr_advance.
unfold trie_index,dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn [ValWord].
apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact Inside]. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,index_rank,trie_trip_limit,window_budget;destruct (eval s _) as [[[w]|fs|nm fs]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Example trie_window_checked:trie_trip_limit=1944059872.
Proof. vm_compute;reflexivity. Qed.
End QPS.

Module QKQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Definition trie_helpers:=add_with_ticks validation_prices (strlit "mpt_new").
Definition trie_fixed f:=normal_lookup trie_helpers f.
Definition trie_prices_at (update digest:N) f:=
if bool_decide(f=strlit "mpt_set") then Some update else
if bool_decide(f=strlit "mpt_root") then Some digest else trie_fixed f.
Definition trie_extra row (g:exp 64)(body:prog 64):=Some((statement_steps(While g body)+row)*trie_trip_limit).


Definition trie_fine_work update digest:=7776239615+1944059872*(350488137400481480873+update)+digest.
Ltac reduce_trie_calls update digest:=
change (trie_prices_at update digest (strlit "heap_mark")) with (Some 2);
change (trie_prices_at update digest (strlit "heap_release")) with (Some 5);
change (trie_prices_at update digest (strlit "rlp_encode_word")) with (Some 350488137400481480848);
change (trie_prices_at update digest (strlit "mpt_new")) with (Some 100);
change (trie_prices_at update digest (strlit "mpt_set")) with (Some update);
change (trie_prices_at update digest (strlit "mpt_root")) with (Some digest).




Lemma trie_fixed_sound {F}:@normal_env F trie_fixed.
Proof. exact(add_with_ticks_sound validation_prices (strlit "mpt_new") (@validation_prices_sound F)). Qed.
Local Opaque trie_fixed.
Lemma trie_reached_prices {F} root (start:state 64 F) update digest:
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_env root start (trie_prices_at update digest).
Proof.
intros U R f ps p sh n D;unfold trie_prices_at.
destruct(bool_decide(f=strlit "mpt_set")) eqn:C.
{ apply bool_decide_spec in C;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_mpt_set,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact U. }
destruct(bool_decide(f=strlit "mpt_root")) eqn:C2.
{ apply bool_decide_spec in C2;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact R. }
intros Q;apply everywhere_reached;exact(@trie_fixed_sound F f ps p sh n D Q).
Qed.
End QKQ.

Module QalP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QJw.
Section OpenLoops.
Variable symbolic:exp 64->prog 64->option open_cost.
Fixpoint symbolic_loop_quote (env:mlstring->option open_cost) (p:prog 64):option open_cost:=
prefix_open (statement_steps p) (match p with
|Dec _ _ _ q=>symbolic_loop_quote env q
|Seq a b=>sum_open (symbolic_loop_quote env a)(symbolic_loop_quote env b)
|If _ a b=>join_open max_static (symbolic_loop_quote env a)(symbolic_loop_quote env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q)))) f _=>sum_open (env f)(symbolic_loop_quote env q)
|panLang.Call _ f _=>env f
|While g b=>symbolic g b
|_=>Some(static_cost 0) end).
Theorem symbolic_loop_correct loops prices env callee:(forall g b,quoted_by prices (symbolic g b)(loops g b)) ->(forall f,quoted_by prices (env f)(callee f)) ->
forall p,quoted_by prices (symbolic_loop_quote env p)(normal_quote_using loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;apply prefix_quoted;try solve[exact(static_quoted prices (Some 0))|apply Loops|apply IH|apply sum_quoted;apply IH|apply max_quoted;apply IH|apply sum_quoted;[apply Calls|apply IH]].
destruct o as [[dst [[tag [key h]]|]]|];try apply Calls;apply sum_quoted;[apply Calls|apply IH].
Qed.

End OpenLoops.
Definition open_loop_quote (loops:exp 64->prog 64->option N):=
symbolic_loop_quote (fun g b=>option_map static_cost (loops g b)).
Lemma open_loop_correct loops prices env callee:(forall f,quoted_by prices (env f)(callee f)) ->
forall p,quoted_by prices (open_loop_quote loops env p)(normal_quote_using loops callee p).
Proof. apply symbolic_loop_correct;intros;apply static_quoted. Qed.
End QalP.

Module QzH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QKQ QvQ Qrz QbV.
Definition payload_deps:=List.map strlit ["rlp_bytes_encoded_len";"rlp_word_encoded_len";"withdrawal_rlp_len";"block_rlp_length";"rlp_finish_list";"encode_withdrawal_rlp";"encode_execution_requests";"sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish";"sha256";"compute_requests_hash"].
Definition payload_tick_table:=fold_left add_nested payload_deps (header_costs |+ (strlit "sha256",sha_ticks)).
Definition payload_fixed:=routine_price payload_tick_table.
Definition header_env (trie:N) f:=if bool_decide(f=strlit "build_mpt_indexed") then Some trie else payload_fixed f.
Import QalP QJw.
Definition withdrawal_loop:=counted_loop_extra payload_fixed 1.
Definition header_fine_calc trie:=normal_quote_using withdrawal_loop (header_env trie) (function_body guestFn_payload_header).
Definition symbolic_header_price f:=if bool_decide(f=strlit "build_mpt_indexed") then Some(0,[f])
else option_map static_cost (payload_fixed f).
Definition header_fixed_work:=27726207308597639136739510229484723174299859.
Example header_structure:open_loop_quote withdrawal_loop symbolic_header_price (function_body guestFn_payload_header)=Some(header_fixed_work,[strlit "build_mpt_indexed";strlit "build_mpt_indexed"]).
Proof. vm_compute;reflexivity. Qed.
Lemma header_reflects trie:header_fine_calc trie=Some(header_fixed_work+2*trie).
Proof.
assert(C:forall f,quoted_by (fun _=>trie) (symbolic_header_price f) (header_env trie f)).
{ intros f;unfold symbolic_header_price,header_env;destruct(bool_decide _);[|apply static_quoted].
intros t [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
pose proof(open_loop_correct _ _ _ _ C _ _ header_structure) as H;unfold header_fine_calc;rewrite H;f_equal;
change (header_fixed_work+(trie+(trie+0))=header_fixed_work+2*trie);lia.
Qed.
Lemma payload_fixed_sound {F}:@normal_env F payload_fixed.
Proof.
apply routine_price_sound;apply(fold_property add_nested (@term_sound F) (@add_nested_sound F)).
apply put_term;[apply header_costs_sound|exact sha_budget].
Qed.
Lemma withdrawal_checks {F} p:@loop_obligations withdrawal_loop F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [loop_obligations];try exact I;try solve [split;apply IH|apply IH].
- intros extra Q;unfold withdrawal_loop in Q;cbn [counted_loop_extra] in Q.
destruct(normal_quote_using _ payload_fixed p) as [n|] eqn:B;[|discriminate].
exact(terminating_iteration_price _ _ _ _ Q (normal_quote_using_sound _ _ (@payload_fixed_sound F) _ _ (default_loops p) B)).
- destruct o as [[dst [[tag [v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque payload_fixed.
End QzH.

Module QwY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qbs QWx QJ QcG QdG QaF QaO QgT QN QT QQ QbB Qao Qcy.
Open Scope N_scope.
Definition row_fees (processing:N) f:=if bool_decide(f=strlit "process_transaction") then Some processing
else if bool_decide(f=strlit "decode_transaction") then Some mapped_decoder_price else None.
Lemma row_quote processing:normal_quote (row_fees processing) tx_iteration=Some(26+mapped_decoder_price+processing).
Proof.
change (Some (14+(mapped_decoder_price+(1+(1+(1+((3+processing)+(1+(1+4))))))))=Some(26+mapped_decoder_price+processing));f_equal;lia.
Qed.
Lemma priced_row {F} root (start:state 64 F) processing:
reached_budget root start tx_body processing -> reached_budget root start tx_iteration (26+mapped_decoder_price+processing).
Proof.
intro P;refine(reached_quote_sound root start _ _ _ _ _ (default_loops _) (row_quote processing)).
intros f ps p sh n D;unfold row_fees;destruct(bool_decide(f=strlit "process_transaction")) eqn:C.
{ apply bool_decide_spec in C;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact P. }
destruct(bool_decide(f=strlit "decode_transaction")) eqn:C2;[|discriminate].
apply bool_decide_spec in C2;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_transaction,One))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;apply everywhere_reached,mapped_decoder_budget.
Qed.
Import Qhh.
Section LoopCredit.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable credit:state 64 F->N.

 


Definition row_fixed:=30+mapped_decoder_price.





End LoopCredit.
Import GasLimit.
Section FundedLoop.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variables (available credit:state 64 F->N).






End FundedLoop.
End QwY.

Module QGQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QKQ QvQ Qrz QbV.
Import QzH QalP QJw QwY.
Definition block_deps:=List.map strlit ["lst_new";"htab_new";"bal_init";"state_fresh_tx";"track_ancestor_access";"add_to_bloom";"logs_bloom";"validate_block_access_list_gas_limit";"max"].
Definition block_prices:=fold_left add_with_ticks block_deps validation_prices.
Definition outside_price f:=match normal_lookup block_prices f with Some n=>Some n|None=>payload_fixed f end.
Import Qb3.
Definition block_calls:=List.map strlit ["process_unchecked_system_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition loop_name:=strlit "$transaction_loop".
Definition block_sites:=List.map strlit ["process_unchecked_system_transaction";"process_unchecked_system_transaction";"$transaction_loop";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition block_fixed:=370039900350725829049161433898367866962774903232904086765344000339461.
Definition outside_symbol f:=if existsb (fun k=>bool_decide(f=k)) block_calls then Some(0,[f]) else option_map static_cost(outside_price f).
Definition outside_env (cost:mlstring->N) f:=if existsb (fun k=>bool_decide(f=k)) block_calls then Some(cost f) else outside_price f.
Definition block_work_quote cost:=normal_quote_using (fun _ _=>Some(cost loop_name)) (outside_env cost) block_body.
Definition block_work_total cost:=open_value cost (block_fixed,block_sites).
Lemma block_structure:symbolic_loop_quote (fun _ _=>Some(0,[loop_name])) outside_symbol block_body=Some(block_fixed,block_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma named_quote cost f:quoted_by cost (Some(0,[f])) (Some(cost f)).
Proof. intros t [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity. Qed.
Theorem block_calculation cost:block_work_quote cost=Some(block_work_total cost).
Proof.
refine(symbolic_loop_correct _ _ _ _ _ _ _ _ _ block_structure).
- intros;apply named_quote.
- intro f;unfold outside_symbol,outside_env;destruct(existsb _ _);[apply named_quote|apply static_quoted].
Qed.
Lemma outside_price_sound {F}:@normal_env F outside_price.
Proof.
assert(Env:@normal_env F (normal_lookup block_prices)).
{ exact(fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) block_deps
(fun a b H _=>add_with_ticks_sound a b H) block_deps validation_prices (fun b H=>H) validation_prices_sound). }
intros f args p sh n D;unfold outside_price;destruct(normal_lookup block_prices f) eqn:P;[intros [= <-];exact(Env _ _ _ _ _ D P)|exact(payload_fixed_sound _ _ _ _ _ D)].
Qed.
Local Opaque outside_price.
Definition block_callees {F} root (start:state 64 F) cost:=forall f args p sh,List.In f block_calls ->
FLOOKUP guest_table f=Some(args,(p,sh)) ->reached_budget root start p (cost f).
Theorem reached_block_work {F} root (start:state 64 F) cost:
block_callees root start cost -> reached_budget root start tx_loop (4+cost loop_name) ->
reached_budget root start block_body (block_work_total cost).
Proof.
intros Calls Loop;refine(reached_quote_with_loops root start (fun _ _=>Some(cost loop_name)) (outside_env cost) _ block_body _ _ (block_calculation cost)).
- intros f ps p sh n D;unfold outside_env;destruct(existsb (fun k=>bool_decide(f=k)) block_calls) eqn:H.
+ intros [= <-];apply existsb_exists in H as (k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply everywhere_reached;exact(outside_price_sound _ _ _ _ _ D Q).
- unfold block_body,function_body;cbn [guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply (f_equal (fun o:option N=>match o with Some n=>n|None=>0 end)) in H;cbn beta iota in H;subst extra;exact Loop.
Qed.
End QGQ.

Module QEJ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qao Qcy QaL QaT Qgb QU QJ QT QlF Qfn Qda.
Open Scope N_scope.
Definition intrinsic_body:=function_body guestFn_calculate_intrinsic_cost.
Definition base_suffix:=match declaration_named (strlit "base_regular_gas") intrinsic_body with
|Some p=>p|None=>Skip end.


Lemma intrinsic_base_return {F} (s t:state 64 F) ret recipient tokens:
has_word s (strlit "recipient_regular_gas") recipient ->
has_word s (strlit "total_floor_tokens") tokens ->
evaluate(base_suffix,s)=(Some(panSem.Return ret),t) ->
exists regular,ret=panSem.RStruct [regular;ValWord(n2w 0);
ValWord(tokens*n2w 16+(n2w 12000+recipient))%w].
Proof.
intros Recipient Tokens Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (base & u & B & Rest & _).
cbn [eval extra.OPT_MMAP] in B;rewrite Recipient in B.
change (Some(ValWord(n2w 12000+(recipient+n2w 0))%w)=Some base) in B.
rewrite (proj1 WORD_ADD_0) in B;injection B as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (regular & v & _ & Rest' & _).
destruct(returned_decl _ _ _ _ _ _ _ Rest') as (floor & z & Fl & Done & _).
cbn [eval extra.OPT_MMAP locals set_var set_locals] in Fl;rewrite !FLOOKUP_UPDATE in Fl;rewrite Tokens in Fl.
change (Some(ValWord((tokens*n2w 16)+((n2w 12000+recipient)+n2w 0))%w)=Some floor) in Fl.
rewrite (proj1 WORD_ADD_0) in Fl;injection Fl as <-.
apply returned_expression in Done;cbn [eval extra.OPT_MMAP set_var set_locals locals] in Done;rewrite !FLOOKUP_UPDATE in Done.
exists regular;injection Done as <-;reflexivity.
Qed.





 
End QEJ.

Module QtO.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QEJ Qgb Qao Qcy QaL Qa5 QJ Qaa QT QN Qda Qcp.
Open Scope N_scope.
Definition validate_body:=function_body guestFn_validate_transaction.
Definition validate_tail:=match validate_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition return_mark (p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Example validated_return:prefix_target return_mark [strlit "ic"] validate_tail=Some(panLang.Return(loc "ic")).
Proof. reflexivity. Qed.






Import QZR Qb7r QZQ QaT Qat QU QgZ.
Import extra.
Import QY.
End QtO.

Module QHX.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qo0 QG QT QQ Qax QJ QS9 Qxl QE5 QzH QKQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QGQ QwY Qb3 QEJ QtO QWx QJw QN.
Definition funded_site_prices (update digest cap:N) (other:mlstring->N) f:=
if bool_decide(f=loop_name) then row_fixed*16667+cap
else if bool_decide(f=strlit "build_mpt_indexed") then trie_fine_work update digest else other f.
End QHX.

Module QrV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QKQ QvQ Qrz QbV.
Import QzH QalP QJw QwY.
Import Qaot.
Definition system_helpers:=List.map strlit ["htab_new";"state_fresh_tx";"te_new";"msg_new";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"scratch_release";"frame_mem_release"].
Definition system_table:=fold_left add_with_ticks system_helpers Qaot.access_leaf_table.
Definition system_lookup:=normal_lookup system_table.
Definition request_extra:=counted_loop_extra system_lookup 2.
Definition named_system (allowed:list mlstring) f:=if existsb(fun k=>bool_decide(f=k)) allowed then Some(0,[f])
else option_map static_cost(system_lookup f).
Definition priced_system (allowed:list mlstring) cost f:=if existsb(fun k=>bool_decide(f=k)) allowed then Some(cost f) else system_lookup f.
Definition request_shape allowed fn:=open_loop_quote request_extra (named_system allowed) (function_body fn).
Definition raw_sites:=List.map strlit ["process_message_call";"incorporate_tx_into_block"].
Definition check_sites:=[strlit "process_unchecked_system_transaction"].
Definition general_sites:=[strlit "process_checked_system_transaction"].
Definition raw_fixed:=4971464577897956904325267353802505861108327783672033485668820.
Definition check_fixed:=4971464577897956904325267353802505861108327783663026656286374.
Definition general_fixed:=1242866154889606434550655056883688600822341367964948145268068.
Lemma raw_quote:request_shape raw_sites guestFn_process_unchecked_system_transaction=Some(raw_fixed,raw_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma checked_quote:request_shape check_sites guestFn_process_checked_system_transaction=Some(check_fixed,check_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma general_quote:request_shape general_sites guestFn_process_general_purpose_requests=
Some(general_fixed,List.repeat (strlit "process_checked_system_transaction") 4).
Proof. vm_compute;reflexivity. Qed.
Lemma system_lookup_sound {F}:@normal_env F system_lookup.
Proof.
exact(fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) system_helpers
(fun a b H _=>add_with_ticks_sound a b H) system_helpers Qaot.access_leaf_table (fun b H=>H) Qaot.access_leaf_table_sound).
Qed.
Lemma request_checks {F} p:@loop_obligations request_extra F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- intros extra Q;unfold request_extra in Q;cbn [counted_loop_extra] in Q.
destruct(normal_quote_using _ system_lookup p) as [n|] eqn:B;[|discriminate].
exact(terminating_iteration_price _ _ _ _ Q (counted_quote_sound _ 1 system_lookup_sound _ _ B)).
- destruct o as [[dst [[tag [v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque system_lookup.
Definition system_callees {F} root (start:state 64 F) allowed cost:=forall f args p sh,
List.In f allowed ->FLOOKUP guest_table f=Some(args,(p,sh)) ->reached_budget root start p (cost f).
Theorem priced_system_work {F} root (start:state 64 F) allowed cost fn profile:
system_callees root start allowed cost -> request_shape allowed fn=Some profile ->
reached_budget root start (function_body fn) (open_value cost profile).
Proof.
intros Calls Q;refine(reached_quote_sound root start request_extra (priced_system allowed cost) _ _ _ (request_checks _) _).
- intros f args p sh n D;unfold priced_system;destruct(existsb _ allowed) eqn:E.
+ intros [= <-];apply existsb_exists in E as (k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro V;apply everywhere_reached;exact(system_lookup_sound _ _ _ _ _ D V).
- refine(open_loop_correct _ _ _ _ _ _ _ Q);intro f;unfold named_system,priced_system.
destruct(existsb _ allowed);[|apply static_quoted].
intros x [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity.
Qed.
Definition raw_work message merge:=raw_fixed+message+merge.
Definition checked_work message merge:=check_fixed+raw_work message merge.
Definition general_work message merge:=general_fixed+4*checked_work message merge.
Ltac use_decl D fn body args result H:=
let L:=fresh in assert(L:FLOOKUP guest_table (strlit fn)=Some(args,(function_body body,result))) by(vm_compute;reflexivity);
rewrite L in D;injection D as _ <- _;exact H.
Lemma raw_system_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_message_call) message ->
reached_budget root start (function_body guestFn_incorporate_tx_into_block) merge ->
reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_work message merge).
Proof.
intros M B;set(cost:=fun f=>if bool_decide(f=strlit "process_message_call") then message else merge).
assert(Env:system_callees root start raw_sites cost).
{ intros f ps p sh Mem D;change (strlit "process_message_call"=f \/strlit "incorporate_tx_into_block"=f \/ False) in Mem.
destruct Mem as [<-|[<-|[]]].
- change (reached_budget root start p message);use_decl D "process_message_call" guestFn_process_message_call [(strlit "msg",One)] One M.
- change (reached_budget root start p merge);use_decl D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block (@nil (mlstring*shape)) One B. }
pose proof(priced_system_work _ _ _ _ _ _ Env raw_quote) as W.
change (reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_fixed+(message+(merge+0)))) in W.
unfold raw_work;replace(raw_fixed+message+merge) with (raw_fixed+(message+(merge+0))) by lia;exact W.
Qed.
Lemma checked_system_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_work message merge) ->
reached_budget root start (function_body guestFn_process_checked_system_transaction) (checked_work message merge).
Proof.
intro U;set(cost:=fun _:mlstring=>raw_work message merge).
assert(Env:system_callees root start check_sites cost).
{ intros f ps p sh [<-|[]] D;use_decl D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction
[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)] One U. }
pose proof(priced_system_work _ _ _ _ _ _ Env checked_quote) as W.
change (reached_budget root start (function_body guestFn_process_checked_system_transaction) (check_fixed+(raw_work message merge+0))) in W.
rewrite N.add_0_r in W;exact W.
Qed.
Theorem general_request_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_message_call) message ->
reached_budget root start (function_body guestFn_incorporate_tx_into_block) merge ->
reached_budget root start (function_body guestFn_process_general_purpose_requests) (general_work message merge).
Proof.
intros M B;pose proof(checked_system_work _ _ _ _ (raw_system_work _ _ _ _ M B)) as C.
set(cost:=fun _:mlstring=>checked_work message merge).
assert(Env:system_callees root start general_sites cost).
{ intros f ps p sh [<-|[]] D;use_decl D "process_checked_system_transaction" guestFn_process_checked_system_transaction [(strlit "target",One)] One C. }
pose proof(priced_system_work _ _ _ _ _ _ Env general_quote) as W.
set(v:=checked_work message merge) in *.
change (reached_budget root start (function_body guestFn_process_general_purpose_requests) (general_fixed+(v+(v+(v+(v+0)))))) in W.
unfold general_work;fold v;replace(general_fixed+4*v) with (general_fixed+(v+(v+(v+(v+0))))) by lia;exact W.
Qed.
End QrV.

Module Qayb.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbO Qpo QhS QaF QaO QgT QU QT QN Qau Qaq.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qak4 QbE8 Qaaf Qaeq QaL Qbu QQ.





Definition call_event_rate:=(access_prefix_cap-1+83+4+48+99)/100.



 
End Qayb.

Module Qfs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa8 QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.

Import QaU QHa Qcs.
Import Qac QbQ.
Import Qc5 QLm Qa0.
Import Qbf QfG QbB.
Import QbM Qe6 QbeY.
Definition cleanup_step {F} (s t:state 64 F) k:=
exists mid u j,evaluate(frame_step_select,before_selection s)=(None,mid) /\ has_word mid (strlit "done")(n2w 1) /\ state_frame mid=state_frame s /\
evaluate(frame_finish_select,mid)=(None,u) /\ source_work statement_steps frame_finish_select mid=Some j /\
state_frame t=state_frame u /\ (k=12+j \/ k=19+j \/ k=31+j).
Lemma frame_stopped_transfer {F} (s t:state 64 F):
state_frame t=state_frame s -> frame_stopped s -> frame_stopped t.
Proof.
intros Same Mark;change (frame_stopped (state_frame t));rewrite Same;exact Mark.
Qed.
Theorem stopped_iteration_work {F} (s t:state 64 F) k:
frame_stopped s -> evaluate(frame_iteration,s)=(None,t) -> source_work statement_steps frame_iteration s=Some k ->
exists mid u j,evaluate(frame_step_select,before_selection s)=(None,mid) /\ has_word mid (strlit "done")(n2w 1) /\ state_frame mid=state_frame s /\
evaluate(frame_finish_select,mid)=(None,u) /\ source_work statement_steps frame_finish_select mid=Some j /\
state_frame t=state_frame u /\ k=12+j.
Proof.
intros Stop E W;destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & u & n & [= <-] & Body & N & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body N) as (mid & j & h & Sel & J & Fin & H & ->).
destruct (stopped_frame_select (before_selection s) mid j Stop Sel J) as (-> & ->).
exists (set_var(strlit "done")(ValWord(n2w 1))(before_selection s)),u,h.
split;[exact Sel|];split;[apply bind_same|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|change (k=2+(1+9+h)) in K;lia]]]]].
Qed.
Theorem iteration_dispatch_work {F} (s t:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) -> source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/
exists pc (b:word 8) z j,let at_call:=frame_call_state (before_selection s) pc in let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc /\ eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
source_work statement_steps dispatcher entry=Some j /\
((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ state_frame t=state_frame z /\ k=44+j) \/
(exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
frame_stopped t /\ h<=95 /\ k=44+j+h)).
Proof.
intros C E W;destruct (frame_iteration_split _ _ _ C E W) as [Done|(pc & u & b & n & Pc & Byte & Call & N & End & ->)];[left;exact Done|right].
set (at_call:=frame_call_state (before_selection s) pc) in *.
destruct(frame_call_execution at_call u _ n C Byte Call N) as (z & j & J & [(rv & Run & -> & ->)|(exn & h & Run & Handler & H & ->)]).
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|left;exists rv;split;[exact Run|split;[exact End|lia]]]]].
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|right;exists exn,h;split;[exact Run|]]]].
assert (Cz:code z=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set (caught:=st) in * end.
split;[apply (frame_stopped_transfer u t End);exact(frame_error_call_stops caught u Cz Handler)|].
split;[exact(QG1.guest_quote_sound statement_steps 3 _ _ frame_handler_quote caught h Cz H)|lia].
Qed.
End Qfs.

Module Qec.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa8 QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.

Import QaU QHa Qcs.
Import Qac QbQ.
Import Qc5 QLm Qa0.
Import Qbf QfG QbB.
Import QbM Qe6 QbeY.
Import Qfs.
Inductive frame_event:Type:=
| frame_cleanup (work:N)
| opcode_returned (op:word 8) (dispatch:N)
| opcode_failed (op:word 8) (dispatch handler:N).
Definition event_work e:=match e with
|frame_cleanup j=>4+j | opcode_returned _ j=>48+j |opcode_failed _ j h=>48+j+h end.
Fixpoint events_work es:=match es with []=>0 | e::tl=>event_work e+events_work tl end.




Definition event_step {F} (s t:state 64 F) e:Prop:=match e with
| frame_cleanup j=>cleanup_step s t j
| opcode_returned b j=>exists pc z rv,let at_call:=frame_call_state (before_selection s) pc in
let entry:=dispatch_entry at_call (w2w b) in eval s (gas_load(strlit "ev")0)=Some pc /\
eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\ source_work statement_steps dispatcher entry=Some j /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ state_frame t=state_frame z
| opcode_failed b j h=>exists pc z exn,let at_call:=frame_call_state (before_selection s) pc in
let entry:=dispatch_entry at_call (w2w b) in eval s (gas_load(strlit "ev")0)=Some pc /\
eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\ source_work statement_steps dispatcher entry=Some j /\
evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ frame_stopped t /\ h<=95
end.
Inductive frame_events {F}:state 64 F->state 64 F->list frame_event->Prop:=
| events_end s:eval s frame_guard=Some(ValWord(n2w 0)) -> frame_events s s []
| events_next s u t e es:enters_loop frame_guard s=true -> event_step (dec_clock s) u e ->
evaluate(frame_iteration,dec_clock s)=(None,u) ->
(exists j,source_work statement_steps frame_iteration (dec_clock s)=Some j /\ 4+j=event_work e) ->
frame_events u t es -> frame_events s t (e::es).
Lemma frame_iteration_event {F} (s t:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) -> source_work statement_steps frame_iteration s=Some k ->
exists e,event_step s t e /\ 4+k=event_work e /\ (frame_stopped s -> exists j,e=frame_cleanup j).
Proof.
intros C E W;destruct (classical_dec(frame_stopped s)) as [Stop|Live].
- destruct (stopped_iteration_work _ _ _ Stop E W) as (mid & u & j & Select & D & Same & End & J & Final & K).
exists (frame_cleanup k);split;[exists mid,u,j;repeat split;try assumption;auto|split;[reflexivity|eauto]].
- destruct (iteration_dispatch_work _ _ _ C E W) as [Cleanup|(pc & b & z & j & Pc & Byte & J & [(rv & Run & Final & ->)|(exn & h & Run & Stop & H & ->)])].
+ exists (frame_cleanup k);split;[exact Cleanup|split;[reflexivity|eauto]].
+ exists (opcode_returned b j);split;[exists pc,z,rv;auto|split;[cbn [event_work];lia|contradiction]].
+ exists (opcode_failed b j h);split;[exists pc,z,exn;auto 8|split;[cbn [event_work];lia|contradiction]].
Qed.
End Qec.

Module QbJI.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qayb Qaaf Qak4 Qaeq Qec Qbf Qc5 QaU Qfs QbM QQ QaF QaO QT Qaj QbO Qpo QU Qac Qbu QaL.
Open Scope N_scope.

Definition access_opcode (b:word 8):=(w2n b=?244) || (w2n b=?250).
Definition priced_event e:=match e with opcode_returned b _=>access_opcode b | _=>false end.





 
Inductive access_row {F} (s t:state 64 F) : frame_event -> N -> N -> N -> Prop :=
| other_access_row e : priced_event e=false -> event_step s t e -> access_row s t e 0 0 (event_work e)
| paid_access_row b j pc z rv f paid next inner before after fee prefix remainder (suffix:state 64 F) :
access_opcode b=true ->
let at_call:=frame_call_state (before_selection s) pc in let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc -> eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) ->
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) -> state_frame t=state_frame z ->
source_work statement_steps dispatcher entry=Some j ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
access_debit (function_body f) (set_locals FEMPTY (dec_clock entry)) paid next inner before after fee ->
caller_path after_fee_mark (after_access(function_body f)) suffix (function_body f) (set_locals FEMPTY (dec_clock entry)) ->
source_work statement_steps (after_access(function_body f)) suffix=Some remainder ->
48+j=prefix+remainder -> prefix<=call_event_rate*w2n fee ->
access_row s t (opcode_returned b j) (w2n fee) prefix remainder.



Inductive access_trace {F}:state 64 F -> state 64 F -> list frame_event -> list N -> list N -> list N -> Prop :=
| access_end s:access_trace s s [] [] [] []
| access_next s u t e es fee prefix rest fees prefixes rests:
access_row (dec_clock s) u e fee prefix rest -> evaluate(frame_iteration,dec_clock s)=(None,u) ->
access_trace u t es fees prefixes rests -> access_trace s t (e::es) (fee::fees) (prefix::prefixes) (rest::rests).
End QbJI.

Module Qrr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import QaL QJ Qgb Qaj QY QaC Qhz QaI Qa6 Qfn QT QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition depth_cut (p:prog 64):=match p with Seq (If _ _ _) _=>true|_=>false end.
Definition depth_keys:=List.map strlit ["gas";"reservoir"].
Definition depth_target:=match prefix_target depth_cut depth_keys (function_body guestFn_generic_call) with
| Some p=>p | None=>panLang.Skip end.
Definition refund_slot off key:=panLang.Store (gas_addr(strlit "ev")off)
(Op Add [gas_load(strlit "ev")off; Var Local(strlit key)]).
Definition depth_parts:=match depth_target with Seq (If g (Seq _ (Seq _ tail)) panLang.Skip) q=>(g,tail,q)
| _=>(panLang.Const(n2w 0),panLang.Skip,panLang.Skip) end.
Definition depth_refund tail:=Seq (refund_slot 64 "gas") (Seq (refund_slot 72 "reservoir") tail).



Definition literal_one (e:exp 64):=match e with panLang.Const w=>bool_decide(w=n2w 1)|_=>false end.
Lemma launch_returns_one {F} (s t:state 64 F) v :
evaluate(snd depth_parts,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
apply (all_returns_sound literal_one (fun v=>v=ValWord(n2w 1))).
- intros e T st x E;destruct e;try discriminate T;apply bool_decide_spec in T;subst;injection E;auto.
- reflexivity.
Qed.




Lemma refund_effect {F} (s t:state 64 F) off key :
evaluate(refund_slot off key,s)=(None,t) ->
exists ev a b,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ has_word s (strlit key) b /\
gas_cell s ev off=panSem.Word a /\ gas_cell t ev off=panSem.Word(a+b)%w /\
(forall x,x<>(ev+n2w off)%w -> memory t x=memory s x).
Proof.
intro E;destruct(stored_value _ _ _ _ E) as (v & V).
destruct(addition_inputs _ _ _ _ V) as (a & b & A & B & ->).
destruct(FLOOKUP(globals s)(strlit "ev")) as [[[ev]|fs|tag fs]|] eqn:P;
try solve [unfold gas_load,gas_addr in A;cbn [eval extra.OPT_MMAP] in A;rewrite P in A;discriminate].
exists ev,a,b;split;[reflexivity|split;[exact B|]].
pose proof(gas_address_eval s _ ev off P) as Addr.
split;[exact(read_cell_word _ _ _ _ Addr A)|exact(proj2(stored_word _ _ _ _ _ _ Addr V E))].
Qed.

 
End Qrr.

Module QrD.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qrr Qbu QaL QaF QaO QgT QT QJ QQ QgF QdG QrL QJA.
Open Scope N_scope.


Definition reject_branch:=depth_refund(snd(fst depth_parts)).


Import Qa5 Qbs.


Local Opaque statement_steps evaluate source_work function_body.
End QrD.

Module QmM.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QrD Qak4 QaaR Qaeq Qaaf Qbu QT QaL QaF QaO QgT QQ QgF QdG QrL QJA.
Open Scope N_scope.
Definition started_mark (p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_call")|_=>false end.
Definition started_prefix p:=before_mark started_mark p.
Definition started_parts p:=match prefix_target started_mark [] p with Some(DecCall _ _ _ args q)=>(args,q)|_=>([],Skip) end.
Import extra.
Import finite_map.
Import QJ Qa5 Qbs.
Definition started_site p:=let '(args,q):=started_parts p in DecCall(strlit "started") One (strlit "generic_call") args q.




Definition before_generic_cap:=9942929155795913808849599892253760723394554302685421378526551.





Local Opaque evaluate source_work.
End QmM.

Module Q5Z.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QrD Qak4 QaaR Qaeq Qaaf Qbu QT QaL QaF QaO QgT QQ QgF QdG QrL QJA.
Open Scope N_scope.
Import finite_map.
Import QN QmM QJ Qa5 Qbs.
Local Opaque evaluate source_work guest_table function_body.
Lemma generic_body_lookup (vs:list(panSem.v 64)) b ls rt :
lookup_code guest_table (strlit "generic_call") vs=Some(b,(ls,rt)) -> b=function_body guestFn_generic_call.
Proof.
unfold lookup_code.
assert(D:exists ps,FLOOKUP guest_table (strlit "generic_call")=Some(ps,(function_body guestFn_generic_call,One))).
{ eexists;vm_compute;reflexivity. }
destruct D as (ps & D);rewrite D;destruct (_ && _)%bool;[congruence|discriminate].
Qed.

Definition launch_overhead:=before_generic_cap+51.
End Q5Z.

Module QbOn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.


Import QF2 Qhf.
Lemma skip_message_stores {F} n p (s t:state 64 F) v:
evaluate(p,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s /\
evaluate(after_stores n p,u)=(Some(panSem.Return v),t).
Proof.
revert p s;induction n as [|n IH];intros p s Run;[exists s;auto|].
destruct p;try (exists s;split;[reflexivity|exact Run]).
destruct p1;try (exists s;split;[reflexivity|exact Run]).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & More).
destruct(IH _ _ More) as (z & Loc & Tail).
exists z;split;[rewrite Loc;exact(proj1(store_keeps_bindings _ _ _ _ Store))|exact Tail].
Qed.
Definition after_length_fields:=List.skipn 2 payload_fields.
Example length_store_suffix:after_stores 9 message_program=
Seq (Store(message_slot 96)(local_arg "data_n")) (write_fields after_length_fields depth_program).
Proof. reflexivity. Qed.
Theorem message_payload_fields {F} (s t:state 64 F) m parent gas bank n transfer ret:
has_word s (strlit "m") m ->has_word s (strlit "pm") parent ->
message_arguments s gas bank ->has_word s (strlit "data_n") n ->
has_word s (strlit "transfer") transfer ->
evaluate(message_program,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\gas_cell t m 96=panSem.Word n /\gas_cell t m 136=panSem.Word transfer.
Proof.
intros M P (Sc & G & B & V & tr & stat & dis & Tr & St & Dis) N Tr' E;unfold has_word in Tr';rewrite Tr in Tr';injection Tr' as <-.
destruct(skip_message_stores 9 _ _ _ _ E) as (u & Loc & Run).
rewrite length_store_suffix in Run;destruct(return_after_store _ _ _ _ _ _ Run) as (v & Store & More).
destruct(local_store_frame u v m (strlit "data_n") n 96 ltac:(unfold has_word;rewrite Loc;exact M)
ltac:(unfold has_word;rewrite Loc;exact N) Store) as (Lv & Cell & Other).
assert(Sv:scalar_inputs v) by (unfold scalar_inputs,has_word;rewrite Lv,Loc;exact Sc).
destruct(written_fields_return after_length_fields _ _ _ m ret ltac:(unfold has_word;rewrite Lv,Loc;exact M)
Sv ltac:(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12) More) as (z & Lz & Keep & End).
assert(L:locals z=locals s) by congruence.
destruct(depth_transfer_return z t m parent tr stat dis ret) as (d & Old & Result & Depth & Flag & Last);
try solve [unfold has_word;rewrite L;assumption];try exact End.
split;[exact Result|split;[|exact Flag]];unfold gas_cell;rewrite Last,Keep;[exact Cell| |].
all:intros off In;cbn in In;repeat destruct In as [<-|In];try contradiction;frame_offsets.
Qed.



Theorem child_payload_fields {F} (s t:state 64 F) fp sp gas bank n transfer ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
message_arguments s gas bank ->has_word s (strlit "data_n") n ->
has_word s (strlit "transfer") transfer ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\gas_cell t m 96=panSem.Word n /\gas_cell t m 136=panSem.Word transfer.
Proof.
intros C Sp Fp Order Args N T E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
destruct(read_one_scalar _ _ _ Read) as ([parent] & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & V & Look & New & Fields & ->).
injection V as <-.
assert(Fn:FLOOKUP guest_table(strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;cbn [code set_var set_locals] in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?st)=_=>destruct(new_message_block st u fp sp val C Sp Fp Order New) as (m & -> & _) end.
lazymatch type of Fields with evaluate(_,?st)=_=>exists m;exact(message_payload_fields st z m parent gas bank n transfer ret eq_refl eq_refl
(constructor_arguments s u parent m gas bank Args) ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N) ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T) Fields) end.
Qed.
End QbOn.
