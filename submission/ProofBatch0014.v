From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0003 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0011 ProofBatch0009 ProofBatch0006 ProofBatch0004 ProofBatch0001 ProofBatch0008 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.

Module Qz1c0.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Lemma grow_call_arrays {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_relocated_arrays entry u tab heap cap stride _ C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Definition growth_leaf_slots {F} (s:state 64 F) tab size pos:=
leaf_table_slot s tab 0 (n2w size) /\ leaf_table_slot s tab 24 pos /\
forall f,f=32 \/ f=40 \/ f=48 -> memaddrs s (tab+n2w f)%w.
Lemma grow_call_leaf_layout {F} (s t:state 64 F) tab heap idx size stride pos cap:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
growth_leaf_slots s tab size pos -> w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(grow_call,s)=(None,t) ->
exists nodes order,leaf_array_layout t tab idx size stride heap nodes order pos (2*cap).
Proof.
intros Code T Head Low Lim Fit Large ((Dlen & Len) & (Dpos & Pos) & Dom) Ix P Fits Small E.
destruct (grow_call_arrays _ _ _ _ _ _ Code T Head Low Lim Fit Large E) as ((nodes & order & Ranges & Below & Room & K & N & O) & Count).
pose proof (grow_call_length _ _ _ _ _ _ Code T Head Low Lim Fit Large E) as L.
pose proof (grow_call_header _ _ _ _ _ _ 8 ltac:(auto) Code T Head Low Lim Fit Large E) as Str.
pose proof (proj1(evaluate_invariants _ _ _ _ E)) as Dt.
destruct Head as (_ & _ & _ & Ds & S);change (gas_cell t tab 8=gas_cell s tab 8) in Str.
exists nodes,order;unfold leaf_array_layout,leaf_table_slot;repeat first [assumption|solve [nia]|solve [rewrite Dt;apply Dom;auto]|solve [rewrite Dt;assumption]|solve [congruence]|split].
Qed.
Theorem grown_node_leaf_layout {F} (s t:state 64 F) tab heap idx size stride pos cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> node_header s tab (n2w 0) idx cap stride ->
heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride -> growth_leaf_slots s tab size pos ->
cap<w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes order,leaf_array_layout t tab idx size stride heap nodes order pos (2*cap).
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots (Grow & Ix) P Width Size Run.
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord idx) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz171.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
destruct (grow_call_leaf_layout two u tab heap idx size stride pos cap Code T2 H Low Lim Fit Large Slots Ix P Width Size Guard) as (nodes & order & Layout).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (proj1(discard_done _ _ _ _ Guard));exact T2).
exists nodes,order;eapply (leaf_layout_transfer u finish);[exact (proj1(evaluate_invariants _ _ _ _ End))| |exact Layout].
intros f Bound;exact (node_finish_keeps u finish tab ret f Bound Tu End).
Qed.






Definition insertion_table_layout {F} (s:state 64 F) tab keys nodes order pos size stride cap:=
array_ranges tab nodes order cap /\ w2n tab+88<=w2n keys /\ w2n keys+(cap+1)*stride<=w2n nodes /\
w2n pos<=cap /\ size<=stride /\ leaf_table_slot s tab 0 (n2w size) /\
leaf_table_slot s tab 8 (n2w stride) /\ leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\ leaf_table_slot s tab 24 pos /\ leaf_table_slot s tab 48 order.
End Qz1c0.

Module Qz1c1.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz1b1 Qz7f Qz198 Qz197.
Import Qz1b3 Qz1b7 Qz1b2 Qz1c0 Qz1ad Qz1ae Qz1b6 Qz1a0 Qz1bd Qzb0 Qz9c Qz8e Qza0.
Fixpoint walk_preserves key (p:prog 64):bool:=
match p with
| panLang.Skip|panLang.Break|panLang.Continue=>true
| Assign Local k _=>negb(bool_decide(k=key))
| Dec k _ _ q=>negb(bool_decide(k=key)) && walk_preserves key q
| Seq l r|If _ l r=>walk_preserves key l && walk_preserves key r
| While _ q=>walk_preserves key q
| _=>false end.
Definition walk_observation {F} key (s:state 64 F):=(state_frame s,FLOOKUP(locals s) key).
Definition walk_exit (r:option(result 64)):=match r with Some(panSem.Return _)=>False|_=>True end.
Definition walk_contract {F} key p:=forall (s t:state 64 F) r,evaluate(p,s)=(r,t) ->
(resumes r -> walk_observation key t=walk_observation key s) /\ walk_exit r.
Lemma walk_while_contract {F} key g b:@walk_contract F key b -> @walk_contract F key (While g b).
Proof.
intros Body s;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
destruct (negb _);[|injection E as <- <-;split;[intro;reflexivity|exact I]];destruct (clock s=?0) eqn:Z;[injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [[o|] u] eqn:R;pose proof(evaluate_clock _ _ _ _ R) as Cl;cbn [clock dec_clock set_clock] in Cl;
destruct (Body _ _ _ R) as (Obs & Good);unfold dec_clock in Obs.
1:destruct o;try solve [injection E as <- <-;split;[intro;apply Obs;exact I || contradiction|exact I]];try contradiction.
all:destruct (IH (clock u) ltac:(lia) u eq_refl t r E) as (K & Ok);split;[intro Res;rewrite (K Res);apply Obs;exact I|exact Ok].
Qed.
Lemma walk_preserves_sound {F} key p:walk_preserves key p=true -> @walk_contract F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply walk_while_contract,IHp,C].
all:intros st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
- apply Bool.andb_true_iff in C as [Diff Safe];assert (Ne:m<>key) by (intro Eq;subst m;change (negb(bool_decide(key=key))=true) in Diff;assert (Q:bool_decide(key=key)=true) by (apply bool_decide_spec;reflexivity);rewrite Q in Diff;discriminate).
destruct (eval st e);[destruct (bool_decide _) in E|];try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
lazymatch type of E with context[evaluate(p,?entry)]=>destruct (evaluate(p,entry)) as [o u] eqn:R in E end;injection E as <- <-;destruct (IHp Safe _ _ _ R) as (H & Ok);split;[intro Res;specialize (H Res)|exact Ok].
change ((state_frame u,FLOOKUP(res_var (locals u)(m,FLOOKUP(locals st)m)) key)=(state_frame st,FLOOKUP(locals st)key)).
change ((state_frame u,FLOOKUP(locals u)key)=(state_frame st,FLOOKUP(locals st |+ (m,v)) key)) in H.
rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE in H;repeat destruct (decide _);congruence.
- destruct v;try discriminate C;cbn [walk_preserves] in C.
destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
injection E as <- <-;split;[intro Res|exact I];unfold walk_observation;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [Eq|Ne];[subst m;assert (Q:bool_decide(key=key)=true) by (apply bool_decide_spec;reflexivity);rewrite Q in C;discriminate|reflexivity].
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[o|] u] eqn:R.
+ injection E as <- <-;exact (IHp1 A _ _ _ R).
+ destruct (IHp1 A _ _ _ R) as [H _];rewrite <-(H I);exact(IHp2 B _ _ _ E).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
destruct (negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
Qed.

Lemma insert_walk_no_return {F} (s t:state 64 F) v:evaluate(insert_loop,s)<>(Some(panSem.Return v),t).
Proof. intro E;exact(proj2(walk_preserves_sound (strlit "t") insert_loop eq_refl s t _ E)). Qed.
End Qz1c1.

Module Qz1c2.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz1b1 Qz7f Qz198 Qz197.
Import Qz1b3 Qz1b7 Qz1b2 Qz1c0 Qz1ad Qz1ae Qz1b6 Qz1a0 Qz1bd Qzb0 Qz9c Qz8e Qza0.
Import Qz1c1 Qz1b9 Qz1be Qz9b Qzc4 Qz191 Qz199 Qz12c.
Definition new_key_insertion:=first_difference_call(insertion_setup insertion_allocations).
End Qz1c2.

Module Qz1c3.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz1b1 Qz7f Qz198 Qz197.
Import Qz1b3 Qz1b7 Qz1b2 Qz1c0 Qz1ad Qz1ae Qz1b6 Qz1a0 Qz1bd Qzb0 Qz9c Qz8e Qza0.
Import Qz1c1 Qz1b9 Qz1be Qz9b Qzc4 Qz191 Qz199 Qz12c.
Import Qz1c2 Qz1a3 Qz192 Qz19e Qz81 Qzfc Qz175 Qza Qzec.
Definition set_comparison:=site [nested;nested;nested;nested;right_seq] (function_body guestFn_htab_set).
Definition update_existing:=match set_comparison with DecCall _ _ _ _ (Seq (If _ p _) _)=>p|_=>panLang.Skip end.
Definition same_key_guard:exp 64:=Cmp NotEqual (Var Local(strlit "eq")) (Const(n2w 0)).
Definition after_set_comparison:=Seq(If same_key_guard update_existing panLang.Skip)new_key_insertion.
Lemma set_comparison_shape:set_comparison=DecCall (strlit "eq") One (strlit "memeq")
[existing_key_address;Var Local(strlit "key");Var Local(strlit "klen")] after_set_comparison.
Proof. reflexivity. Qed.
Lemma update_existing_exits {F} (s t:state 64 F):evaluate(update_existing,s)<>(None,t).
Proof.
intro E;let literal:=eval cbv [update_existing set_comparison site function_body guestFn_htab_set panLang.body] in update_existing in change update_existing with literal in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct (evaluate(p,s)) as [[r|] u] in E end;[discriminate E|].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;discriminate E.
Qed.
End Qz1c3.

Module Qz1c4.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz1b1 Qz7f Qz198 Qz197.
Import Qz1b3 Qz1b7 Qz1b2 Qz1c0 Qz1b6 Qz1a0 Qz1bd Qzb0 Qz9c Qz8e Qza0.
Import Qz1c1 Qz1be Qz9b Qzc4 Qz191 Qz199 Qz12c.
Import Qz1c2 Qz1a3 Qz192 Qz81 Qzfc Qz175 Qza Qzec.
Import Qz1c3 Qz19a Qz1ba Qz19e Qz1ad Qz1b9 Qz1ae Qz1b5.
Import Qz1b8 Qz195 Qz13b Qz19d.
Import Qz22 Qz171 Qz136.
Lemma discard_returned_grade {F} (s t:state 64 F) f args k:
let p:=Call (Some(None,None)) f args in
evaluate(p,s)=(None,t) -> source_work statement_steps p s=Some k ->
exists vs body ls sh rv z j,extra.OPT_MMAP(eval s) args=Some vs /\ lookup_code(code s) f vs=Some(body,(ls,sh)) /\
let entry:=set_locals ls (dec_clock s) in evaluate(body,entry)=(Some(panSem.Return rv),z) /\
source_work statement_steps body entry=Some j /\ t=set_locals(locals s) z /\ k=statement_steps p+j.
Proof.
intros p E W;unfold p in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;try discriminate E.
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L;try discriminate E;destruct (clock s=?0);try discriminate E.
rewrite fix_clock_evaluate in E;set (entry:=set_locals ls (dec_clock s)) in *.
destruct (evaluate(body,entry)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (negb _);try discriminate E;injection E as <-.
destruct (source_work_total statement_steps body entry) as (j & J);rewrite J in W;injection W as <-.
exists vs,body,ls,sh,v,z,j;repeat split;try reflexivity;try exact B;try exact J;try exact L;unfold p;rewrite N.add_0_r;reflexivity.
Qed.
Definition access_charge_guard:exp 64:=Cmp Equal (Var Local(strlit "c")) (Const(n2w 3000)).
Definition call_warm_address:prog 64:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "addr")].
End Qz1c4.

Module Qz1c5.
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
Import Qz11 Qzb Qzd Qz19 Qzfc Qz1ae Qz145 Qz119 Qz6f Qz1e Qzf Qz16.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz139 Qz11a Qz104 Qz116 Qz175.
Import panProps.
Import Qz1af Qz99 Qzb0 Qzc7 Qz18d Qz125 Qz18.
Local Opaque evaluate guest_table.
Definition oversized_host input (s:state 64 HostMemory):=
ffi_state_oracle(panSem.ffi s)=sourceOracle /\ ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input /\
sh_memaddrs s=sharedDomain /\ 1073741808<guest_input_length input.
Definition read_then tail:=Dec (strlit "len") One (panLang.Const(n2w 0)) (Seq blob_length_read tail).
Lemma read_local_header input (s:state 64 HostMemory):
oversized_host input s ->
let start:=set_var (strlit "len") (ValWord(n2w 0)) s in
exists mid,evaluate(blob_length_read,start)=(None,mid) /\
oversized_host input mid /\ has_word mid (strlit "len")(n2w(LENGTH input)) /\ code mid=code s /\ memaddrs mid=memaddrs s.
Proof.
intros (Oracle & Host & Domain & Big) start.
assert(D:sh_memaddrs start(n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
eexists;split.
- unfold blob_length_read;rewrite evaluate_eqn;cbn [evaluate_body eval lookup_kvar].
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z;exact Read.
- repeat split;try assumption;try reflexivity.
Qed.
Definition over_test:exp 64:=Cmp Lower (panLang.Const(n2w 1073741808)) (Var Local(strlit "len")).
Definition pre_guard:=If over_test (panLang.Return(panLang.Const(n2w 0))) panLang.Skip.
Definition pre_tail:=match function_body guestFn_precheck_host_ssz_header with
Dec _ _ _ (Seq _ (Seq _ tail))=>tail|_=>panLang.Skip end.
Lemma pre_shape:function_body guestFn_precheck_host_ssz_header=read_then (Seq pre_guard pre_tail).
Proof. reflexivity. Qed.
Lemma pre_guard_run {F} (s:state 64 F) w:
has_word s (strlit "len") w ->1073741808<w2n w ->
evaluate(pre_guard,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros L Big;unfold pre_guard,over_test;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite L;cbn [ValWord word_cmp];rewrite word_lo_w2n.
change (w2n(n2w 1073741808:word 64)) with 1073741808;apply N.ltb_lt in Big;rewrite Big;change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s));rewrite evaluate_eqn;reflexivity.
Qed.
Lemma header_return input (s t:state 64 HostMemory) tail v:
oversized_host input s ->evaluate(read_then tail,s)=(Some(panSem.Return v),t) ->
exists mid last,oversized_host input mid /\ has_word mid(strlit "len")(n2w(LENGTH input)) /\ code mid=code s /\
evaluate(tail,mid)=(Some(panSem.Return v),last) /\ t=set_locals(res_var(locals last)(strlit "len",FLOOKUP(locals s)(strlit "len"))) last.
Proof.
intros H E;destruct(read_local_header input s H) as (mid & Read & Hm & L & C & Mem).
destruct(returned_decl _ _ _ _ _ _ _ E) as (z & last & [= <-] & A & ->).
rewrite evaluate_eqn in A;cbn [evaluate_body] in A;rewrite fix_clock_evaluate,Read in A.
exists mid,last;auto.
Qed.
Lemma oversized_pre_return input (s t:state 64 HostMemory) v:
oversized_host input s -> evaluate(function_body guestFn_precheck_host_ssz_header,s)=(Some(panSem.Return v),t) ->
oversized_host input t.
Proof.
rewrite pre_shape;intros H E;destruct(header_return _ _ _ _ _ H E) as (mid & last & Hm & L & C & R & ->).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(pre_guard_run _ _ L (proj2(proj2(proj2 Hm)))) in R;injection R as _ <-;exact Hm.
Qed.
Lemma oversized_no_blob_return input (s t:state 64 HostMemory) v:
mapped s -> oversized_host input s -> evaluate(blob,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change blob with (read_then(Seq length_guard blob_alloc)) in E.
destruct(header_return _ _ _ _ _ H E) as (mid & last & Hm & L & C & R & _).
apply after_trap_guard in R;[|exact(eq_trans C (proj1 M))].
destruct R as [G _];cbn [eval] in G;rewrite L in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G.
pose proof(proj2(proj2(proj2 H))) as Big;apply N.ltb_lt in Big.
change (w2n(n2w 1073741808:word 64)) with 1073741808 in G;unfold guest_input_length in Big;rewrite Big in G;discriminate.
Qed.
Definition pre_guard_price:=match normal_quote no_prices pre_guard with Some n=>n|None=>0 end.
Definition oversized_pre_price:=2+(1+(statement_steps blob_length_read+(1+(pre_guard_price+0)))).
Lemma oversized_pre_work input (s:state 64 HostMemory):
mapped s ->oversized_host input s ->work_at s (function_body guestFn_precheck_host_ssz_header) oversized_pre_price.
Proof.
intros M H r t k E Nt W;rewrite pre_shape in E,W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W);intros v [= <-] u o h R G J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st) in * end.
refine(seq_after_work start blob_length_read _ (statement_steps blob_length_read) (1+(pre_guard_price+0)) _ _ o u h R G J).
- intros res last j;apply(normal_quote_sound no_prices empty_prices_sound);[reflexivity|exact M].
- intros mid A;destruct(read_local_header input s H) as (z & Read & Hm & L & C & Mem).
change (evaluate(blob_length_read,start)=(None,z)) in Read;rewrite A in Read;injection Read as <-.
apply seq_after_work.
+ intros res last j;apply(normal_quote_sound no_prices empty_prices_sound);[reflexivity|split;[rewrite C;exact(proj1 M)|rewrite Mem;exact(proj2 M)]].
+ intros last Run;rewrite(pre_guard_run _ _ L (proj2(proj2(proj2 Hm)))) in Run;discriminate.
Qed.
Import Qz1c4 Qzeb.
Definition pre_call:=discard "precheck_host_ssz_header" [].
Definition host_binding:=match function_body guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
Definition oversized_host_price:=1+((statement_steps pre_call+oversized_pre_price)+(statement_steps host_binding+(oversized_blob_price+0))).
Theorem oversized_decode_host_work input (s:state 64 HostMemory):
mapped s ->oversized_host input s ->Qz119.work_at s (function_body guestFn_decode_host_input) oversized_host_price.
Proof.
intros M H;change (function_body guestFn_decode_host_input) with (Seq pre_call host_binding).
apply seq_after_work.
- apply discard_call_work;intros vs p ls sh [= <-] L;unfold lookup_code in L;rewrite (proj1 M),precheck_lookup in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(oversized_pre_work input (set_locals ls (dec_clock s)) M H).
- intros mid A;pose proof(mapped_preserved _ _ _ _ A M) as Mm;destruct(source_work_total statement_steps pre_call s) as (j & J).
destruct(discard_returned_grade s mid _ _ j A J) as (vs & b & ls & sh & v & z & h & [= <-] & L & R & _ & -> & _).
unfold lookup_code in L;rewrite (proj1 M),precheck_lookup in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
assert(Hm:oversized_host input z) by (exact(oversized_pre_return input (set_locals ls (dec_clock s)) _ _ H R)).
unfold host_binding;apply declaration_call_work_at with (post:=fun _=>False);[exact Mm| |intros u locals Mu []].
intros ps p ret locals D;rewrite input_blob_decl in D;injection D as <- <- <-;split.
+ destruct Hm as (O & Host & Domain & Cap);exact(oversized_input_blob_work input (set_locals locals (dec_clock(set_locals(panSem.locals s)z))) Mm O Host Domain Cap).
+ intros rv u E;exact(oversized_no_blob_return input (set_locals locals (dec_clock(set_locals(panSem.locals s)z))) _ _ Mm Hm E).
Qed.


Lemma discarded_pre_no_return {F} (a b:state 64 F) v:evaluate(pre_call,a)<>(Some(panSem.Return v),b).
Proof.
unfold pre_call,discard;rewrite evaluate_eqn;cbn [evaluate_body extra.OPT_MMAP].
destruct (lookup_code _ _ _) as [[p [ls sh]]|];[|discriminate];destruct(clock a=?0);[discriminate|].
rewrite fix_clock_evaluate;destruct(evaluate(p,_)) as [[res|] u];[destruct res|];try discriminate.
destruct(bool_decide _);discriminate.
Qed.
Lemma oversized_decode_no_return input (s t:state 64 HostMemory) v:
mapped s ->oversized_host input s -> evaluate(function_body guestFn_decode_host_input,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change (function_body guestFn_decode_host_input) with (Seq pre_call host_binding) in E.
destruct(seq_return_after pre_call host_binding s t v discarded_pre_no_return E) as (mid & A & Bind).
pose proof(mapped_preserved _ _ _ _ A M) as Mm.
destruct(source_work_total statement_steps pre_call s) as (j & J).
destruct(discard_returned_grade s mid _ _ j A J) as (vs & b & ls & sh & rv & z & h & [= <-] & L & R & _ & -> & _).
unfold lookup_code in L;rewrite (proj1 M),precheck_lookup in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(oversized_pre_return input (set_locals ls(dec_clock s)) z rv H R) as Hz.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (args & p & ls' & sh' & rv' & u & last & [= <-] & L' & R' & _).
unfold lookup_code in L';rewrite (proj1 Mm),input_blob_decl in L';destruct (_ && _)%bool in L';[injection L' as <- _ _|discriminate].
exact(oversized_no_blob_return input (set_locals ls'(dec_clock(set_locals(panSem.locals s)z))) u rv' Mm Hz R').
Qed.
End Qz1c5.

Module Qz1c6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz190.
Import Qz144 Qz143 Qz76 Qz10 Qzf6 Qz171 Qz119 Qz104.
Definition log_parts_after_repayment :=
match after_repayment with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While g b) tail))))=>(g,b,tail)
| _=>(Const(n2w 0),panLang.Skip,panLang.Skip) end.
Definition log_loop_guard:=fst(fst log_parts_after_repayment).
Definition log_loop_body:=snd(fst log_parts_after_repayment).
Definition log_loop_tail:=snd log_parts_after_repayment.


Import Qz160 Qzc Qzf8 Qz125.
Definition log_while:=While log_loop_guard log_loop_body.
Definition log_visits (n:word 64):=signed_index n-signed_index(n2w 0).
Lemma signed_variable_loop {F} (s:state 64 F) index_key bound body count price :
nested_stride index_key body=Some 1 -> framed bound body=true -> falls_through body=true ->
@fine_budget F statement_steps body price -> mapped s -> has_word s bound count ->
has_word s index_key (n2w 0) ->
let loop:=While (Cmp Less (Var Local index_key) (Var Local bound)) body in
Qz119.work_at s loop (statement_steps loop+(statement_steps loop+price)*log_visits count).
Proof.
intros Stride Keeps Falls Paid M Count Start loop r t k E Nt W.
set (P:=fun (st:state 64 F) fuel=>mapped st /\ has_word st bound count /\
exists i,has_word st index_key i /\ fuel=signed_index count-signed_index i).
eapply (ranked_fine_work statement_steps (Cmp Less (Var Local index_key) (Var Local bound)) body P price);
[|split;[exact M|split;[exact Count|exists (n2w 0);auto]]|exact E|exact Nt|exact W].
intros st fuel flag res u (Ms & Nval & i & Ival & ->) G NZ Live B Good.
change (eval st (Cmp Less (Var Local index_key) (Var Local bound))=Some(ValWord flag)) in G.
cbn [eval] in G;rewrite Ival,Nval in G;cbn [word_cmp ValWord] in G;rewrite word_lt_Zs in G.
destruct (Z.ltb_spec (Zs i) (Zs count));[|injection G as <-;contradiction].
assert (Lt:signed_index i<signed_index count) by (pose proof (signed_index_Z i);pose proof (signed_index_Z count);lia).
split;[intros h Work;exact (Paid (dec_clock st) res u h Ms B Good Work)|].
destruct res as [res|];[destruct res;try lia;exfalso;exact (falls_through_sound body Falls _ _ _ B)|].
pose proof (nested_stride_sound index_key body 1 Stride (dec_clock st) i Ival) as Next;rewrite B in Next.
pose proof (signed_index_step i 1 (signed_index count) Lt ltac:(rewrite N.add_0_r;unfold signed_index;apply N.mod_lt;discriminate)) as Step.
exists (signed_index count-signed_index(i+n2w 1)%w);split;[lia|split;[exact (mapped_preserved _ _ _ _ B Ms)|]].
split;[unfold has_word;rewrite (framed_sound bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists (i+n2w 1)%w;auto.
Qed.







Lemma list_field_value {F} (s:state 64 F) key p i w v :
has_word s key p -> gas_cell s p i=panSem.Word w ->
eval s (panLang.Load One (Qzb.increment key (n2w i)))=Some v -> v=ValWord w.
Proof.
intros Ptr M E;cbn [eval] in E;rewrite (Qzb.increment_eval s _ _ _ Ptr) in E.
cbn [ValWord mem_load mem_load_f is_wf_shape] in E;destruct (classical_dec _) in E;try discriminate E.
unfold gas_cell in M;rewrite M in E;injection E as <-;reflexivity.
Qed.
End Qz1c6.

Module Qz1c7.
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
Import Qzd Qzf Qzb Qz1e Qz107 Qz119 Qzfc Qz6f.
Open Scope N_scope.
Definition scan_calibration d:=let callee:=fun _:mlstring=>@None N in
let p:=function_body d in let rate:=local_rate callee p in
if rate_checks rate callee p then option_map (fun base=>(base,rate)) (shallow_quote callee p) else None.
Definition scan_steps base rate size:=base+rate*(size/8+size mod 8).
Theorem scan_steps_sound {F} d base rate (s:state 64 F) size :
checked_scan d -> scan_calibration d=Some(base,rate) -> mapped s ->
size+32<dimword 64 -> has_word s (strlit "n") (n2w size) ->
Qz119.work_at s (function_body d) (scan_steps base rate size).
Proof.
intros Shape Cal M Fit N r t k E Nt W;unfold scan_calibration in Cal.
destruct (rate_checks _ _ _) eqn:C in Cal;try discriminate Cal;destruct (shallow_quote _ _) as [b|] eqn:B in Cal;try discriminate Cal;injection Cal as <- <-.
assert (Env:@normal_env F (fun _=>None)) by (intros f args p sh n _ Bad;discriminate Bad).
pose proof (shallow_quote_sound _ _ Env _ _ C B s r t k M E Nt W) as Work.
pose proof (guest_scan_cost d s size Shape Fit N) as Count;rewrite E,scan_cost_exact in Count;cbn [snd] in Count.
unfold scan_steps;eapply N.le_trans;[exact Work|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
Example checked_scan_calibrations :
(scan_calibration guestFn_memzero,scan_calibration guestFn_memcpy)=(Some(36,65),Some(38,96)).
Proof. vm_compute;reflexivity. Qed.
Import Qz18d.
Lemma clear_call_steps {F} (s:state 64 F) dst len size :
mapped s -> eval s len=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
let p:=panLang.Call (Some(None,None)) (strlit "memzero") [dst;len] in
Qz119.work_at s p (statement_steps p+scan_steps 36 65 size).
Proof.
intros M Len Fit p;apply discard_call_work;intros vs b ls sh Args L.
cbn [extra.OPT_MMAP] in Args;rewrite Len in Args;destruct (eval s dst) in Args;try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite (proj1 M),(proj1 scan_code_lookup) in L.
destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply (scan_steps_sound guestFn_memzero 36 65);[exact (proj2 actual_scans)|exact (f_equal fst checked_scan_calibrations)|exact M|exact Fit|reflexivity].
Qed.
Lemma copy_call_steps {F} (s:state 64 F) dst src len size :
mapped s -> eval s len=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
let p:=panLang.Call (Some(None,None)) (strlit "memcpy") [dst;src;len] in
Qz119.work_at s p (statement_steps p+scan_steps 38 96 size).
Proof.
intros M Len Fit p;apply discard_call_work;intros vs b ls sh Args L.
cbn [extra.OPT_MMAP] in Args;rewrite Len in Args;destruct (eval s dst),(eval s src) in Args;try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite (proj1 M),(proj2 scan_code_lookup) in L.
destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply (scan_steps_sound guestFn_memcpy 38 96);[exact (proj1 actual_scans)|exact (f_equal snd checked_scan_calibrations)|exact M|exact Fit|reflexivity].
Qed.
End Qz1c7.

Module Qz1c8.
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
Import Qzd Qzf Qz1c7 Qz1e Qzf6 Qz6f Qz16 Qzec Qzfc Qz125 Qz104 Qz119 Qzeb.
Open Scope N_scope.
Section Quote.
Variable site:prog 64->option N.
Fixpoint call_site_quote (callee:mlstring->option N) (p:prog 64) : option N:=
match p with
|Seq a b=>prefix_grade 1 (sum_grades (call_site_quote callee a) (call_site_quote callee b))
|If g a b=>prefix_grade (statement_steps p) (both_cost N.max (call_site_quote callee a) (call_site_quote callee b))
|Dec _ _ e q=>prefix_grade (1+operand_steps e) (call_site_quote callee q)
|DecCall _ _ f _ q=>prefix_grade (statement_steps p) (sum_grades (callee f) (call_site_quote callee q))
|_=>match site p with Some n=>Some n|None=>normal_quote callee p end end.
Theorem call_site_quote_sound {F} (site_sound:forall p n,site p=Some n -> @fine_budget F statement_steps p n) callee : @normal_env F callee -> forall p n,call_site_quote callee p=Some n ->
@fine_budget F statement_steps p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn [call_site_quote] in Q.
all:try solve [first [eapply (normal_quote_sound _ Env);exact Q|
lazymatch type of Q with context [match site ?p with _=>_ end] =>
destruct (site p) eqn:Lit;[injection Q as <-;apply site_sound,Lit|eapply (normal_quote_sound _ Env);exact Q] end]].
- destruct (call_site_quote callee p) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact (IH _ _ B (set_var m v st) o u h M).
- destruct (call_site_quote callee p1) as [a|] eqn:A,(call_site_quote callee p2) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply (sequence_work_at _ _ a b st M (fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct (call_site_quote callee p1) as [a|] eqn:A,(call_site_quote callee p2) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [[[w]| | ]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
lazymatch type of E with evaluate(?q,st)=_=>destruct (source_work_total statement_steps q st) as [h H];rewrite H in W end;
first [pose proof (IH _ _ A st r t h M E Nt H)|pose proof (IH _ _ B st r t h M E Nt H)];injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(call_site_quote callee p) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply (declaration_call_work_at _ _ _ _ _ a b st (fun _=>True) M).
+ intros ps body ret ls L;split;[intros o u h;exact (Env _ _ _ _ _ L A (set_locals ls (dec_clock st)) o u h M)|auto].
+ intros u ls Mu _ o z h;exact (IH _ _ B (set_locals ls u) o z h Mu).
Qed.

End Quote.
End Qz1c8.

Module Qz1c9.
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
Import Qz11 Qzb Qzd Qz19 Qzfc Qz1ae Qz145 Qz119 Qz6f Qz1e Qzf Qz16.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz139 Qz11a Qz104 Qz116 Qz175.
Import panProps.
Import Qz1af Qz99 Qzb0 Qzc7 Qz18d Qz125 Qz18.
Local Opaque evaluate guest_table.
Import Qz138 Qz70 Qzf6 Qz121 Qzeb Qzc Qz6f Qzec.
Import Qz1c6.
Definition ssz_read_prices:=add_normal (add_normal (add_normal FEMPTY (strlit "ssz_fail")) (strlit "host_input_byte")) (strlit "host_input_le32").
Lemma ssz_read_env {F}:@normal_env F (normal_lookup ssz_read_prices).
Proof. unfold ssz_read_prices;repeat apply add_normal_sound;exact normal_seed_sound. Qed.
Definition offset_quotes:=(normal_quote (normal_lookup ssz_read_prices) offset_prefix,
normal_quote (normal_lookup ssz_read_prices) offset_step,normal_quote (normal_lookup ssz_read_prices) offset_end).
Example offset_quotes_checked:offset_quotes=(Some 6,Some 52,Some 15).
Proof. vm_compute;reflexivity. Qed.
Definition ssz_offset_price w:=1+(6+(2+(1+((4+56*log_visits w)+15)))).
Theorem ssz_offsets_work {F} (s:state 64 F) w:
mapped s ->has_word s(strlit "n")w ->Qz119.work_at s offsets (ssz_offset_price w).
Proof.
intros M Len;unfold ssz_offset_price;change offsets with (Seq offset_prefix (Dec (strlit "i") One (panLang.Const (n2w 0))
(Seq (While (Cmp Less (Var Local(strlit "i")) (Var Local(strlit "n"))) offset_step) offset_end))).
apply seq_after_work.
- intros r t k;exact(normal_quote_sound _ ssz_read_env _ _ (f_equal (fun x=>fst(fst x)) offset_quotes_checked) s r t k M).
- intros u R;pose proof(counter_effect_sound (strlit "n") offset_prefix 0 eq_refl s w Len) as Lu;rewrite R,(proj1 WORD_ADD_0) in Lu.
pose proof(mapped_preserved _ _ _ _ R M) as Mu;intros r t k E Nt W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W);intros i [= <-] last o j Next Good J.
lazymatch type of Next with evaluate(_,?st)=_=>set(start:=st) in * end.
refine(sequence_work_at _ offset_end (4+56*log_visits w) 15 start Mu _ _ o last j Next Good J).
+ apply(signed_variable_loop start (strlit "i") (strlit "n") offset_step w 52 eq_refl eq_refl eq_refl
(@normal_quote_sound F _ ssz_read_env _ _ (f_equal (fun x=>snd(fst x)) offset_quotes_checked)) Mu).
* unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu.
* unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ exact(@normal_quote_sound F _ ssz_read_env _ _ (f_equal snd offset_quotes_checked)).
Qed.
Lemma literal_offset_work {F} (s:state 64 F) off fixed len w:
mapped s -> let site:=discard "ssz_check_offsets" [off;panLang.Const w;fixed;len] in
Qz119.work_at s site (statement_steps site+ssz_offset_price w).
Proof.
intro M;apply discard_call_work;intros vs p ls sh A L.
cbn [extra.OPT_MMAP eval] in A;destruct(eval s off) as [a|];[|discriminate A];
destruct(eval s fixed) as [b|];[|discriminate A];destruct(eval s len) as [c|];[|discriminate A];injection A as <-.
unfold lookup_code in L;rewrite (proj1 M),offsets_lookup in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
apply ssz_offsets_work;[exact M|reflexivity].
Qed.

Import Qz1c8.
Definition literal_offset_site (p:prog 64):option N:=
match p with
| panLang.Call (Some(None,None)) f [off;panLang.Const w;fixed;len]=>
if bool_decide(f=strlit "ssz_check_offsets") then Some(statement_steps p+ssz_offset_price w) else None
| _=>None end.
Lemma literal_offset_site_sound {F} p n:literal_offset_site p=Some n -> @fine_budget F statement_steps p n.
Proof.
destruct p;try discriminate;destruct o as [[[dst|] [h|]]|];try discriminate.
destruct l as [|a [|b [|c [|d [|e tl]]]]];try (destruct b);try discriminate.
all:cbn [literal_offset_site];destruct (bool_decide _) eqn:B;try discriminate;apply bool_decide_spec in B;subst.
intros [= <-] s r t k M;exact(literal_offset_work s _ _ _ _ M r t k).
Qed.
Definition header_quote:=call_site_quote literal_offset_site (normal_lookup ssz_read_prices) (function_body guestFn_precheck_host_ssz_header).
Example header_quote_value:header_quote=Some 1823.
Proof. vm_compute;reflexivity. Qed.
Theorem ssz_header_work {F}:@fine_budget F statement_steps (function_body guestFn_precheck_host_ssz_header) 1823.
Proof. exact(call_site_quote_sound literal_offset_site (@literal_offset_site_sound F) _ ssz_read_env _ _ header_quote_value). Qed.
End Qz1c9.

Module Qz1ca.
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
Import Qz11 Qzb Qzd Qz19 Qzfc Qz1ae Qz145 Qz119 Qz6f Qz1e Qzf Qz16.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz139 Qz11a Qz104 Qz116 Qz175.
Import panProps.
Import Qz1af Qz99 Qzb0 Qzc7 Qz18d Qz125 Qz18.
Local Opaque evaluate guest_table.
Import Qz138 Qz70 Qzf6 Qz121 Qzeb Qzc Qz6f Qzec.
Definition mapped_copy_iterations:=1+copy_limit/8.
Definition mapped_copy_loop_price:=4+19*mapped_copy_iterations.
Definition copy_rank {F} (s:state 64 F) n:=exists units,
has_word s(strlit "i")(n2w(8*units)) /\ units<=copy_limit/8 /\
n=mapped_copy_iterations-units /\ mapped s /\ sh_memaddrs s=sharedDomain.
Lemma mapped_copy_loop_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->has_word s(strlit "i")(n2w 0) ->
Qz119.work_at s (While copy_guard copy_step) mapped_copy_loop_price.
Proof.
intros M Dom I r t k E Good W.
refine(ranked_fine_work statement_steps copy_guard copy_step copy_rank 15 _ mapped_copy_iterations s r t _ E Good k W).
- intros st n v res u (units & Index & Bound & -> & Map & Sh) G Nz Clock Run Nt;split.
+ intros h;exact(normal_quote_sound no_prices empty_prices_sound copy_step 15 eq_refl (dec_clock st) res u h Map Run Nt).
+ unfold mapped_copy_iterations.
destruct res as [res|];[destruct res|];try lia.
* exfalso;pose proof(counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock st) _ Index) as Next;rewrite Run in Next;exact Next.
* assert(NotEdge:units<>copy_limit/8).
{ intros ->;exact(copy_at_edge_fails (dec_clock st) u Sh Index Run). }
exists(1+copy_limit/8-(units+1));split;[lia|exists(units+1);repeat split].
-- pose proof(counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock st) _ Index) as Next.
rewrite Run,word_add_n2w in Next;replace (8*(units+1)) with (8*units+8) by lia;exact Next.
-- lia.
-- exact(proj1(mapped_preserved _ _ _ _ Run Map)).
-- exact(proj2(mapped_preserved _ _ _ _ Run Map)).
-- destruct(evaluate_invariants _ _ _ _ Run) as (_ & Keep & _);exact(eq_trans Keep Sh).
- exists 0;split;[exact I|split;[apply N.le_0_l|split;[lia|auto]]].
Qed.

Definition mapped_copy_tail_price:=2+(2+(1+(mapped_copy_loop_price+statement_steps copy_ret))).
Lemma mapped_copy_tail_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qz119.work_at s copy_tail mapped_copy_tail_price.
Proof.
intros M D r t k E Nt W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W);intros i [= <-] u o h Ei Ni Wi.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ Ei Ni Wi);intros w [= <-] z res j Ew Nw Ww.
lazymatch type of Ew with evaluate(_,?st)=_=>set(start:=st) in * end.
apply (sequence_work_at (While copy_guard copy_step) copy_ret mapped_copy_loop_price (statement_steps copy_ret) start M) with (r:=res)(t:=z);try assumption.
- apply mapped_copy_loop_work;[exact M|exact D|unfold start,has_word;cbn [set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity].
- exact(@normal_quote_sound F no_prices empty_prices_sound copy_ret _ eq_refl).
Qed.
Definition mapped_alloc_price:=statement_steps blob_alloc+(84+mapped_copy_tail_price).
Lemma mapped_blob_alloc_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qz119.work_at s blob_alloc mapped_alloc_price.
Proof.
intros M D;unfold mapped_alloc_price.
apply declaration_call_work_at with (post:=fun u=>sh_memaddrs u=sharedDomain);[exact M| |].
- intros ps p sh ls Fn;rewrite alloc_lookup_fields in Fn;injection Fn as <- <- <-;split.
+ intros r t k;exact(normal_quote_sound _ trap_price_sound (function_body guestFn_alloc) 84 eq_refl (set_locals ls(dec_clock s)) r t k M).
+ intros v u R;destruct(evaluate_invariants _ _ _ _ R) as (_ & Sh & _);exact(eq_trans Sh D).
- intros u ls Mu Du;exact(mapped_copy_tail_work (set_locals ls u) Mu Du).
Qed.
Definition mapped_blob_price:=2+(1+(statement_steps blob_length_read+(1+(oversized_guard_price+mapped_alloc_price)))).
Theorem mapped_input_blob_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qz119.work_at s blob mapped_blob_price.
Proof.
intros M Dom r t k E Nt W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W);intros w [= <-] u o h R Good J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st) in * end.
refine(seq_after_work start blob_length_read _ (statement_steps blob_length_read) (1+(oversized_guard_price+mapped_alloc_price)) _ _ o u h R Good J).
- intros res last j;exact(normal_quote_sound no_prices empty_prices_sound blob_length_read _ eq_refl start res last j M).
- intros mid Read;destruct(evaluate_invariants _ _ _ _ Read) as (_ & Sh & _).
pose proof(mapped_preserved _ _ _ _ Read M) as Mm;apply seq_after_work.
+ intros res last j;exact(normal_quote_sound _ trap_price_sound _ _ oversized_guard_checked mid res last j Mm).
+ intros z G;destruct(evaluate_invariants _ _ _ _ G) as (_ & Shared & _).
exact(mapped_blob_alloc_work z (mapped_preserved _ _ _ _ G Mm) (eq_trans Shared(eq_trans Sh Dom))).
Qed.
End Qz1ca.

Module Qz1cb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import Qz8e Qzaa.
Definition table_base name : exp 64 := RField 0 (Var Local name).
Definition table_address name key : exp 64 := Op Add [table_base name;Panop Mul [Var Local key;Const(n2w 16)]].
Lemma table_address_at {F} (s:state 64 F) name key p i :
eval s (table_base name)=Some(ValWord p) -> has_word s key i ->
eval s (table_address name key)=Some(ValWord(indexed_word p i 16)).
Proof.
intros P I;unfold table_address;cbn [eval extra.OPT_MMAP] ;rewrite P,I.
change (Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord(indexed_word p i 16))).
rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma table_base_preserved {F} name body (s t:state 64 F) r :
framed name body=true -> evaluate(body,s)=(r,t) -> resumes r ->
eval t (table_base name)=eval s (table_base name).
Proof. intros C E active;cbn [table_base eval];rewrite (framed_sound _ _ C s t r E active);reflexivity. Qed.
Lemma table_address_parts {F} (s:state 64 F) name key i w :
has_word s key i -> eval s (table_address name key)=Some(ValWord w) ->
exists p,eval s (table_base name)=Some(ValWord p) /\ w=indexed_word p i 16.
Proof.
intro I;unfold table_address;cbn [eval extra.OPT_MMAP];rewrite I.
destruct (eval s (table_base name)) as [[[p]|xs|nm xs]|] eqn:P;try discriminate.
intro H;change (Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord w)) in H.
rewrite (proj1 WORD_ADD_0) in H;injection H as <-;exists p;auto.
Qed.
Definition inside_table {F} name key body := forall (s t:state 64 F),
mapped s -> evaluate(body,s)=(None,t) -> exists w,eval s (table_address name key)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
End Qz1cb.

Module Qz1cc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzaa Qz8d Qza9 Qzf Qzd Qza.
Import Ast.

Import Qz1cb Qz8a Qz8e.
Definition access_outer := match function_body guestFn_decode_access_list with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ b) _)))=>b | _=>panLang.Skip end.
Fixpoint first_while (p:prog 64) : option (exp 64*prog 64) :=
match p with While g b=>Some(g,b) | Seq a b | If _ a b=>match first_while a with Some v=>Some v|None=>first_while b end
| Dec _ _ _ q | DecCall _ _ _ _ q=>first_while q | _=>None end.
Definition access_inner := match first_while access_outer with Some(_,b)=>b|None=>panLang.Skip end.
Lemma access_outer_inside {F} : @inside_table F (strlit "lst") (strlit "i") access_outer.
Proof. intros s t M E. destruct (head_read_active access_outer (table_address (strlit "lst") (strlit "i")) false s t None eq_refl E (or_introl eq_refl)) as [v V].
exact (loaded_inside _ _ _ _ (proj2 M) V). Qed.

Lemma first_bind_argument {F} dst sh f e es p (s t:state 64 F) ret :
evaluate(DecCall dst sh f (e::es) p,s)=(Some(panSem.Return ret),t) ->
exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn [evaluate_body extra.OPT_MMAP];destruct (eval s e);[eauto|discriminate]. Qed.
Lemma fixed_bytes_lookup : FLOOKUP guest_table (strlit "tx_fixed_bytes")=Some
([(strlit "arr",One);(strlit "i",One);(strlit "width",One)],(function_body guestFn_tx_fixed_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma fixed_bytes_read {F} arr idx width p ls sh (s t:state 64 F) ret :
mapped s -> lookup_code guest_table (strlit "tx_fixed_bytes") [arr;idx;width]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls s)=(Some(panSem.Return ret),t) ->
exists a i,arr=ValWord a /\ idx=ValWord i /\ sourceBase<=w2n (indexed_word a i 16)<heapEnd.
Proof.
intros M L E;unfold lookup_code in L;rewrite fixed_bytes_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
unfold function_body in E;cbn [guestFn_tx_fixed_bytes body] in E.
apply first_bind_argument in E as [v V].
match type of V with eval ?entry _=_=>set (st:=entry) in V end.
destruct (loaded_inside false (indexed_address (strlit "arr") (strlit "i") 16) st v (proj2 M) V) as (w & A & bound).
destruct (indexed_inputs _ _ _ _ _ A) as (a & i & P & I & Eq);injection Eq as ->.
assert (A':Some arr=Some(ValWord a)).
{ unfold has_word,st in P;cbn [set_locals locals] in P.
change (FLOOKUP (((FEMPTY |+ (strlit "arr",arr)) |+ (strlit "i",idx)) |+ (strlit "width",width)) (strlit "arr")=Some(ValWord a)) in P.
rewrite !FLOOKUP_UPDATE in P;exact P. }
assert (I':Some idx=Some(ValWord i)).
{ unfold has_word,st in I;cbn [set_locals locals] in I.
change (FLOOKUP (((FEMPTY |+ (strlit "arr",arr)) |+ (strlit "i",idx)) |+ (strlit "width",width)) (strlit "i")=Some(ValWord i)) in I.
rewrite !FLOOKUP_UPDATE in I;exact I. }
injection A' as ->;injection I' as ->;exists a,i;auto.
Qed.
Definition inner_tail := match access_inner with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma access_inner_inside {F} : @inside_table F (strlit "slots") (strlit "j") access_inner.
Proof.
intros s t M E;change access_inner with (DecCall (strlit "k") One (strlit "tx_fixed_bytes")
[table_base (strlit "slots");Var Local (strlit "j");Const(n2w 32)] inner_tail) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & p & ls & sh & ret & z & u & Args & Look & B & _).
cbn [extra.OPT_MMAP] in Args;destruct (eval s (table_base (strlit "slots"))) as [arr|] eqn:A;[|discriminate Args].
destruct (eval s (Var Local (strlit "j"))) as [idx|] eqn:I;[|discriminate Args].
injection Args as <-;rewrite (proj1 M) in Look.
destruct (fixed_bytes_read arr idx (ValWord(n2w 32)) _ _ _ (dec_clock s) _ _ M Look B) as (a & i & -> & -> & bound).
exists (indexed_word a i 16);split;[apply table_address_at;assumption|exact bound].
Qed.
End Qz1cc.

Module Qz1cd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzaa Qz8d Qza9 Qzf Qzd Qza.
Import Ast.

Import Qz1cb Qz8a Qz8e.
Import Qz1cc.
Fixpoint table_quote m (p:prog 64) : option N := match p with
| Dec _ _ _ q=>table_quote m q
| Seq a b=>both_cost N.add (table_quote m a) (table_quote m b)
| If _ a b=>both_cost N.max (table_quote m a) (table_quote m b)
| DecCall _ _ f _ q=>both_cost (fun b n=>1+b+n) (FLOOKUP m f) (table_quote m q)
| While (Cmp Lower (Var Local key) (RField _ (Var Local name))) b=>
option_map (fun n=>(1+n)*window_budget 16) (table_quote m b)
| _=>nested_quote m p end.
Fixpoint table_checks {F} (p:prog 64) : Prop := match p with
| Dec _ _ _ b | DecCall _ _ _ _ b=>@table_checks F b
| Seq a b | If _ a b=>@table_checks F a /\ @table_checks F b
| While (Cmp Lower (Var Local key) (RField _ (Var Local name))) b=>
framed name b=true /\ nested_stride key b=Some 1 /\ @inside_table F name key b /\ @table_checks F b
| _=>True end.
Local Opaque nested_quote.










Local Opaque tx_prices.
End Qz1cd.

Module Qz1ce.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzaa Qz8d Qza9 Qzf Qzd Qza.
Import Ast.

Import Qz1cb Qz8a Qz8e.
Import Qz1cc Qz1cd.
Definition list_decoder_body fn := match function_body fn with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ b) _)))=>b
| _=>panLang.Skip end.
Lemma authorization_probe {F} : @inside_table F (strlit "lst") (strlit "i") (list_decoder_body guestFn_decode_authorizations).
Proof. intros s t M E.
destruct (head_read_active (list_decoder_body guestFn_decode_authorizations) (table_address (strlit "lst") (strlit "i")) false s t None eq_refl E (or_introl eq_refl)) as [v V].
exact (loaded_inside _ _ _ _ (proj2 M) V). Qed.
Lemma blob_probe {F} : @inside_table F (strlit "lst") (strlit "i") (list_decoder_body guestFn_decode_blob_hashes).
Proof.
intros s t M E;unfold list_decoder_body,function_body in E;cbn [guestFn_decode_blob_hashes body] in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & p & ls & sh & ret & z & u & Args & Look & B & _).
change (extra.OPT_MMAP (eval s) [table_base (strlit "lst");Var Local (strlit "i");Const(n2w 32)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (table_base (strlit "lst"))) as [arr|] eqn:A;[|discriminate Args].
destruct (eval s (Var Local (strlit "i"))) as [idx|] eqn:I;[|discriminate Args].
injection Args as <-;rewrite (proj1 M) in Look.
destruct (fixed_bytes_read arr idx (ValWord(n2w 32)) _ _ _ (dec_clock s) _ _ M Look B) as (a & i & -> & -> & bound).
exists (indexed_word a i 16);split;[apply table_address_at;assumption|exact bound].
Qed.









Local Opaque tx_prices.
End Qz1ce.

Module Qz1cf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import Qz8e Qzaa.
Import Qz1cb Qzf6 Qz6f Qzeb.
Theorem table_window_fine {F} name key rhs body b :
framed name body=true -> nested_stride key body=Some 1 -> @inside_table F name key body ->
@fine_budget F statement_steps body b ->
let p:=While (Cmp Lower (Var Local key) rhs) body in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+b)*window_budget 16).
Proof.
intros frame step inside price p s r t k M E nt W.
set (rank:=fun st:state 64 F=>1+match eval st (table_address name key) with Some(Val(Word w))=>arena_rank w 16|_=>0 end).
unfold p in *;clear p.
set (g:=Cmp Lower (Var Local key) rhs:exp 64) in *.
assert (cost:k<=statement_steps (While g body)+(statement_steps (While g body)+b)*rank s).
{ eapply (ranked_fine_work statement_steps g body (fun st j=>mapped st /\ j=rank st) b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u [Map ->] G nz clk B good.
destruct (lower_true _ _ _ _ G nz) as (i & up & I & U & L).
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta.
split;[intros h H;exact (price (dec_clock st) _ _ h Map B good H)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia|contradiction].
destruct (inside (dec_clock st) u Map B) as (w & A & valid).
destruct (table_address_parts (dec_clock st) _ _ _ _ I A) as (p & P & ->).
pose proof (table_base_preserved _ _ _ _ _ frame B Logic.I) as same.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite (table_address_at u name key p _ ltac:(now rewrite same) delta),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold window_budget.
destruct(eval s _) as [[[w]| | ]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import string.
Import mlstring.
Import Ast.
Import Qzfc Qz1cc Qz1ce.
Fixpoint descriptor_extra depth (callee:mlstring->option N) (g:exp 64) (b:prog 64):option N:=
match depth with O=>None | S d=>
option_map (fun price=>(statement_steps (While g b)+price)*window_budget 16)
(normal_quote_using (descriptor_extra d callee) callee b) end.
Definition descriptor_quote callee := normal_quote_using (descriptor_extra 2 callee) callee.

Lemma descriptor_loop_checked {F} depth c name key rhs b :
@normal_env F c -> framed name b=true -> nested_stride key b=Some 1 -> @inside_table F name key b ->
@loop_obligations (descriptor_extra depth c) F b ->
@loop_obligations (descriptor_extra (S depth) c) F (While (Cmp Lower (Var Local key) rhs) b).
Proof.
intros Env Fr Nxt Inside Checks n Q;cbn [descriptor_extra] in Q.
destruct(normal_quote_using _ _ _) as [price|] eqn:Quote;[|discriminate Q].
injection Q as <-;apply (table_window_fine name key rhs b price Fr Nxt Inside).
exact(normal_quote_using_sound _ _ Env _ _ Checks Quote).
Qed.

Lemma access_descriptor_budget {F} c : @normal_env F c ->
forall p n, (p=Qzd.function_body guestFn_decode_access_list \/
p=Qzd.function_body guestFn_decode_authorizations \/ p=Qzd.function_body guestFn_decode_blob_hashes) ->
descriptor_quote c p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros Env p n [-> | [-> | ->]] Q;refine (normal_quote_using_sound _ _ Env _ _ _ Q).
all:unfold Qzd.function_body;cbn [guestFn_decode_access_list guestFn_decode_authorizations
guestFn_decode_blob_hashes body loop_obligations].
all:repeat first [exact Logic.I|split|eapply (descriptor_loop_checked _ _ (strlit "lst") (strlit "i"));[exact Env|reflexivity|reflexivity|first [exact access_outer_inside|exact authorization_probe|exact blob_probe]|]
|eapply (descriptor_loop_checked _ _ (strlit "slots") (strlit "j"));[exact Env|reflexivity|reflexivity|exact access_inner_inside|]].
Qed.
End Qz1cf.

Module Qz1d0.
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

Import Qzfc.
Section Reached.
Context {F:Type}.
Definition entry_call (s:state 64 F) name args body ls rt :=
exists vs,extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) name vs=Some(body,(ls,rt)) /\ clock s<>0.
Inductive child_run:prog 64 -> state 64 F -> prog 64 -> state 64 F -> Prop:=
| dec_run x sh e p s val:eval s e=Some val -> sh=shape_of val ->
child_run (Dec x sh e p) s p (set_var x val s)
| seq_left_run p q s:child_run (Seq p q) s p s
| seq_right_run p q s u:evaluate(p,s)=(None,u) -> child_run (Seq p q) s q u
| branch_run g p q s w:eval s g=Some(ValWord w) ->
child_run (If g p q) s (if negb(bool_decide(w=n2w 0)) then p else q) s
| called_run kind f args s body ls rt:entry_call s f args body ls rt ->
child_run (Call kind f args) s body (set_locals ls (dec_clock s))
| bound_run key sh f args q s body ls rt:entry_call s f args body ls rt ->
child_run (DecCall key sh f args q) s body (set_locals ls (dec_clock s))
| while_body_run g p s w:eval s g=Some(ValWord w) -> w<>n2w 0 -> clock s<>0 ->
child_run (While g p) s p (dec_clock s)
| while_next_run g p s w r u:eval s g=Some(ValWord w) -> w<>n2w 0 -> clock s<>0 ->
evaluate(p,dec_clock s)=(r,u) -> (r=None \/ r=Some Continue) -> child_run (While g p) s (While g p) u
| handler_run dst tag key h f args s body ls rt exn u sh:
entry_call s f args body ls rt -> evaluate(body,set_locals ls (dec_clock s))=(Some(Exception tag exn),u) ->
FLOOKUP(eshapes s)tag=Some sh -> shape_of exn=sh -> is_valid_value s Local key exn=true ->
child_run (Call(Some(dst,Some(tag,(key,h))))f args) s h (set_var key exn (set_locals(locals s)u))
| continuation_run key sh f args q s body ls rt val u:
entry_call s f args body ls rt -> evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return val),u) ->
shape_of val=sh -> shape_of val=rt ->
child_run (DecCall key sh f args q) s q (set_var key val (set_locals(locals s)u)).
Inductive reached (root:prog 64) (start:state 64 F):prog 64->state 64 F->Prop:=
| reached_root:reached root start root start
| reached_child p s q u:reached root start p s -> child_run p s q u -> reached root start q u.
Definition reached_budget root start p n:=forall (s:state 64 F) r t k,reached root start p s -> mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=n.
Definition reached_env root start prices:=forall f ps p sh n,FLOOKUP guest_table f=Some(ps,(p,sh)) -> prices f=Some n ->
reached_budget root start p n.
Lemma everywhere_reached root start p n:@fine_budget F statement_steps p n -> reached_budget root start p n.
Proof. intros B s r t k _;apply B. Qed.
Local Opaque evaluate guest_table source_work.
Fixpoint reached_loops root start (loop:exp 64 -> prog 64 -> option N) (p:prog 64) : Prop :=
match p with
| Seq a b|If _ a b=>reached_loops root start loop a /\ reached_loops root start loop b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>reached_loops root start loop b
| While g b=>forall extra,loop g b=Some extra -> reached_budget root start p (statement_steps p+extra)
| _=>True end.
Section ContextPrice.
Variable valid : prog 64 -> state 64 F -> Prop.
Variable safe : prog 64 -> bool.
Variable descend : forall p s q u,safe p=true -> mapped s -> valid p s -> child_run p s q u -> valid q u.
Definition contextual_budget p n:=forall (s:state 64 F) r t k,valid p s -> mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=n.
Definition contextual_env prices:=forall f ps p sh n,FLOOKUP guest_table f=Some(ps,(p,sh)) -> prices f=Some n ->
contextual_budget p n.
Fixpoint context_checks (loop:exp 64 -> prog 64 -> option N) (p:prog 64) : Prop :=
safe p=true /\ match p with
| Seq a b|If _ a b=>context_checks loop a /\ context_checks loop b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>context_checks loop b
| While g b=>forall extra,loop g b=Some extra -> contextual_budget p (statement_steps p+extra)
| _=>True end.
Definition quote_node (loop:exp 64 -> prog 64 -> option N) (callee:mlstring -> option N)
(subprice:prog 64 -> option N) (p:prog 64) :=
prefix_grade (statement_steps p) (match p with
| Dec _ _ _ b=>subprice b
| Seq a b=>sum_grades (subprice a) (subprice b)
| If _ a b=>both_cost N.max (subprice a) (subprice b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>
sum_grades (callee f) (subprice b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end).
Fixpoint region_checks (marks:prog 64 -> option N) (p:prog 64) : Prop :=
match marks p with Some n=>contextual_budget p n|None=>match p with
| Seq a b|If _ a b=>region_checks marks a /\ region_checks marks b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>region_checks marks b
| _=>True end end.
Lemma contextual_quote_core marks loop callee quote :
(forall p,quote p=match marks p with Some n=>Some n|None=>quote_node loop callee quote p end) ->
contextual_env callee -> forall p n,region_checks marks p ->
context_checks loop p -> quote p=Some n -> contextual_budget p n.
Proof.
intros Unfold prices;fix IH 1;intros p n Regions checked Q s r t k Reach M E good W.
rewrite Unfold in Q;destruct (marks p) as [v|] eqn:IsMark.
{ injection Q as <-;assert (Known:contextual_budget p v) by (destruct p;cbn [region_checks] in Regions;rewrite IsMark in Regions;exact Regions);exact (Known s r t k Reach M E good W). }
assert (Safe:safe p=true) by (destruct p;exact (proj1 checked)).
assert (step:forall q u,child_run p s q u -> valid q u) by (intros; eapply descend;eassumption).
pose proof W as full. rewrite source_work_unfold in W. destruct p;cbn [region_checks] in Regions;rewrite IsMark in Regions;unfold quote_node in Q;cbn beta iota in Q;cbn [context_checks] in checked;destruct checked as [_ checked];cbn [work_layer] in W;
try solve [rewrite Q in W;injection W as <-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (quote p) as [a|] eqn:A;[|discriminate Q]. injection Q as <-.
destruct (eval s e) as [v|] eqn:Val;[destruct (bool_decide _) eqn:Sh|];try solve [injection W as <-;lia].
rewrite <-source_work_unfold in W. match type of W with context [source_work _ _ ?entry] =>
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W;
destruct (evaluate(p,entry)) as [z u] eqn:B; injection E as <- _;
pose proof (IH _ _ Regions checked A entry _ _ j (step _ _ (dec_run _ _ _ _ _ _ Val (proj1(bool_decide_spec _) Sh))) M B good J) end. injection W as <-;lia.
- destruct Regions as [RegL RegR];destruct checked as [left right]. destruct (quote p1) as [a|] eqn:A,(quote p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate (p1,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 s) as [j J];rewrite J in W.
+ injection E as <- <-;pose proof (IH _ _ RegL left A s _ _ _ (step _ _ (seq_left_run _ _ _)) M L good J);injection W as <-;change (1+j<=1+(a+b));lia.
+ destruct (source_work_total statement_steps p2 u) as [h H];rewrite H in W.
pose proof (IH _ _ RegL left A s _ _ _ (step _ _ (seq_left_run _ _ _)) M L ltac:(discriminate) J).
pose proof (IH _ _ RegR right B u _ _ _ (step _ _ (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
- destruct Regions as [RegL RegR];destruct checked as [left right]. destruct (quote p1) as [a|] eqn:A,(quote p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval s e) as [[[v]|fs|nm fs]|] eqn:V;try solve [injection W as <-;lia].
pose proof(step _ _ (branch_run _ p1 p2 s v V)) as Branch;
destruct (negb _);rewrite <-source_work_unfold in W;
match type of E with evaluate(?q,_)=_ =>
destruct (source_work_total statement_steps q s) as [j J];rewrite J in W;
first [pose proof (IH _ _ RegL left A s _ _ _ Branch M E good J)|pose proof (IH _ _ RegR right B s _ _ _ Branch M E good J)] end;
injection W as <-;lia.
- destruct (loop e p) as [a|] eqn:P;[|discriminate Q].
injection Q as <-;exact (checked _ eq_refl s _ _ k Reach M original good full).
- unfold call_work in W. destruct (callee m) as [a|] eqn:A;
destruct o as [[dst [[tag [var h]]|]]|];try discriminate Q.
all:try (destruct (quote h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia];
unfold lookup_code in W,E;rewrite (proj1 M) in W,E;
destruct (FLOOKUP guest_table m) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia];
destruct (andb _ _) eqn:OK;[|injection W as <-;lia];destruct (clock s=?0) eqn:Clock;[injection W as <-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _ =>
lazymatch type of L with FLOOKUP _ ?name=_ =>
assert (Enter:entry_call s name args callee_body (FEMPTY |++ list.ZIP(map fst ps,vs)) ret)
by (exists vs;split;[exact Args|split;[unfold lookup_code;rewrite (proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]]) end end;
assert (BodyReached:valid callee_body entry) by (eapply step;first [eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof (prices _ _ _ _ _ L A entry _ _ _ BodyReached M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
all:destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m0=tag)) eqn:Tag;[destruct (FLOOKUP (eshapes s) m0) as [sh|] eqn:Shape;[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local var v) eqn:Valid|]|];try solve [injection W as <-;lia].
apply bool_decide_spec in Tag;subst m0;apply Bool.andb_true_iff in Valid as (Sh & Valid);apply bool_decide_spec in Sh.
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
assert (RH:valid h entry) by (eapply step;eapply handler_run;eassumption);
pose proof (IH _ _ Regions checked B entry _ _ _ RH mid E good H) end. injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(quote p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia];unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table m0) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _) eqn:OK;[|injection W as <-;lia];destruct (clock s=?0) eqn:Clock;[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context [evaluate(?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _ =>
lazymatch type of L with FLOOKUP _ ?name=_ =>
assert (Enter:entry_call s name args callee_body (FEMPTY |++ list.ZIP(map fst ps,vs)) ret)
by (exists vs;split;[exact Args|split;[unfold lookup_code;rewrite (proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]]) end end;
assert (BodyReached:valid callee_body entry) by (eapply step;first [eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof (prices _ _ _ _ _ L A entry _ _ _ BodyReached M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
lazymatch type of W with context [if ?test then _ else _]=>destruct test eqn:Shapes in E,W end;[|injection W as <-;lia].
apply Bool.andb_true_iff in Shapes as (S1 & S2);apply bool_decide_spec in S1,S2.
match type of W with context [source_work _ p ?entry] =>
destruct (source_work_total statement_steps p entry) as [z H];rewrite H in W;
destruct (evaluate(p,entry)) as [end_r end_s] eqn:T;injection E as <- _;
assert (RC:valid p entry) by (eapply step;eapply continuation_run;eassumption);
pose proof (IH _ _ Regions checked B entry _ _ _ RC mid T good H) end. injection W as <-;lia.
Qed.
Lemma contextual_quote loop callee:contextual_env callee -> forall p n,
context_checks loop p -> normal_quote_using loop callee p=Some n -> contextual_budget p n.
Proof.
intros env p n C Q;apply (contextual_quote_core (fun _=>None) loop callee (normal_quote_using loop callee));[intros [];reflexivity|exact env| |exact C|exact Q].
clear Q C;revert p;fix IH 1;intro p;destruct p;cbn [region_checks];try exact I;try solve [apply IH|split;apply IH].
destruct o as [[dst [[tag [var h]]|]]|];try exact I;apply IH.
Qed.

End ContextPrice.
Lemma reached_quote_with_loops root start loop callee:reached_env root start callee -> forall p n,
reached_loops root start loop p -> normal_quote_using loop callee p=Some n -> reached_budget root start p n.
Proof.
intros env p n H;apply (contextual_quote (reached root start) (fun _=>true));[intros; eapply reached_child;eassumption|exact env|].
revert p H;fix IH 1;intros p;destruct p;cbn [reached_loops context_checks];intro H;split;try reflexivity;
try solve [exact H|apply IH,H|destruct H as [L R];split;apply IH;assumption].
destruct o as [[dst [[tag [var h]]|]]|];try exact I;apply IH,H.
Qed.
Lemma reached_quote_sound root start loop callee:reached_env root start callee -> forall p n,
@loop_obligations loop F p -> normal_quote_using loop callee p=Some n -> reached_budget root start p n.
Proof.
intros env p n checked;apply reached_quote_with_loops;[exact env|].
revert p checked;fix IH 1;intros p;destruct p;cbn [reached_loops loop_obligations];
try solve [trivial|apply IH|intros [A B];split;apply IH;assumption].
- intros checked j Q;apply everywhere_reached,checked,Q.
- destruct o as [[dst [[tag [key h]]|]]|];try trivial;apply IH.
Qed.
End Reached.
End Qz1d0.

Module Qz1d1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1d0 Qz137 Qz8e.
Open Scope N_scope.

(** Follow the enclosing declarations and the right side of sequences to
    the first marked statement. All preceding sequential commands must fall
    through on a returning execution, and preserve each requested local. *)
Fixpoint prefix_target (mark:prog 64->bool) (keys:list mlstring) (p:prog 64) : option (prog 64) :=
if mark p then Some p else match p with
| Dec k _ _ b | DecCall k _ _ _ b =>
if existsb (fun x=>bool_decide(x=k)) keys then None else prefix_target mark keys b
| Seq a b=>if all_returns (fun _=>false) a && forallb (fun x=>framed x a) keys
then prefix_target mark keys b else None
| _=>None end.
Definition same_slots {F} keys (s t:state 64 F) := forall k,List.In k keys ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.

Lemma unshadowed {F} keys k (s t:state 64 F) v :
existsb (fun x=>bool_decide(x=k)) keys=false ->
same_slots keys s (set_var k v (set_locals (locals s) t)).
Proof.
intros K name H;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [Eq|];[|reflexivity].
subst name;assert (In:existsb (fun x=>bool_decide(x=k)) keys=true) by (apply existsb_exists;exists k;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.

(** A caller path records the evaluated prefix even if the marked suffix later raises. *)
Inductive caller_path {F} (mark:prog 64->bool) (target:prog 64) (u:state 64 F) :
prog 64 -> state 64 F -> Prop :=
| at_mark : mark target=true -> caller_path mark target u target u
| after_dec k sh e b s v : mark (Dec k sh e b)=false -> eval s e=Some v -> sh=shape_of v ->
caller_path mark target u b (set_var k v s) -> caller_path mark target u (Dec k sh e b) s
| after_seq a b s mid : mark (Seq a b)=false -> evaluate(a,s)=(None,mid) ->
caller_path mark target u b mid -> caller_path mark target u (Seq a b) s
| after_bind k sh f args q s pc ls rt v mid :
mark (DecCall k sh f args q)=false -> entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),mid) ->
shape_of v=sh -> shape_of v=rt ->
caller_path mark target u q (set_var k v (set_locals(locals s)mid)) ->
caller_path mark target u (DecCall k sh f args q) s.

Lemma checked_prefix_path {F} mark keys p target : prefix_target mark keys p=Some target ->
forall (root:prog 64) (start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ same_slots keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn [prefix_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate].
destruct (bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
pose proof (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) as R.
destruct (IHp Q _ _ _ _ _ R Tail) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H);exact (unshadowed keys m st st val Keys k H).
- destruct (_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as [No Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] z] eqn:A.
+ injection E as -> ->;exfalso;exact (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e H;discriminate H) _ No _ _ _ A).
+ pose proof (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) as R.
destruct (IHp2 Q _ _ _ _ _ R E) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H).
apply forallb_forall with (x:=k) in Fr;[exact (framed_sound _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock st=?0) eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T].
apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [r endst] eqn:Tail;injection E as -> _.
assert (Called:entry_call st m0 l b ls rt) by (exists vs;auto).
pose proof (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) as R.
destruct (IHp Q _ _ _ _ _ R Tail) as (u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite (Slots k H);eapply unshadowed; eassumption.
Qed.

Lemma checked_prefix {F} mark keys p target : prefix_target mark keys p=Some target ->
forall (root:prog 64) (start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start target u /\ same_slots keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
intros Q root start s t ret R E;destruct (checked_prefix_path _ _ _ _ Q _ _ _ _ _ R E)
as (u & last & _ & T & K & Run);exists u,last;auto.
Qed.

Lemma returning_binding {F} k sh f args q root (start s t:state 64 F) ret :
reached root start (DecCall k sh f args q) s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls (dec_clock s)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q (set_var k val (set_locals(locals s)z)) /\
evaluate(q,set_var k val (set_locals(locals s)z))=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate].
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(q,_)) as [r last] eqn:Tail;injection E as -> _.
assert (Entry:entry_call s f args b ls rt) by (exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact Tail].
Qed.
Lemma returning_declaration {F} k sh e q root (start s t:state 64 F) ret :
reached root start (Dec k sh e q) s -> evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\ shape_of v=sh /\ reached root start q (set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[|discriminate];destruct (bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct (evaluate(q,_)) as [r last] eqn:Body;injection E as -> _.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|exact Body].
Qed.
End Qz1d1.

Module Qz1d2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qzb3 Qz96 Qz9c Qz9d Qzb2 Qzb1.
Import Qz92 Qzb4.
Import option.
Import Qzb5 Qza1 Qza2.
Import Qz94 Qzb6 Qzbc Qzbb Qzbe.
Import Qzbf Qz91 Qz98 Qz97.
Import SourceSemantics Parameters.
Import Qz9e Qz9d Qz9c Qz99 Qzaf Qz9a.
Import Qza8 Qzb0.
Import GasLimit.
Import Qzc4 Qz94.
Definition select_word smaller (a b:word 64) :=
if (if smaller:bool then w2n a <? w2n b else w2n b <? w2n a) then a else b.
Lemma guest_select_body {F} (smaller:bool) (s:state 64 F) a b :
has_word s (strlit "a") a -> has_word s (strlit "b") b ->
checks s (function_body (if smaller then guestFn_min else guestFn_max)) (fun _=>False) (fun v=>v=ValWord(select_word smaller a b)).
Proof.
intros A B;destruct smaller;unfold function_body,select_word;cbn [guestFn_min guestFn_max body];apply checks_seq,checks_if.
all: try (intros w G nz;apply checks_ret;intros v V;change (FLOOKUP (locals s) (strlit "a")=Some v) in V;rewrite A in V;injection V as <-).
all: try (intro G;apply checks_skip,checks_ret;intros v V;change (FLOOKUP (locals s) (strlit "b")=Some v) in V;rewrite B in V;injection V as <-).
all: cbn [eval] in G;rewrite A,B in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;
match type of G with context [if ?c then _ else _]=>destruct c end;try reflexivity;try discriminate G;injection G as <-;contradiction.
Qed.
Definition select_name smaller := strlit (if smaller:bool then "min" else "max").
Lemma select_lookup smaller : FLOOKUP guest_table (select_name smaller)=
Some ([(strlit "a",One);(strlit "b",One)],(function_body (if smaller then guestFn_min else guestFn_max),One)).
Proof. destruct smaller;vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma guest_select {F} smaller a b pc ls sh (s t:state 64 F) value :
lookup_code guest_table (select_name smaller) [ValWord a;ValWord b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) -> value=ValWord(select_word smaller a b).
Proof.
intros L E;unfold lookup_code in L;rewrite select_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set (entry:=st) in * end.
refine (guest_select_body smaller entry _ _ _ _ _ _ E).
- change (FLOOKUP (FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
- change (FLOOKUP (FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "b")=Some(ValWord b));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma selected_nat smaller a b : w2n(select_word smaller a b)=
(if smaller then N.min else N.max) (w2n a) (w2n b).
Proof. destruct smaller;unfold select_word;[destruct (N.ltb_spec (w2n a) (w2n b))|destruct (N.ltb_spec (w2n b) (w2n a))];lia. Qed.

Definition tx_gas_load : exp 64 := panLang.Load One (increment (strlit "tx") (n2w 144)).
Lemma checked_transaction_admission {F} (s t:state 64 F) limit regular state_gas requested value :
code s=guest_table ->
eval s (gas_load (strlit "be") 8)=Some(ValWord limit) ->
eval s (gas_load (strlit "bo") 0)=Some(ValWord regular) ->
eval s (gas_load (strlit "bo") 8)=Some(ValWord state_gas) ->
eval s tx_gas_load=Some(ValWord requested) ->
w2n regular<=w2n limit -> w2n state_gas<=w2n limit ->
evaluate(function_body guestFn_check_transaction,s)=(Some(panSem.Return value),t) ->
N.min 16777216 (w2n requested)+w2n regular<=w2n limit /\ w2n requested+w2n state_gas<=w2n limit.
Proof.
intros C Limit Reg State Req ROk SOk E;unfold function_body in E;cbn [guestFn_check_transaction body] in E.
Ltac peel E v V := let u:=fresh "u" in let Body:=fresh "Body" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (v & u & V & Body & _);clear E;rename Body into E.
peel E x X;change (eval s (gas_load (strlit "be") 8)=Some x) in X;rewrite Limit in X;injection X as <-.
peel E r R;peel E sg Sgas;peel E blob Bl;peel E gas G.
Ltac gas_difference V key limit H :=
match type of V with eval ?st (Op Sub [Var Local ?var;?ld])=Some ?v=>
assert (Loaded:eval st ld=Some(ValWord key)) by exact H;
assert (Block:eval st (Var Local var)=Some(ValWord limit)) by (cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
let expr:=fresh in let ex:=fresh in remember ld as expr in Loaded,V;remember (Var Local var:exp 64) as ex in Block,V;cbn [eval extra.OPT_MMAP] in V;rewrite Loaded,Block in V;
change (Some(ValWord(limit-key)%w)=Some v) in V;injection V as <-;clear Loaded Block end.
gas_difference R regular limit Reg;gas_difference Sgas state_gas limit State.
assert (Arg:eval s tx_gas_load=Some gas).
{ unfold tx_gas_load,increment in G|-*;cbn [eval extra.OPT_MMAP set_var set_locals locals] in G|-*;rewrite !FLOOKUP_UPDATE in G;exact G. }
rewrite Req in Arg;injection Arg as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & capped & z & final & Args & Look & Call & Body & _).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite C in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof (guest_select true (n2w 16777216) requested _ _ _ st z capped Look Call) as -> end.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (Regular & Continue).
destruct (after_raise_guard _ _ _ _ _ _ _ Continue) as (Storage & _).
Ltac budget_comparison H := let Bound:=fresh "Bound" in
destruct (cmp_lower_false _ _ _ H) as (? & ? & Left & Right & Bound);
cbn [eval set_var set_locals locals] in Left,Right;repeat rewrite FLOOKUP_UPDATE in Left,Right;cbn in Left,Right;injection Left as <-;injection Right as <-.
budget_comparison Regular;budget_comparison Storage.
rewrite selected_nat in *.
rewrite word_sub_w2n in * by (apply WORD_LS;assumption).
change (w2n (n2w 16777216:word 64)) with 16777216 in *;lia.
Qed.
End Qz1d2.

Module Qz1d3.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qz1d2 Qzb Qzf Qzd.
Open Scope N_scope.

Fixpoint bindings_named (key:mlstring) (p:prog 64) : list (mlstring * list (exp 64)) :=
match p with
| Seq a b|If _ a b=>bindings_named key a ++ bindings_named key b
| Dec _ _ _ b|While _ b=>bindings_named key b
| panLang.Call (Some (_,Some(_,(_,b)))) _ _=>bindings_named key b
| DecCall k _ f es b=>if decide(k=key) then (f,es)::bindings_named key b else bindings_named key b
| _=>[] end.

Definition regular_args : list (exp 64) :=
[Op Sub [Var Local (strlit "used_before_refund");Var Local (strlit "tx_state_gas_nat")];
RField 2 (Var Local (strlit "intrinsic"))].






(** Rows carry the evaluations of the maximum that the guest uses to
    accumulate regular gas. The four totals are pre-refund gas, its
    non-state portion, regular gas charged, and state gas charged. *)
Inductive gas_rows {F} : N -> N -> N -> N -> Prop :=
| no_charges : gas_rows 0 0 0 0
| add_charge (s t:state 64 F) before state_gas floor args p ls sh charged gross work regular storage :
has_word s (strlit "used_before_refund") before ->
has_word s (strlit "tx_state_gas_nat") state_gas ->
eval s (RField 2 (Var Local (strlit "intrinsic")))=Some(ValWord floor) ->
extra.OPT_MMAP (eval s) regular_args=Some args ->
lookup_code guest_table (strlit "max") args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return (ValWord charged)),t) ->
gas_rows gross work regular storage ->
gas_rows (w2n before+gross) ((w2n before-w2n state_gas)+work)
(w2n charged+regular) (w2n state_gas+storage).
End Qz1d3.

Module Qz1d4.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzf Qzb Qzb0 Qzc4 Qz9c Qzb4 Qza8 Qz99 Qz1d2 Qz1d3 Qz9d Qz12c Qza1 Qza2.
Open Scope N_scope.

Definition accumulate offset key :=
Store (gas_addr (strlit "bo") offset) (Op Add [gas_load (strlit "bo") offset; Var Local key]).



Fixpoint find_binding (key:mlstring) (p:prog 64) : option (prog 64) :=
match p with
| DecCall k _ _ _ b=>if decide(k=key) then Some p else find_binding key b
| Dec _ _ _ b | Seq _ b=>find_binding key b
| _=>None end.













(** One evaluation supplies both the accounting row and the two updated
    hardware words, before the receipt and log routines execute. *)
End Qz1d4.

Module Qz1d5.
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
Import Qzb Qz1d2 Qzd Qzf Qz1d0 Qz1d4.
Open Scope N_scope.

Definition loc k : exp 64 := Var Local (strlit k).
Definition sub x y : exp 64 := Op Sub [x;y].
Definition split_launch tail :=
Dec (strlit "execution_gas") One (sub (loc "gas") (loc "intrinsic_gas"))
(Dec (strlit "regular_budget") One (sub (Const(n2w 16777216)) (RField 0 (loc "intrinsic")))
(DecCall (strlit "mgas") One (strlit "min") [loc "regular_budget";loc "execution_gas"]
(Dec (strlit "reservoir") One (sub (loc "execution_gas") (loc "mgas")) tail))).
Definition launch_tail := match find_binding (strlit "mgas") (function_body guestFn_process_transaction) with
| Some(DecCall _ _ _ _ (Dec _ _ _ tail))=>tail | _=>Skip end.
Fixpoint declaration_named (key:mlstring) (p:prog 64) : option (prog 64) :=
match p with Dec k _ _ b=>if decide(k=key) then Some p else declaration_named key b
| DecCall _ _ _ _ b|Seq _ b=>declaration_named key b | _=>None end.



Lemma min_execution {F} (s:state 64 F) a b :
has_word s (strlit "a") a -> has_word s (strlit "b") b ->
evaluate(function_body guestFn_min,s)=(Some(panSem.Return(ValWord(select_word true a b))),empty_locals s).
Proof.
intros A B;unfold function_body;cbn [guestFn_min body].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite A,B.
cbn [ValWord word_cmp];rewrite word_lo_w2n;unfold select_word.
destruct (w2n a <? w2n b);cbn;rewrite ?A,?B;reflexivity.
Qed.

Definition regular_start (gas intrinsic regular:word 64) :=
select_word true (n2w 16777216-regular)%w (gas-intrinsic)%w.
Definition bank_start (gas intrinsic regular:word 64) :=
((gas-intrinsic)-regular_start gas intrinsic regular)%w.



(** Entering the tail is independent of how that tail eventually exits. *)
Theorem reached_split {F} (s:state 64 F) tail gas intrinsic regular :
code s=guest_table -> clock s<>0 -> has_word s (strlit "gas") gas ->
has_word s (strlit "intrinsic_gas") intrinsic ->
eval s (RField 0 (loc "intrinsic"))=Some(ValWord regular) ->
exists u,reached (split_launch tail) s tail u /\
has_word u (strlit "mgas") (regular_start gas intrinsic regular) /\
has_word u (strlit "reservoir") (bank_start gas intrinsic regular).
Proof.
intros C Clock G I Reg.
set (exec:=(gas-intrinsic)%w).
set (budget:=(n2w 16777216-regular)%w).
set (s1:=set_var (strlit "execution_gas") (ValWord exec) s).
set (s2:=set_var (strlit "regular_budget") (ValWord budget) s1).
set (ls:=FEMPTY |+ (strlit "a",ValWord budget) |+ (strlit "b",ValWord exec)).
set (entry:=set_locals ls (dec_clock s2)).
set (s3:=set_var (strlit "mgas") (ValWord(regular_start gas intrinsic regular)) (set_locals (locals s2) (empty_locals entry))).
set (s4:=set_var (strlit "reservoir") (ValWord(bank_start gas intrinsic regular)) s3).
assert (Exec:eval s (sub (loc "gas") (loc "intrinsic_gas"))=Some(ValWord exec))
by (cbn [sub loc eval extra.OPT_MMAP];rewrite G,I;reflexivity).
assert (R:eval s1 (RField 0 (loc "intrinsic"))=Some(ValWord regular)).
{ unfold loc,s1;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Reg. }
assert (Budget:eval s1 (sub (Const(n2w 16777216)) (RField 0 (loc "intrinsic")))=Some(ValWord budget)).
{ remember (RField 0 (loc "intrinsic")) as e in R|-*;cbn [sub eval extra.OPT_MMAP];rewrite R;reflexivity. }
assert (Args:extra.OPT_MMAP (eval s2) [loc "regular_budget";loc "execution_gas"]=Some[ValWord budget;ValWord exec])
by (unfold s2,s1,loc;cbn [extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (Call:entry_call s2 (strlit "min") [loc "regular_budget";loc "execution_gas"] (function_body guestFn_min) ls One).
{ exists [ValWord budget;ValWord exec];split;[exact Args|];split;[|exact Clock].
unfold lookup_code;change (code s2) with (code s);change (strlit "min") with (select_name true);rewrite C,(select_lookup true);match goal with |-context [bool_decide ?P]=>assert (Yes:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite Yes end;reflexivity. }
assert (Run:evaluate(function_body guestFn_min,entry)=
(Some(panSem.Return(ValWord(regular_start gas intrinsic regular))),empty_locals entry)).
{ apply min_execution;unfold has_word,entry,ls;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert (Bank:eval s3 (sub (loc "execution_gas") (loc "mgas"))=Some(ValWord(bank_start gas intrinsic regular)))
by (unfold s3,s2,s1;cbn [sub loc eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
exists s4;split.
- unfold split_launch; eapply reached_child;[|exact (dec_run _ _ _ tail s3 _ Bank eq_refl)].
eapply reached_child;[|exact (continuation_run _ _ _ _ _ s2 _ ls _ _ _ Call Run eq_refl eq_refl)].
eapply reached_child;[|exact (dec_run _ _ _ _ s1 _ Budget eq_refl)].
eapply reached_child;[apply reached_root|exact (dec_run _ _ _ _ s _ Exec eq_refl)].
- unfold has_word,s4,s3;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz1d5.

Module Qz1d6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz128 Qzc7.
Local Opaque evaluate.
Import Qza1 Qz15e Qz15c Qz15d Qzd9 Qz166.
Import Qz167 Qz93.
Inductive local_info := Typed (sh:shape) | ExactWord (w:word 64) | EitherWord (a b:word 64).
Definition info_holds (i:local_info) (value:v 64) := match i with
| Typed sh=>shape_of value=sh | ExactWord w=>value=ValWord w
| EitherWord a b=>value=ValWord a \/ value=ValWord b end.
Definition matches_locals {F} (s:state 64 F) (env:fmap mlstring local_info) :=
forall key i, FLOOKUP env key=Some i -> exists value,FLOOKUP (locals s) key=Some value /\ info_holds i value.
Lemma bind_info {F} (s t:state 64 F) env key v i : matches_locals s env -> info_holds i v ->
matches_locals (set_var key v (set_locals (locals s) t)) (env |+ (key,i)).
Proof.
intros Old I k j;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct (decide _) as [->|diff];[intros [= <-];eauto|apply Old].
Qed.
Lemma typed_bind_cont {F} key sh f args p (s t:state 64 F) out :
evaluate(DecCall key sh f args p,s)=(Some(panSem.Return out),t) ->
exists v (mid last:state 64 F),shape_of v=sh /\ code mid=code s /\
evaluate(p,set_var key v (set_locals (locals s) mid))=(Some(panSem.Return out),last) /\ memory_globals last=memory_globals t.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] mid] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [Shape _];apply bool_decide_spec in Shape.
destruct (evaluate(p,_)) as [r last] eqn:R;intros [= -> <-];do 3 eexists;split;[exact Shape|split;[exact (evaluate_code_invariant _ _ _ _ B)|split;[exact R|reflexivity]]].
Qed.
Definition fee_reached {F} (rest:prog 64) (s t:state 64 F) out :=
exists (entry last:state 64 F) access vz mem delta,
code entry=code s /\ (access=n2w 100 \/ access=n2w 3000) /\ has_word entry (strlit "access_cost") access /\
has_word entry (strlit "vz") vz /\ FLOOKUP (locals entry) (strlit "x")=Some(panSem.RStruct [ValWord mem;ValWord delta]) /\
evaluate(fee_region rest,entry)=(Some(panSem.Return out),last) /\ memory_globals last=memory_globals t.
Definition reaches_from {F} (env:fmap mlstring local_info) p rest :=
forall (s t:state 64 F) out,matches_locals s env -> evaluate(p,s)=(Some(panSem.Return out),t) -> fee_reached rest s t out.
Lemma reach_transport {F} (s t u z:state 64 F) rest out :
code u=code s -> memory_globals t=memory_globals z -> fee_reached rest u t out -> fee_reached rest s z out.
Proof.
intros C Eq (entry & last & a & vz & m & d & Ce & Facts).
exists entry,last,a,vz,m,d;rewrite <-C,<-Eq;auto.
Qed.
Lemma reach_call {F} env key sh f args q rest : @reaches_from F (env |+ (key,Typed sh)) q rest ->
@reaches_from F env (DecCall key sh f args q) rest.
Proof.
intros IH s t out M Run;destruct (typed_bind_cont _ _ _ _ _ _ _ _ Run) as (v & mid & last & shape & C & Next & Data).
eapply (reach_transport s last _ t rest out);[exact C|exact Data|].
exact (IH _ _ _ (bind_info s mid env key v (Typed sh) M shape) Next).
Qed.
Lemma reach_decl {F} env key sh e q rest i :
(forall (s:state 64 F) v,eval s e=Some v -> shape_of v=sh -> info_holds i v) ->
@reaches_from F (env |+ (key,i)) q rest -> @reaches_from F env (Dec key sh e q) rest.
Proof.
intros info IH s t out M Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s e) as [v|] eqn:V;[|discriminate Run].
destruct (bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate Run].
destruct (evaluate(q,_)) as [r u] eqn:Next;injection Run as -> <-.
eapply (reach_transport s u _ _ rest out);[reflexivity|reflexivity|].
exact (IH _ _ _ (bind_info s s env key v i M (info s v V (eq_sym Shape))) Next).
Qed.

Lemma reach_guard {F} env g tag arg q rest : @reaches_from F env q rest ->
@reaches_from F env (Seq (If g (Raise tag arg) panLang.Skip) q) rest.
Proof.
intros IH s t out M Run;destruct (after_raise_guard _ _ _ _ _ _ _ Run) as [_ Tail];exact (IH s t out M Tail).
Qed.
Lemma reach_select {F} env key g a b q rest :
FLOOKUP env key=Some(ExactWord a) -> @reaches_from F (env |+ (key,EitherWord a b)) q rest ->
@reaches_from F env (Seq (If g (Assign Local key (panLang.Const b)) panLang.Skip) q) rest.
Proof.
intros Known IH s t out M Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run;destruct (eval s g) as [[[v]| | ]|];try discriminate Run.
destruct (bool_decide _) eqn:Z;cbn [negb] in Run.
- rewrite (evaluate_eqn panLang.Skip) in Run;apply (IH s t out);[|exact Run].
intros k j;rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|diff];[|apply M].
intros [= <-];destruct (M _ _ Known) as (x & K & ->);exists (ValWord a);split;auto;left;reflexivity.
- rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run;destruct (is_valid_value _ _ _ _);try discriminate Run.
exact (IH _ t out (bind_info s s env key (ValWord b) (EitherWord a b) M (or_intror eq_refl)) Run).
Qed.
Lemma shaped_one (x:v 64) : shape_of x=One -> exists w,x=ValWord w.
Proof. destruct x as [[w]| | ];cbn [shape_of];try discriminate;intros _;exists w;reflexivity. Qed.
Lemma shaped_pair (x:v 64) : shape_of x=Comb [One;One] -> exists a b,x=panSem.RStruct [ValWord a;ValWord b].
Proof.
destruct x as [w|xs|nm fs];try discriminate;destruct xs as [|a [|b [|c rest]]];try discriminate.
cbn [shape_of list.MAP];intros [= A B];destruct (shaped_one _ A) as [u ->],(shaped_one _ B) as [v ->];eauto.
Qed.
Lemma reach_fee {F} env rest :
FLOOKUP env (strlit "access_cost")=Some(EitherWord (n2w 100) (n2w 3000)) ->
FLOOKUP env (strlit "vz")=Some(Typed One) ->
FLOOKUP env (strlit "x")=Some(Typed (Comb [One;One])) ->
@reaches_from F env (fee_region rest) rest.
Proof.
intros A V X s t out M Run;destruct (M _ _ A) as (access & L & RA),(M _ _ V) as (vz & K & SV),(M _ _ X) as (pair & P & SP).
destruct (shaped_one _ SV) as [w ->],(shaped_pair _ SP) as (m & d & ->).
destruct RA as [->| ->];[exists s,t,(n2w 100),w,m,d|exists s,t,(n2w 3000),w,m,d];repeat split;auto.
Qed.
Ltac check_fee_path :=
lazymatch goal with
| |- @reaches_from _ _ (Dec (strlit "transfer_cost") _ _ _) _ =>apply reach_fee;vm_compute;reflexivity
| |- @reaches_from _ _ (Dec _ _ (panLang.Const ?w) _) _=>eapply reach_decl with (i:=ExactWord w);[intros ? ? [= <-] _;reflexivity|check_fee_path]
| |- @reaches_from _ _ (Dec _ ?sh _ _) _=>eapply reach_decl with (i:=Typed sh);[intros ? ? _ H;exact H|check_fee_path]
| |- @reaches_from _ _ (DecCall _ _ _ _ _) _=>apply reach_call;check_fee_path
| |- @reaches_from _ _ (Seq (If _ (Raise _ _) _) _) _=>apply reach_guard;check_fee_path
| |- @reaches_from _ _ (Seq (If _ (Assign _ _ _) _) _) _=>apply reach_select with (a:=n2w 100);[vm_compute;reflexivity|check_fee_path]
end.
End Qz1d6.

Module Qz1d7.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition log_base_expr : exp 64:=Op Add [Const(n2w 375);Panop Mul [Const(n2w 375);Var Local(strlit "ntopics")]].




Lemma add_sat_call_floor {F} (s t:state 64 F) a b pc ls sh v :
code s=guest_table ->lookup_code (code s) (strlit "add_sat") [ValWord a;b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n a<=w2n w.
Proof.
intros C L Run.
assert (Fn:FLOOKUP guest_table (strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eapply sat_lower;[|exact Run];unfold has_word;change (FLOOKUP ((FEMPTY |+ (strlit "a",ValWord a)) |+ (strlit "b",b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition dynamic_log_fee : prog 64 :=
If (Cmp NotEqual (RField 1 (Var Local(strlit "dc"))) (Const(n2w 0)))
(Assign Local(strlit "cost") (Const(n2w 18446744073709551615)))
(Call (Some(Some(Local,strlit "cost"),None)) (strlit "add_sat") [Var Local(strlit "cost");RField 0 (Var Local(strlit "dc"))]).



Definition log_fee_region rest :=
DecCall (strlit "cost") One (strlit "add_sat") [log_base_expr;RField 0 (Var Local(strlit "x"))]
(Seq dynamic_log_fee (Seq (Call (Some(None,None)) (strlit "charge_gas") [Var Local(strlit "cost")]) rest)).
Definition log_post_charge:=match function_body guestFn_op_log with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (Seq _ rest))))))))=>rest
| _=>panLang.Skip end.


Lemma charge_balance_read {F} (s t:state 64 F) ret :
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists ev before,FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) /\
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) /\ gas_cell s ev 64=panSem.Word before.
Proof.
intro E;destruct (returned_decl _ _ _ _ _ _ _ E) as (v & u & Read & _).
change (eval s (gas_load (strlit "ev") 64)=Some v) in Read.
destruct (FLOOKUP (globals s) (strlit "ev")) as [[[ev]| | ]|] eqn:G;try solve [cbn [gas_load gas_addr eval extra.OPT_MMAP] in Read;rewrite G in Read;discriminate Read].
exists ev;pose proof (gas_address_eval s _ ev 64 G) as A.
unfold gas_load in Read;cbn [eval] in Read;rewrite A in Read;cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct (classical_dec _) in Read;try discriminate Read.
destruct (memory s (ev+n2w 64)%w) as [before] eqn:B;exists before;split;[reflexivity|split;[|exact B]].
unfold gas_load;cbn [eval];rewrite A;cbn [ValWord mem_load mem_load_f is_wf_shape];destruct (classical_dec _);[rewrite B;reflexivity|contradiction].
Qed.
End Qz1d7.

Module Qz1d8.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Definition depth_field key:=panLang.Load One (Qzb.increment key (n2w 128)):exp 64.
Lemma child_depth_guard {F} (s:state 64 F) key msg :
has_word s key msg ->
eval s (Cmp Lower (Const(n2w 1024)) (depth_field key))=Some(ValWord(n2w 0)) ->
exists depth,gas_cell s msg 128=panSem.Word depth /\ w2n depth<=1024.
Proof.
intros K G;destruct (cmp_lower_false _ _ _ G) as (c & depth & [= <-] & Read & Bound).
exists depth;split;[exact (read_cell_word _ _ _ _ (Qzb.increment_eval s _ _ _ K) Read)|exact Bound].
Qed.


Definition child_prelude:=match function_body guestFn_start_child with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition frame_open_lookup :
FLOOKUP guest_table (strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1d8.

Module Qz1d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8.
Import Qzb1 Qze9 Qze5 Qzdf Qzb3 Qzac Qz77 Qzad Qz22 Qzbf.
Import Qzea Qze4 Qzd1 Qzd0 Qze0 Qz118 Qzaf Qzb2.
Import Qz171.
Lemma after_cleanup_call {F} dst f args eid key cleanup cleanup_args tail (s t:state 64 F) out :
evaluate(Seq (panLang.Call (Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key cleanup cleanup_args)))) f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z, lookup_code (code s) f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v (set_locals (locals s) z))=(Some(panSem.Return out),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate E].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:R;[destruct res|];try discriminate E.
- destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct (bool_decide _);[destruct (FLOOKUP _ _)|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(releasing_handler _ _ _ _,?entry)]=>set (handler:=entry) in * end.
destruct (evaluate(releasing_handler _ _ _ _,handler)) as [[r|] u] eqn:H;[injection E as -> ->|].
all:exfalso;eapply releasing_handler_exit;[exact H|exact I].
Qed.
Lemma return_local_state {F} key (s t:state 64 F) v :
evaluate(panLang.Return (Var Local key),s)=(Some(panSem.Return v),t) -> t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval _ _);[destruct (_<=?_)|];intros H;try discriminate H;injection H as _ <-;reflexivity. Qed.

Lemma mpt_wrapper_frame {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
frame_on_return s (function_body guestFn__decode_witness_node_mpt) fp.
Proof.
intros M P O v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply return_local_state in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact (witness_decoder_frame entry hp fp sp M P O _ _ Run) end.
Qed.

Lemma witness_node_restores {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
exists hp',arena_pointers t hp' fp sp /\ ordered_arenas hp' fp sp.
Proof.
intros M Ptr Ord E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct (mpt_wrapper_frame entry hp fp sp M Ptr Ord _ _ Run)
as (hp' & sp' & Pp & Op) end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.
exists hp';split.
- change (arena_pointers done0 hp' fp sp);destruct Pp as (H & P & _);unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- destruct Op as (Base & Limit & _ & _ & _ & Ah & _);destruct Ord as (_ & _ & Low & Order & Hi & _ & Af & As).
destruct Pp as (_ & _);unfold ordered_arenas in *;repeat split;assumption || tauto.
Qed.
End Qz1d9.

Module Qz1da.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Definition message_program:=match function_body guestFn_child_message with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Fixpoint after_stores (n:nat) (p:prog 64) :=match n,p with S k,Seq (Store _ _) q=>after_stores k q|_,_=>p end.
Definition depth_program:=after_stores 13 message_program.
Definition message_slot off:=Qzb.increment (strlit "m") (n2w off).
Definition static_fields:=match depth_program with Seq _ (Seq _ (Dec _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Definition protected_field (m addr:word 64) (offsets:list N):=
forall k,List.In k offsets -> addr<>(m+n2w k)%w.

Lemma local_store_frame {F} (s t:state 64 F) m key val off :
has_word s (strlit "m") m -> has_word s key val ->
evaluate(Store (message_slot off) (Var Local key),s)=(None,t) ->
locals t=locals s /\ gas_cell t m off=panSem.Word val /\
forall a,a<>(m+n2w off)%w -> memory t a=memory s a.
Proof.
intros M V E;destruct (store_keeps_bindings _ _ _ _ E) as (Loc & _).
split;[exact Loc|];exact (proj2(stored_word s t (message_slot off) (Var Local key) _ val (increment_eval s _ _ _ M) V E)).
Qed.
Lemma static_fields_frame {F} (s t:state 64 F) m stat disable ret :
has_word s (strlit "m") m -> has_word s (strlit "stat") stat -> has_word s (strlit "disable_pre") disable ->
evaluate(static_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\ forall a,protected_field m a [144;152;160;168] -> memory t a=memory s a.
Proof.
intros M S D E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & Tail).
destruct (local_store_frame _ _ _ _ _ 144 M S Put) as (Lu & _ & U).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Put1 & Tail1).
assert (Mu:has_word u (strlit "m") m) by (unfold has_word;rewrite Lu;exact M).
pose proof (copy_slot_other _ _ _ _ _ (increment_eval u _ _ (n2w 152) Mu) Put1) as V.
destruct (store_keeps_bindings _ _ _ _ Put1) as (Lv & _).
destruct (return_after_store _ _ _ _ _ _ Tail1) as (w & Put2 & Tail2).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Lv;exact Mu).
pose proof (copy_slot_other _ _ _ _ _ (increment_eval v _ _ (n2w 160) Mv) Put2) as W.
destruct (store_keeps_bindings _ _ _ _ Put2) as (Lw & _).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Put3 & End).
assert (Mw:has_word w (strlit "m") m) by (unfold has_word;rewrite Lw;exact Mv).
assert (Dw:has_word w (strlit "disable_pre") disable) by (unfold has_word;rewrite Lw,Lv,Lu;exact D).
destruct (local_store_frame _ _ _ _ _ 168 Mw Dw Put3) as (Lz & _ & Z).
pose proof (returned_expression _ _ _ _ End) as R;change (FLOOKUP (locals z) (strlit "m")=Some ret) in R;rewrite Lz,Mw in R;injection R as <-.
apply return_local_state in End;subst t;split;[reflexivity|];intros a P.
change (memory z a=memory s a);rewrite Z,W,V,U by (apply P;cbn;auto);reflexivity.
Qed.
Lemma depth_transfer_return {F} (s t:state 64 F) m parent transfer static disable ret :
has_word s (strlit "m") m -> has_word s (strlit "pm") parent ->
has_word s (strlit "transfer") transfer -> has_word s (strlit "is_static") static ->
has_word s (strlit "disable_pre") disable ->
evaluate(depth_program,s)=(Some(panSem.Return ret),t) ->
exists d,gas_cell s parent 128=panSem.Word d /\ ret=ValWord m /\
gas_cell t m 128=panSem.Word(d+n2w 1)%w /\gas_cell t m 136=panSem.Word transfer /\
forall a,protected_field m a [128;136;144;152;160;168] -> memory t a=memory s a.
Proof.
intros M P T S D E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Write & Tail).
destruct (stored_value _ _ _ _ Write) as (val & V).
destruct (addition_inputs _ _ _ _ V) as (d & one & Read & [= <-] & ->).
pose proof (read_cell_word _ _ _ _ (increment_eval s _ _ (n2w 128) P) Read) as Old.
destruct (stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 128) M) V Write) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Write) as (Lu & _).
assert (Mu:has_word u (strlit "m") m) by (unfold has_word;rewrite Lu;exact M).
assert (Tu:has_word u (strlit "transfer") transfer) by (unfold has_word;rewrite Lu;exact T).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Put & Tail1).
destruct (local_store_frame _ _ _ _ _ 136 Mu Tu Put) as (Lv & Sent & Vfr).
destruct (returned_decl _ _ _ _ _ _ _ Tail1) as (st & last & Init & Body & ->).
change (FLOOKUP (locals v) (strlit "is_static")=Some st) in Init;rewrite Lv,Lu,S in Init;injection Init as <-.
set (entry:=set_var (strlit "stat") (ValWord static) v) in *.
assert (Me:has_word entry (strlit "m") m /\ has_word entry (strlit "stat") static /\ has_word entry (strlit "disable_pre") disable)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv,Lu;repeat split;assumption || reflexivity).
destruct Me as (Me & Se & De).
assert (Result:exists k (z:state 64 F),has_word z (strlit "m") m /\ has_word z (strlit "stat") k /\ has_word z (strlit "disable_pre") disable /\ memory z=memory v /\ evaluate(static_fields,z)=(Some(panSem.Return ret),last)).
{ rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct (eval entry _) as [[[flag]| | ]|] in Body;try discriminate Body;destruct (negb _) in Body.
- rewrite (evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body;destruct (is_valid_value _ _ _ _) in Body;[|discriminate Body].
exists (n2w 1),(set_var (strlit "stat") (ValWord(n2w 1)) entry);repeat split;try exact Body;try reflexivity;
unfold has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Body;exists static,entry;repeat split;assumption || reflexivity. }
destruct Result as (k & z & Mz & Kz & Dz & Mem & B).
destruct (static_fields_frame _ _ _ _ _ _ Mz Kz Dz B) as (Ret & Frame).
exists d;split;[exact Old|split;[exact Ret|]];
split.
- change (memory last (m+n2w 128)%w=panSem.Word(d+n2w 1)%w);rewrite Frame,Mem,Vfr;[exact New|frame_offsets|intros i [<-|[<-|[<-|[<-|[]]]]];frame_offsets].
- split;[|intros a Free].
+ change (memory last (m+n2w 136)%w=panSem.Word transfer);rewrite Frame,Mem;[exact Sent|intros i In;cbn in In;repeat destruct In as [<-|In];try contradiction;frame_offsets].
+ change (memory last a=memory s a);rewrite Frame,Mem,Vfr,Other;try reflexivity;try (apply Free;cbn;auto 8).
intros i InTail;apply Free;right;right;exact InTail.
Qed.
Lemma depth_program_return {F} (s t:state 64 F) m parent transfer static disable ret :
has_word s (strlit "m") m -> has_word s (strlit "pm") parent ->
has_word s (strlit "transfer") transfer -> has_word s (strlit "is_static") static ->
has_word s (strlit "disable_pre") disable ->
evaluate(depth_program,s)=(Some(panSem.Return ret),t) ->
exists d,gas_cell s parent 128=panSem.Word d /\ ret=ValWord m /\
gas_cell t m 128=panSem.Word(d+n2w 1)%w /\
forall a,protected_field m a [128;136;144;152;160;168] -> memory t a=memory s a.
Proof.
intros M P T S D E;destruct(depth_transfer_return s t m parent transfer static disable ret M P T S D E)
as (d & Old & Ret & Depth & _ & Rest);exists d;auto.
Qed.
End Qz1da.

Module Qz1db.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz1d5 Qz1da Qz12c Qzb4 Qzb Qzc4 Qz1d0 Qz9d.
Open Scope N_scope.
Definition funding_locals:=map strlit ["mgas";"reservoir"].
Definition starts_message_gas (p:prog 64) :=
match p with Seq (Store (Op Add [Var Local base;Const off]) (Var Local k)) _ =>
bool_decide(base=strlit "m") && (w2n off=?40) && bool_decide(k=strlit "mgas")
| _=>false end.
Definition root_stores tail := Seq (Store (message_slot 40) (loc "mgas"))
(Seq (Store (message_slot 48) (loc "reservoir")) tail).
Definition root_after_stores := match prefix_target starts_message_gas funding_locals launch_tail with
|Some (Seq _ (Seq _ tail))=>tail | _=>Skip end.



Lemma local_address_base {F} (s:state 64 F) key off rhs t :
evaluate(Store (increment key off) rhs,s)=(None,t) ->
exists m,has_word s key m.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body increment eval extra.OPT_MMAP].
destruct (FLOOKUP (locals s) key) as [[[m]|vs|tag vs]|] eqn:V;try discriminate.
intros;exists m;exact V.
Qed.

Example launch_to_stores_with_gas:prefix_target starts_message_gas (funding_locals++[strlit "gas"]) launch_tail=Some(root_stores root_after_stores).
Proof. reflexivity. Qed.
Theorem root_funding_with_local_gas {F} root (start s t:state 64 F) reg bank ret :
reached root start launch_tail s -> has_word s (strlit "mgas") reg ->
has_word s (strlit "reservoir") bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) m,reached root start root_after_stores u /\
FLOOKUP(locals u)(strlit "gas")=FLOOKUP(locals s)(strlit "gas") /\
has_word u (strlit "m") m /\ gas_cell u m 40=panSem.Word reg /\
gas_cell u m 48=panSem.Word bank /\ evaluate(root_after_stores,u)=(Some(panSem.Return ret),last).
Proof.
intros R Reg Bank E;destruct (checked_prefix _ _ _ _ launch_to_stores_with_gas _ _ _ _ _ R E)
as (v & last & Reach & Slots & Run).
destruct (return_after_store _ _ _ _ _ _ Run) as (x & First & More).
destruct (return_after_store _ _ _ _ _ _ More) as (u & Second & End).
destruct (local_address_base _ _ _ _ _ First) as (m & M).
assert (G:has_word v (strlit "mgas") reg) by (unfold has_word;rewrite (Slots _ (or_introl eq_refl));exact Reg).
assert (B:has_word v (strlit "reservoir") bank) by (unfold has_word;rewrite (Slots _ (or_intror (or_introl eq_refl)));exact Bank).
destruct (local_store_frame _ _ _ _ _ _ M G First) as (L & Gas & _).
assert (Mx:has_word x (strlit "m") m) by (unfold has_word;rewrite L;exact M).
assert (Bx:has_word x (strlit "reservoir") bank) by (unfold has_word;rewrite L;exact B).
destruct (local_store_frame _ _ _ _ _ _ Mx Bx Second) as (L' & Reservoir & Other).
assert (D:(m+n2w 40)%w<>(m+n2w 48)%w) by (intro Eq;apply (proj1(offset_equal m 40 48 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate).
exists u,last,m;split.
- eapply reached_child;[eapply reached_child;[exact Reach|exact (seq_right_run _ _ _ _ First)]|exact (seq_right_run _ _ _ _ Second)].
- split;[rewrite L',L;exact(Slots _ (or_intror(or_intror(or_introl eq_refl))))|].
split;[unfold has_word;rewrite L';exact Mx|];split;[unfold gas_cell;rewrite Other by exact D;exact Gas|auto].
Qed.
Theorem root_funding_written {F} root (start s t:state 64 F) reg bank ret :
reached root start launch_tail s -> has_word s (strlit "mgas") reg ->
has_word s (strlit "reservoir") bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) m,reached root start root_after_stores u /\
has_word u (strlit "m") m /\ gas_cell u m 40=panSem.Word reg /\
gas_cell u m 48=panSem.Word bank /\ evaluate(root_after_stores,u)=(Some(panSem.Return ret),last).
Proof.
intros R G B E;destruct(root_funding_with_local_gas _ _ _ _ _ _ _ R G B E)
as (u & last & m & Site & _ & Ptr & Reg & Bank & End_).
exists u,last,m;auto.
Qed.

Import Qzb0 Qz1d4 Qzf Qzd.
Definition process_message_binding (p:prog 64) :=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "process_message_call") | _=>false end.
Definition message_continuation := match find_binding (strlit "out") root_after_stores with
|Some(DecCall _ _ _ _ tail)=>tail | _=>Skip end.
Definition invoke_message := DecCall (strlit "out") One (strlit "process_message_call")
[loc "m"] message_continuation.
Example constructed_message_call :
prefix_target process_message_binding [strlit "m"] root_after_stores=Some invoke_message.
Proof. reflexivity. Qed.
Lemma reached_code {F} root (s:state 64 F) p t : reached root s p t -> code t=code s.
Proof.
intros R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
first [eapply evaluate_code_invariant;eassumption|
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact (evaluate_code_invariant _ _ _ _ E) end].
Qed.
Theorem funded_message_invocation {F} (s t:state 64 F) reg bank ret :
code s=guest_table -> has_word s (strlit "mgas") reg -> has_word s (strlit "reservoir") bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists (funded caller entry done_:state 64 F) m out,
reached launch_tail s root_after_stores funded /\
gas_cell funded m 40=panSem.Word reg /\ gas_cell funded m 48=panSem.Word bank /\
reached root_after_stores funded invoke_message caller /\
has_word caller (strlit "m") m /\ has_word entry (strlit "msg") m /\
memory entry=memory caller /\
evaluate(function_body guestFn_process_message_call,entry)=(Some(panSem.Return out),done_).
Proof.
Local Opaque launch_tail root_after_stores invoke_message guest_table.
intros C G B Run.
destruct (root_funding_written _ _ _ _ _ _ _ (reached_root _ s) G B Run)
as (funded & last & m & R & M & Gas & Bank & More).
destruct (checked_prefix _ _ _ _ constructed_message_call _ _ _ _ _ (reached_root _ funded) More)
as (caller & last' & Reach & Slots & Bind).
assert (Mc:has_word caller (strlit "m") m) by (unfold has_word;rewrite (Slots _ (or_introl eq_refl));exact M).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & out & z & rest & Args & L & Call & _).
cbn [extra.OPT_MMAP loc eval] in Args;rewrite Mc in Args;injection Args as <-.
rewrite (reached_code _ _ _ _ Reach),(reached_code _ _ _ _ R),C in L.
assert (Fn:FLOOKUP guest_table (strlit "process_message_call")=Some([(strlit "msg",One)],(function_body guestFn_process_message_call,One)))
by (vm_compute;reflexivity).
Local Opaque guestFn_process_message_call function_body evaluate.
unfold lookup_code in L. rewrite Fn in L. destruct (_ && _)%bool in L;[|discriminate L]. injection L as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>exists funded,caller,st,z,m,out end.
split;[exact R|];split;[exact Gas|];split;[exact Bank|];split;[exact Reach|];split;[exact Mc|].
split;[reflexivity|split;[reflexivity|exact Call]].
Qed.
End Qz1db.

Module Qz1dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz137 Qz1d5 Qzb Qz1d2 Qzf Qza1 Qza2 Qz101 Qzed.
Open Scope N_scope.

Lemma validation_read_only {F} : @preserves_call F (strlit "validate_transaction").
Proof.
set (env:=fold_left read_grant (map strlit ["u256_fits_word";"validate_transaction"]) intrinsic_reads).
assert (Base:@read_env F intrinsic_reads) by
(exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F))).
assert (Env:@read_env F env) by
(exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ Base)).
apply Env;vm_compute;reflexivity.
Qed.






Import Qz12c.
End Qz1dc.

Module Qz1dd.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Section Effects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition preserves_cell p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) -> memory t addr=memory s addr.
Definition cell_calls allow := forall f (vs:list(panSem.v 64)) p ls rt,allow f=true ->
lookup_code guest_table f vs=Some(p,(ls,rt)) -> preserves_cell p.
Hypothesis Code:code start=guest_table.
Lemma path_code p s:reached root start p s -> code s=guest_table.
Proof.
intros R;induction R;[exact Code|];rewrite <-IHR;destruct H;try reflexivity;
first [eapply evaluate_code_invariant;eassumption|
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact (evaluate_code_invariant _ _ _ _ E) end].
Qed.
Lemma cell_loop g b:preserves_cell b -> preserves_cell (While g b).
Proof.
intros Body s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;reflexivity].
destruct (negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert (Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (clock s=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B.
pose proof (Body _ _ _ (reached_child _ _ _ _ _ _ R (while_body_run _ _ _ _ G Nz C)) B) as D.
pose proof (evaluate_clock _ _ _ _ B) as L;change (clock u<=clock s-1) in L.
destruct o as [[]|];try solve [injection E as <- <-;exact D].
all:refine (eq_trans (IH (clock u) ltac:(lia) u eq_refl t r _ E) D);eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Fixpoint effect_body (special:prog 64->bool) (writes:exp 64->exp 64->bool) (allow:mlstring->bool) (p:prog 64) :=
if special p then true else match p with
| Skip|Assign _ _ _|Primitive _ _ _|Raise _ _|panLang.Return _=>true
| Store a e=>writes a e
| Seq a b|If _ a b=>effect_body special writes allow a && effect_body special writes allow b
| While _ b|Dec _ _ _ b=>effect_body special writes allow b
| Call None f _|Call (Some(None,None)) f _|Call (Some(Some(Local,_),None)) f _=>allow f
| DecCall _ _ f _ b=>allow f && effect_body special writes allow b
| _=>false end.
Lemma checked_effect_body special writes allow:cell_calls allow ->
(forall p,special p=true -> preserves_cell p) ->
(forall a e,writes a e=true -> preserves_cell (Store a e)) ->
forall p,effect_body special writes allow p=true -> preserves_cell p.
Proof.
intros Env Special Stores p;induction p;cbn [effect_body];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct (special cmd) eqn:Sp;[exact (Special cmd Sp)|] end;try discriminate Q;
try solve [apply cell_loop,IHp,Q|exact (Stores _ _ Q)].
all:intros st t r R E;pose proof (path_code _ _ R) as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [v|] eqn:V;[|injection E as <- <-;reflexivity];destruct (bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ (reached_child _ _ _ _ _ _ R (dec_run _ _ _ _ _ _ V S)) B).
- destruct v;destruct (eval st e);try destruct (is_valid_value _ _ _ _);injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[destruct (pan_primop _ _);[destruct (is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Q as [A B];destruct (evaluate(p1,st)) as [o u] eqn:L.
pose proof (IHp1 A _ _ _ (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) L) as D.
destruct o;[injection E as <- <-;exact D|];rewrite (IHp2 B _ _ _ (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ L)) E);exact D.
- apply Bool.andb_true_iff in Q as [A B];destruct (eval st e) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;reflexivity].
pose proof (reached_child _ _ _ _ _ _ R (branch_run _ p1 p2 _ _ G)) as BR.
destruct (negb _);[exact (IHp1 A _ _ _ BR E)|exact (IHp2 B _ _ _ BR E)].
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
all:destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
all:destruct (clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert (Entry:entry_call st m l pc ls sh) by (exists vs;auto).
all:rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:B.
all:pose proof (Env _ _ _ _ _ Q L _ _ _ (reached_child _ _ _ _ _ _ R (called_run _ _ _ _ _ _ _ Entry)) B) as D.
all:destruct o as [[]|];try solve [injection E as <- <-;exact D].
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in Q as [A B].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:V;[|injection E as <- <-;reflexivity].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call st m0 l pc ls sh) by (exists vs;auto).
rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:Run.
pose proof (Env _ _ _ _ _ A L _ _ _ (reached_child _ _ _ _ _ _ R (bound_run _ _ _ _ _ _ _ _ _ Entry)) Run) as D.
destruct o as [[]|];try solve [injection E as <- <-;exact D].
destruct (_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [o z] eqn:Body;injection E as <- <-.
exact (eq_trans (IHp B _ _ _ (reached_child _ _ _ _ _ _ R (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)) Body) D).
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;reflexivity];destruct (_ && _)%bool;injection E as <- <-;reflexivity.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Definition cell_body:=effect_body (fun _=>false).




End Effects.

Import Qz1d1.
Fixpoint checked_to_mark (mark:prog 64->bool) allow (p:prog 64) :=
if mark p then true else match p with
| Seq a b=>arithmetic_body allow a && checked_to_mark mark allow b
| Dec _ _ _ b=>checked_to_mark mark allow b
| DecCall _ _ f _ b=>allow f && checked_to_mark mark allow b
| _=>false end.
End Qz1dd.

Module Qz1de.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzd Qz95.
Open Scope N_scope.

Definition keeps_memory {F} (p:prog 64) := forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> memory t=memory s.
Lemma seq_memory {F} a b : @keeps_memory F a -> @keeps_memory F b -> @keeps_memory F (Seq a b).
Proof.
intros A B s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(a,s)) as [o u] eqn:First;destruct o;[injection E as <- <-;exact (A _ _ _ First)|].
rewrite (B _ _ _ E);exact (A _ _ _ First).
Qed.
Lemma shared_store_memory {F} k a e : @keeps_memory F (ShMemStore k a e).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s a) as [[[x]| | ]|],(eval s e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
unfold sh_mem_store in E;repeat match type of E with context [if ?b then _ else _]=>destruct b;try solve [injection E as <- <-;reflexivity] end;
destruct (ffi.call_FFI _ _ _ _);injection E as <- <-;reflexivity.
Qed.
Lemma zero_output_memory {F} f a b c : @keeps_memory F (ExtCall f a b c (panLang.Const(n2w 0))).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s a) as [[[x]| | ]|],(eval s b) as [[[y]| | ]|],(eval s c) as [[[z]| | ]|];try solve [injection E as <- <-;reflexivity].
change (w2n(n2w 0:word 64)) with 0 in E.
cbn [eval ValWord] in E.
match type of E with context [match ?read with Some _=>_ | None=>_ end]=>destruct read as [data|] end;try solve [injection E as <- <-;reflexivity].
change (w2n(n2w 0:word 64)) with 0 in E.
change (misc.read_bytearray z 0 (mem_load_byte (memory s) (memaddrs s) (be s))) with (Some ([]:list word8)) in E.
cbn iota in E;destruct (ffi.call_FFI (ffi s) (ffi.ExtCall f) data []) as [next bytes|out] eqn:Call.
all:try solve [injection E as <- <-;reflexivity].
pose proof (stack_removeProof.call_FFI_LENGTH _ _ _ _ _ _ Call) as Size.
destruct bytes;[injection E as <- <-;reflexivity|cbn [list.LENGTH] in Size;lia].
Qed.
Theorem trap_memory {F}:@keeps_memory F (function_body guestFn_trap_with).
Proof.
unfold function_body;cbn [guestFn_trap_with body];repeat apply seq_memory;
try apply shared_store_memory;try apply zero_output_memory.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (finite_map.FLOOKUP _ _);try solve [injection E as <- <-;reflexivity];destruct (eval s (Var Local (strlit "code")));try solve [injection E as <- <-;reflexivity];destruct (_ && _)%bool;injection E as <- <-;reflexivity.
Qed.
End Qz1de.

Module Qz1df.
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
Import Qzb Qz9d Qz9c Qzd6 Qzd.
Open Scope N_scope.

Definition fixed_offset (base:mlstring) (a:exp 64) : option N :=
match a with
|Var Local k=>if decide(k=base) then Some 0 else None
|Op Add [Var Local k;Const w]=>if decide(k=base) then Some(w2n w) else None
| _=>None end.
Lemma fixed_address {F} key a off (s:state 64 F) base :
fixed_offset key a=Some off -> has_word s key base -> eval s a=Some(ValWord(base+n2w off)%w).
Proof.
destruct a;cbn [fixed_offset];try discriminate.
- destruct v;try discriminate;destruct (decide _) as [->|];[|discriminate];intros [= <-] K;rewrite (proj1 WORD_ADD_0);exact K.
- destruct b;try discriminate;destruct l as [|x [|y rest]];try discriminate;destruct x;try discriminate;destruct v;try discriminate;destruct y;try discriminate;destruct rest;try discriminate.
destruct (decide _) as [->|];[|discriminate];intros [= <-] K;rewrite n2w_w2n;apply increment_eval,K.
Qed.

Definition scalar_rhs (e:exp 64) :=
match e with Op _ _|panLang.Shift _ _ _|Const _=>true|_=>false end.
Lemma scalar_rhs_value {F} e (s:state 64 F) v :
scalar_rhs e=true -> eval s e=Some v -> exists w,v=ValWord w.
Proof.
destruct e;cbn [scalar_rhs];try discriminate;intros _ E.
- injection E as <-;eauto.
- eapply op_returns_word;exact E.
- cbn [eval] in E;destruct (eval s e1) as [[[a]| | ]|],(eval s e2) as [[[b]| | ]|];try discriminate.
destruct (wordLang.word_sh _ _ _) in E;[injection E as <-;eauto|discriminate].
Qed.

(** A fixed sequence of scalar stores has a computable write footprint modulo the
    guest word size, including the prefix executed before a failed store. *)
Fixpoint fixed_stores (base:mlstring) (p:prog 64) : option (list N) :=
match p with
|Seq (Store a e) b=>match fixed_offset base a,fixed_stores base b with
|Some off,Some rest=>if scalar_rhs e then Some(off::rest) else None |_,_=>None end
|panLang.Return _=>Some [] | _=>None end.
Lemma fixed_stores_sound {F} key p offsets :
fixed_stores key p=Some offsets -> forall (s t:state 64 F) base addr r,
has_word s key base -> (forall i,List.In i offsets -> addr<>(base+n2w i)%w) ->
evaluate(p,s)=(r,t) -> memory t addr=memory s addr.
Proof.
revert offsets;induction p;intros offsets Q st t base addr r K Out E;try discriminate Q.
- destruct p1;try discriminate Q;cbn [fixed_stores] in Q.
destruct (fixed_offset key e) as [off|] eqn:A;[|discriminate].
destruct (fixed_stores key p2) as [rest|] eqn:Tail;[|discriminate].
destruct (scalar_rhs e0) eqn:S;[|discriminate];injection Q as <-.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(Store e e0,st)) as [res u] eqn:B.
assert (Frame:locals u=locals st /\ memory u addr=memory st addr).
{ rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite (fixed_address _ _ _ _ _ A K) in B.
destruct (eval st e0) as [v|] eqn:V;[|injection B as <- <-;auto].
destruct (scalar_rhs_value _ _ _ S V) as [w ->];cbn [ValWord flatten mem_stores] in B;unfold mem_store in B.
destruct (classical_dec _);[|injection B as <- <-;auto];injection B as <- <-;split;[reflexivity|].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _) as [Eq|];[exfalso;exact (Out off (or_introl eq_refl) (eq_sym Eq))|reflexivity]. }
destruct Frame as (Loc & M);destruct res;[injection E as <- <-;exact M|].
rewrite (IHp2 rest eq_refl u t base addr r);[exact M|unfold has_word;rewrite Loc;exact K|intros i In;apply Out;right;exact In|exact E].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Example digit_offsets : fixed_stores (strlit "p") (function_body guestFn_u256_to_digits)=Some [0;8;16;24;32;40;48;56].
Proof. reflexivity. Qed.

Import Qz8b Qz98.
Definition digit_clear key (n:N) : prog 64 :=
While (Cmp Lower (Var Local (strlit "i")) (Const(n2w n)))
(Seq (Store (indexed_address key (strlit "i") 8) (Const(n2w 0)))
(Assign Local (strlit "i") (increment (strlit "i") (n2w 1)))).

Lemma clear_digits_memory {F} key n (s t:state 64 F) addr r :
key<>strlit "i" -> n<dimword 64 ->
(forall base i,has_word s key base -> w2n i<n -> addr<>indexed_word base i 8) ->
evaluate(digit_clear key n,s)=(r,t) -> memory t addr=memory s addr.
Proof.
intros Different Small;unfold digit_clear;remember (clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0);intros st -> Safe Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (eval st (Cmp _ _ _)) as [[[w]| | ]|] eqn:G;try solve [injection Run as <- <-;reflexivity].
destruct (negb _) eqn:Z;[|injection Run as <- <-;reflexivity].
destruct (clock st=?0) eqn:C;[injection Run as <- <-;reflexivity|apply N.eqb_neq in C].
destruct (evaluate(Seq _ _,dec_clock st)) as [o u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as Time;change (clock u<=clock st-1) in Time.
assert (Facts:memory u addr=memory st addr /\ FLOOKUP(locals u)key=FLOOKUP(locals st)key).
{ rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
rewrite (evaluate_eqn (Store _ _)) in B;cbn [evaluate_body] in B.
destruct (eval (dec_clock st) (indexed_address key (strlit "i") 8)) as [a|] eqn:A;[|injection B as <- <-;auto].
destruct (indexed_inputs _ _ _ _ _ A) as (base & i & Base & Id & ->).
assert (Less:w2n i<n).
{ cbn [eval] in G;rewrite Id in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n,w2n_n2w,N.mod_small in G by exact Small.
destruct (N.ltb_spec (w2n i) n);[assumption|injection G as <-;discriminate Z]. }
cbn [eval ValWord flatten mem_stores] in B;unfold mem_store in B.
destruct (classical_dec _) in B;[|injection B as <- <-;auto].
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct (eval _ (increment _ _));[destruct (is_valid_value _ _ _ _)|];injection B as <- <-;
split;cbn [set_var set_locals locals set_memory set_clock dec_clock memory];try reflexivity.
all:try solve [rewrite FLOOKUP_UPDATE;destruct (decide _);congruence].
all:rewrite combin.APPLY_UPDATE_THM;destruct (decide _) as [Eq|];[exfalso;exact (Safe _ _ Base Less (eq_sym Eq))|reflexivity]. }
destruct Facts as (Mem & Slot);destruct o as [[]|];try solve [injection Run as <- <-;exact Mem].
all:refine (eq_trans (IH (clock u) ltac:(lia) u eq_refl _ Run) Mem);
intros base i Base Lt;apply Safe;[unfold has_word in *;rewrite <-Slot;exact Base|exact Lt].
Qed.
End Qz1df.
