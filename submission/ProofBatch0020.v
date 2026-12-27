From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0014 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0018 ProofBatch0019 ProofBatch0016 ProofBatch0003 ProofBatch0010 ProofBatch0008 ProofBatch0015 ProofBatch0013 ProofBatch0001 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.

Module Qr2.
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

Fixpoint ordinary_launch (p:prog 64):prog 64 :=
match p with
| Seq (Call _ f _) q => if bool_decide (f=strlit "start_child") then p else ordinary_launch q
| Seq _ q | Dec _ _ _ q | DecCall _ _ _ _ q => ordinary_launch q
| _ => Skip end.
Definition launch_tail:prog 64:=Seq (Call (Some(None,None)) (strlit "start_child")
[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";
local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)])
(panLang.Return (panLang.Const(n2w 1))).





Fixpoint child_binding (p:prog 64):prog 64 :=
match p with
| DecCall _ _ f _ q => if bool_decide(f=strlit "child_message") then p else child_binding q
| Seq _ q | Dec _ _ _ q => child_binding q
| _ => Skip end.
Definition binding_actuals:=List.map local_arg ["caller";"to";"to";"gas";"reservoir";"value";"call_data";"in_size";"code_address";"code";"code_n";"transfer";"is_static";"disable_pre"].
Lemma actual_child_binding : child_binding (function_body guestFn_generic_call)=
DecCall (strlit "cm") One (strlit "child_message") binding_actuals launch_tail.
Proof. reflexivity. Qed.
Import QbOn.
End Qr2.

Module QmZ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qayb Qaaf Qak4 Qaeq Qec Qbf Qc5 QaU Qfs QbM QQ QaF QaO QT Qaj QbO Qpo QU Qac Qbu QaL.
Open Scope N_scope.

Import QbJI Q5Z QhS QN QJ Qgb QrD QmM.
Import Qrr Qr2 Qbu QdG QJA QrL QgF QgT.




Definition depth_test:=panLang.If (fst(fst depth_parts)) reject_branch panLang.Skip.


Import panLang.
Import panProps.
Import extra.
Import Qdj Qau Qaq Qa5 Qbs.
Definition launch_args:=match launch_tail with Seq (Call _ _ args) _=>args|_=>[] end.
Local Opaque evaluate source_work guest_table.






 
Fixpoint ends_in_return (p:prog 64):bool:=match p with
| Seq _ q=>ends_in_return q|panLang.Return _=>true|_=>false end.
Lemma no_fallthrough {F} p:ends_in_return p=true -> forall (s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate.
- intros Q s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s)) as [[r|] mid];[discriminate|exact (IHp2 Q mid t E)].
- intros _ s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[destruct (_<=?_)|];discriminate.
Qed.
Lemma success_depth_test {F} (s u:state 64 F) :
evaluate(depth_test,s)=(None,u) -> u=s /\ source_work statement_steps depth_test s=Some 10.
Proof.
unfold depth_test;intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s (fst(fst depth_parts))) as [[[w]| | ]|] eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0))) eqn:Taken.
- exfalso;exact(no_fallthrough reject_branch eq_refl _ _ E).
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|].
rewrite source_work_unfold;cbn [work_layer];rewrite G,Taken;reflexivity.
Qed.
Lemma depth_test_returns_zero {F} (s t:state 64 F) rv :
evaluate(depth_test,s)=(Some(panSem.Return rv),t) -> rv=ValWord(n2w 0).
Proof.
apply(all_returns_sound (fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun rv=>rv=ValWord(n2w 0))).
- intros e Test st v E;destruct e;try discriminate Test;apply bool_decide_spec in Test;subst;injection E;auto.
- reflexivity.
Qed.



Import Qaa.
End QmZ.

Module QWK.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qayb Qaaf Qak4 Qaeq Qec Qbf Qc5 QaU Qfs QbM QQ QaF QaO QT Qaj QbO Qpo QU Qac Qbu QaL.
Open Scope N_scope.

Import QbJI Q5Z QhS QN QJ Qgb QrD QmM.
Import Qrr Qr2 Qbu QdG QJA QrL QgF QgT.
Definition frame_start_mark (p:panLang.prog 64):=match p with panLang.Seq(panLang.Call _ f _) _=>bool_decide(f=strlit "frame_start")|_=>false end.




Import Q0I.


Import QaT QkI Qa5 Qbs QhS.
Import panLang.
Import panProps.
Import extra.

Definition frame_start_leaf:=nullary_leaf(strlit "frame_start").


Definition ordinary_entry {F} (s:state 64 F):=set_var (strlit "csnap")(ValWord(n2w 0))s.
Local Opaque evaluate source_work guest_table function_body.
Lemma skip_create_prelude {F} (s:state 64 F):has_word s (strlit "kind") (n2w 1) ->
evaluate(child_prelude,ordinary_entry s)=(None,ordinary_entry s) /\
source_work statement_steps child_prelude (ordinary_entry s)=Some 5.
Proof.
intro K;assert(V:eval (ordinary_entry s)(Var Local(strlit "kind"))=Some(ValWord(n2w 1))) by
(change (FLOOKUP((locals s) |+ (strlit "csnap",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 1)));rewrite FLOOKUP_UPDATE;exact K).
set(g:=match child_prelude with If g _ _=>g|_=>Const(n2w 0) end).
assert(G:eval (ordinary_entry s) g=Some(ValWord(n2w 0))).
{ change (eval (ordinary_entry s)(Cmp asm.Equal (Var Local(strlit "kind"))(Const(n2w 2)))=Some(ValWord(n2w 0))).
cbn [eval];change (FLOOKUP(locals(ordinary_entry s))(strlit "kind")=Some(ValWord(n2w 1))) in V;rewrite V;reflexivity. }
set(b:=match child_prelude with If _ b _=>b|_=>Skip end).
change (evaluate(If g b Skip,ordinary_entry s)=(None,ordinary_entry s) /\ source_work statement_steps (If g b Skip)(ordinary_entry s)=Some 5).
split;[rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;rewrite evaluate_eqn;reflexivity|
rewrite source_work_unfold;cbn [work_layer];rewrite G;reflexivity].
Qed.




Import Qdj QmZ Qaa.
Lemma frame_start_lookup:lookup_code guest_table (strlit "frame_start") (@nil(panSem.v 64))=
Some(function_body guestFn_frame_start,(FEMPTY,One)).
Proof. unfold lookup_code;assert(D:FLOOKUP guest_table (strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by (vm_compute;reflexivity).
rewrite D;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End QWK.

Module QcsM.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qayb Qaaf Qak4 Qaeq Qec Qbf Qc5 QaU Qfs QbM QQ QaF QaO QT Qaj QbO Qpo QU Qac Qbu QaL.
Open Scope N_scope.

Import QbJI Q5Z QhS QN QJ Qgb QrD QmM.
Definition launch_event_cap:=launch_overhead+7651819651708+135.



Definition remaining_launch (flag:panSem.v 64) j:=if bool_decide(flag=ValWord(n2w 1)) then j else 0.
Definition launch_receipt {F} (s:state 64 F) op j residual:=
exists f (entry mid:state 64 F) flag work,
(op=244 /\ f=guestFn_op_delegatecall \/ op=250 /\ f=guestFn_op_staticcall) /\
reached (function_body f) (set_locals FEMPTY(dec_clock s)) (function_body guestFn_generic_call) entry /\
evaluate(function_body guestFn_generic_call,entry)=(Some(panSem.Return flag),mid) /\
source_work statement_steps (function_body guestFn_generic_call) entry=Some work /\
residual=remaining_launch flag work /\ 48+j<=launch_event_cap+residual.




Definition launch_row {F} (s t:state 64 F) e residual :=
match e with opcode_returned b j=>if access_opcode b then
exists pc z rv,let at_call:=frame_call_state(before_selection s)pc in let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc /\ eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ state_frame t=state_frame z /\
launch_receipt entry (w2n b) j residual else residual=event_work e
| _=>residual=event_work e end.
Inductive launch_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| launch_end s:launch_trace s s [] []
| launch_next s u t e es r rs:launch_row (dec_clock s) u e r ->
evaluate(frame_iteration,dec_clock s)=(None,u) -> launch_trace u t es rs ->
launch_trace s t (e::es) (r::rs).
End QcsM.

Module Qa2F.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qayb Qaaf Qak4 Qaeq Qec Qbf Qc5 QaU Qfs QbM QQ QaF QaO QT Qaj QbO Qpo QU Qac Qbu QaL.
Open Scope N_scope.

Import QbJI Q5Z QhS QN QJ Qgb QrD QmM.
Import Qrr Qr2 Qbu QdG QJA QrL QgF QgT.
Import QWK QmZ QcsM Qaa Qa5 Qbs.
Definition child_setup_cap:=6416369603881+5856480364930.
Definition measured_start {F} f (s:state 64 F) k:=exists entry mid out,
reached (function_body f) s (function_body guestFn_frame_start) entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),mid) /\
source_work statement_steps (function_body guestFn_frame_start) entry=Some k.


Definition start_residual {F} (s:state 64 F) e r :=
match e with opcode_returned b _=>if access_opcode b then
r=0 \/ exists pc f, eval s (gas_load(strlit "ev")0)=Some pc /\
(w2n b=244 /\ f=guestFn_op_delegatecall \/ w2n b=250 /\ f=guestFn_op_staticcall) /\
let at_call:=frame_call_state(before_selection s)pc in
eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
measured_start f (set_locals FEMPTY(dec_clock(dispatch_entry at_call (w2w b)))) r
else r=event_work e | _=>r=event_work e end.
Inductive start_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| start_end s:start_trace s s [] []
| start_next s u t e es r rs:start_residual (dec_clock s) e r ->evaluate(frame_iteration,dec_clock s)=(None,u) ->
start_trace u t es rs ->start_trace s t (e::es) (r::rs).
End Qa2F.

Module Qu4.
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

Import Qfs QdG QG1.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Lemma clean_epilogue {F} (s t:state 64 F) rv j:
eval s (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) ->
evaluate(function_body guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps (function_body guestFn_frame_epilogue) s=Some j ->
state_frame t=state_frame s /\ j=11.
Proof.
intros Err E W.
cbv [function_body guestFn_frame_epilogue body] in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct (returned_seq_grade p _ _ _ _ _ (fun a b v H=>falls_through_sound p eq_refl a b _ H) E W)
as (mid & g & h & Choose & G & End & H & ->) end.
lazymatch type of Choose with evaluate(If ?test _ _,_)=_=>assert (Off:eval s test=Some(ValWord(n2w 0))) by
(change (eval s (Cmp NotEqual (gas_load(strlit "ev")160) (Const(n2w 0)))=Some(ValWord(n2w 0)));
cbn [eval] in *;rewrite Err;reflexivity) end.
rewrite evaluate_eqn in Choose;cbn [evaluate_body] in Choose;rewrite Off in Choose.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Choose.
rewrite evaluate_eqn in Choose;injection Choose as <-.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);try discriminate End;injection End as _ <-.
rewrite source_work_unfold in G,H;cbn [work_layer] in G;rewrite Off in G;injection G as <-;injection H as <-;split;reflexivity.
Qed.

Definition root_finish:prog 64:=match frame_finish_select with If _ (Seq _ (Seq _ (If _ p _))) _=>p|_=>panLang.Skip end.
Example root_finish_quote:guest_quote statement_steps 0 root_finish=Some 14.
Proof. vm_compute;reflexivity. Qed.
Lemma take_true_grade {F} g a b (s t:state 64 F) k:
eval s g=Some(ValWord(n2w 1)) -> evaluate(If g a b,s)=(None,t) ->
source_work statement_steps (If g a b) s=Some k ->
exists j,evaluate(a,s)=(None,t) /\ source_work statement_steps a s=Some j /\ k=1+operand_steps g+j.
Proof.
intros G E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite G in W.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E,W;rewrite <-source_work_unfold in W.
destruct(source_work_total statement_steps a s) as (j & J);rewrite J in W;injection W as <-;exists j;auto.
Qed.
Lemma root_finish_price {F} (s t:state 64 F) k:
code s=guest_table -> has_word s (strlit "done")(n2w 1) ->
eval s (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_finish_select,s)=(None,t) -> source_work statement_steps frame_finish_select s=Some k ->
k<=40 /\ has_word t (strlit "go")(n2w 0).
Proof.
intros C D Err Root E W.
assert (On:eval s (Cmp NotEqual (Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval];rewrite D;reflexivity).
destruct (take_true_grade _ _ _ _ _ _ On E W) as (j & Selected & J & K).
destruct (normal_sequence_work _ _ _ _ _ Selected J) as (u & a & b & Skip & A & Remaining & B & ->).
rewrite evaluate_eqn in Skip;injection Skip as <-;rewrite source_work_unfold in A;injection A as <-.
destruct (normal_sequence_work _ _ _ _ _ Remaining B) as (z & c & d & Epi & Cost & Branch & U & ->).
destruct (discard_returned_grade _ _ _ _ _ Epi Cost) as (vs & p & ls & sh & rv & fin & g & Args & L & Run & G & -> & ->).
assert (Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct (clean_epilogue (set_locals ls (dec_clock s)) fin rv g Err Run G) as (Data & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (R:eval start (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change (eval (state_frame fin) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert (Ctl:eval start (Cmp Equal (gas_load(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval] in *;rewrite R;reflexivity).
destruct(take_true_grade _ _ _ _ _ _ Ctl Branch U) as (h & Finish & H & ->).
assert (Cz:code start=guest_table) by (change (code fin=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(guest_quote_sound statement_steps 0 root_finish 14 root_finish_quote start h Cz H) as Cheap.
split.
- change (k=4+(1+1+(1+(1+11)+(7+h)))) in K;lia.
- destruct(seq_done _ _ _ _ Finish) as (x & _ & More);destruct(seq_done _ _ _ _ More) as (y & _ & Put).
destruct(assignment_state _ _ _ _ Put) as (v & [= <-] & ->);apply bind_same.
Qed.

Lemma cleanup_root_budget {F} (s t:state 64 F) k:
code s=guest_table -> eval s (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) -> cleanup_step s t k -> 4+k<=75.
Proof.
intros C Err Root (mid & u & j & _ & D & Same & Run & J & End & Which).
assert (Cm:code mid=guest_table) by (change (code (state_frame mid)=guest_table);rewrite Same;exact C).
assert (Em:eval mid (gas_load(strlit "ev")160)=Some(ValWord(n2w 0))) by
(change (eval (state_frame mid) (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Same;exact Err).
assert (Rm:eval mid (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))) by
(change (eval (state_frame mid) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(root_finish_price mid u j Cm D Em Rm Run J);lia.
Qed.
End Qu4.

Module QiL.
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

Import Qfs QdG QG1.
Import ProtectedGlobal Qaot QDu QgF QcG QQ.
Definition journal_key:=strlit "journal_n".
Definition journal_guard:=Cmp Lower (Var Local(strlit "snap")) (Var Global journal_key):exp 64.
Definition journal_body:=match function_body guestFn_state_restore with Seq(While _ p)_=>p|_=>panLang.Skip end.
Definition journal_tail:=match journal_body with Seq _ p=>p|_=>panLang.Skip end.
Definition journal_prices f:=if bool_decide(f=strlit "htab_del") then deletion_price else normal_lookup access_leaf_table f.
Import QaM.
Definition journal_pass_cost:=695403911365791095273.
Lemma journal_analysis:
(globals_check journal_key (routine_keeps_global journal_key 16) journal_tail,normal_quote journal_prices journal_body)
=(true,Some journal_pass_cost).
Proof. vm_compute;reflexivity. Qed.
Lemma journal_env {F}:@normal_env F journal_prices.
Proof.
intros f args p sh n Fn Q;unfold journal_prices in Q;destruct (bool_decide _) eqn:D.
- apply bool_decide_spec in D;subst f;apply (deletion_lookup_sound _ _ _ _ _ Fn);exact Q.
- exact(access_leaf_table_sound _ _ _ _ _ Fn Q).
Qed.
Definition journal_remaining {F} (s:state 64 F):=
match FLOOKUP(locals s)(strlit "snap"),FLOOKUP(globals s)journal_key with
|Some(Val(panSem.Word snap)),Some(Val(panSem.Word n))=>w2n n-w2n snap |_,_=>0 end.
Lemma journal_guard_live {F} (s:state 64 F) v:
eval s journal_guard=Some(ValWord v) -> v<>n2w 0 ->
exists snap n,has_word s (strlit "snap") snap /\ FLOOKUP(globals s)journal_key=Some(ValWord n) /\ w2n snap<w2n n.
Proof.
cbn [journal_guard eval];destruct (FLOOKUP (locals s) _) as [[[snap]| | ]|] eqn:S,(FLOOKUP(globals s)_) as [[[n]| | ]|] eqn:N;try discriminate.
cbn [word_cmp];rewrite word_lo_w2n;destruct (N.ltb_spec (w2n snap) (w2n n));intros [= <-] NZ;[|contradiction].
exists snap,n;split;[exact S|auto].
Qed.
Lemma journal_pass_decreases {F} (s u:state 64 F) v:
mapped s -> eval s journal_guard=Some(ValWord v) -> v<>n2w 0 ->
evaluate(journal_body,s)=(None,u) -> journal_remaining u < journal_remaining s.
Proof.
intros M Guard Nz Run;destruct (journal_guard_live _ _ Guard Nz) as (snap & n & S & N & Less).
destruct(seq_done _ _ _ _ Run) as (mid & Dec & Restore).
assert (Post:FLOOKUP(globals mid)journal_key=Some(ValWord(n-n2w 1)%w)).
{ rewrite evaluate_eqn in Dec;cbn [evaluate_body] in Dec.
assert (Sub:eval s (Op Sub [Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by (cbn [eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct (is_valid_value _ _ _ _) in Dec;try discriminate Dec;injection Dec as <-.
unfold journal_key;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) journal_tail
(f_equal fst journal_analysis) mid u _ (eq_trans(evaluate_code_invariant _ _ _ _ Dec)(proj1 M)) Restore) as Keep.
pose proof(framed_sound (strlit "snap") journal_body eq_refl s u None Run I) as L.
unfold journal_remaining;unfold has_word in S;rewrite Keep,L,S,Post,N.
change (w2n(n-n2w 1)%w-w2n snap<w2n n-w2n snap).
rewrite word_sub_w2n by (apply WORD_LS;change (1<=w2n n);lia).
change (w2n n-1-w2n snap<w2n n-w2n snap);lia.
Qed.

Definition restore_loop:prog 64:=While journal_guard journal_body.
Definition restore_price n:=7+(4+journal_pass_cost)*n.
Local Opaque access_leaf_table normal_lookup journal_prices journal_pass_cost normal_quote.
End QiL.

Module QcsN.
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

Import Qfs QdG QG1.
Import ProtectedGlobal Qaot QDu QgF QcG QQ.
Import QiL QkT QaM.
Import SourceSemantics Parameters.
Definition journal_base:=strlit "journal".
Definition record_head (base n:word 64):word 64:=(base+(n-n2w 1)*n2w 32)%w.
Lemma journal_record_used {F} (s t:state 64 F) n:
mapped s -> FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate(journal_body,s)=(None,t) ->
exists base,FLOOKUP(globals s)journal_base=Some(ValWord base) /\
FLOOKUP(globals t)journal_base=Some(ValWord base) /\
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w) /\ ordinaryDomain(record_head base n).
Proof.
intros M N Run;destruct(seq_done _ _ _ _ Run) as (mid & Dec & Tail).
assert (Mid:mid=set_global journal_key (ValWord(n-n2w 1)%w) s).
{ rewrite evaluate_eqn in Dec;cbn [evaluate_body] in Dec.
assert (Sub:eval s (Op Sub [Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by (cbn [eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct (is_valid_value _ _ _ _) in Dec;[injection Dec as <-;reflexivity|discriminate Dec]. }
subst mid;set (st:=set_global journal_key (ValWord(n-n2w 1)%w) s) in *.
assert (Cn:FLOOKUP(globals st)journal_key=Some(ValWord(n-n2w 1)%w)) by
(unfold st;cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Cb:FLOOKUP(globals st)journal_base=FLOOKUP(globals s)journal_base) by
(unfold st;cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(normal_decl _ _ _ _ _ _ Tail) as (v & u & Read & Body & Last).
assert (Addr:exists base,FLOOKUP(globals s)journal_base=Some(ValWord base) /\ v=ValWord(record_head base n)).
{ cbn [eval extra.OPT_MMAP] in Read;unfold journal_base in Cb;unfold journal_key in Cn;rewrite Cb,Cn in Read.
destruct (FLOOKUP(globals s)(strlit "journal")) as [[[base]| | ]|] eqn:R;try discriminate Read.
change (Some(ValWord(base+((n-n2w 1)*n2w 32+n2w 0))%w)=Some v) in Read;rewrite (proj1 WORD_ADD_0) in Read;injection Read as <-.
exists base;split;[exact R|reflexivity]. }
destruct Addr as (base & Base & ->).
destruct(normal_decl _ _ _ _ _ _ Body) as (cell & z & V & _).
assert (D:memaddrs st (record_head base n)).
{ cbn [eval] in V;rewrite (bind_same st (strlit "r") (record_head base n)) in V.
cbn [ValWord mem_load mem_load_f] in V;destruct(classical_dec _) as [Ok|Bad];try discriminate V;exact Ok. }
assert (Check:globals_check journal_base (routine_keeps_global journal_base 16) journal_tail=true) by (vm_compute;reflexivity).
pose proof(globals_check_sound journal_base _ (@routine_keeps_global_sound F journal_base 16) _ Check st t _ (proj1 M) Tail) as B.
pose proof(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ (f_equal fst journal_analysis) st t _ (proj1 M) Tail) as K.
exists base;split;[exact Base|split;[rewrite B,Cb;exact Base|split;[rewrite K;exact Cn|]]].
change (memaddrs s (record_head base n)) in D;rewrite (proj2 M) in D;exact D.
Qed.

Definition record_credit (p:word 64):=let x:=w2n p in
if (sourceBase<=?x) && (x+8<=?heapEnd) then 2+(x-sourceBase)/32 else 1.
Definition journal_window {F} (s:state 64 F):=
match FLOOKUP(globals s)journal_base,FLOOKUP(globals s)journal_key with
|Some(Val(panSem.Word base)),Some(Val(panSem.Word n))=>record_credit(record_head base n)
|_,_=>1 end.
Lemma record_credit_step base n:ordinaryDomain(record_head base n) ->
record_credit(record_head base (n-n2w 1)%w)<record_credit(record_head base n).
Proof.
intro D;pose proof(ordinary_cell _ D) as (Lo & Hi).
assert (Next:record_head base (n-n2w 1)%w=(record_head base n-n2w 32)%w)
by (unfold record_head;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
assert (Above:32<=w2n(record_head base n)) by (change (2701131776<=w2n(record_head base n)) in Lo;lia).
unfold record_credit;rewrite Next,word_sub_w2n by (apply WORD_LS;exact Above).
change (w2n(n2w 32:word 64)) with 32.
rewrite (proj2 (N.leb_le _ _) Lo),(proj2 (N.leb_le _ _) Hi).
destruct (N.leb_spec sourceBase (w2n(record_head base n)-32)),(N.leb_spec (w2n(record_head base n)-32+8) heapEnd);
cbn [andb];try lia.

Qed.
Lemma journal_window_bound {F} (s:state 64 F):journal_window s<=972029937.
Proof.
unfold journal_window;destruct(FLOOKUP(globals s)journal_base) as [[[base]| | ]|],(FLOOKUP(globals s)journal_key) as [[[n]| | ]|];try lia.
unfold record_credit;destruct(N.leb_spec sourceBase (w2n(record_head base n))),(N.leb_spec (w2n(record_head base n)+8) heapEnd);cbn [andb];try lia.
change (2701131776<=w2n(record_head base n)) in H;change (w2n(record_head base n)+8<=33806089704) in H0;unfold sourceBase;lia.
Qed.
Lemma journal_window_rank {F} (s t:state 64 F) v:
mapped s -> eval s journal_guard=Some(ValWord v) -> v<>n2w 0 ->
evaluate(journal_body,s)=(None,t) -> journal_window t<journal_window s.
Proof.
intros M Guard Nz Run;destruct(journal_guard_live _ _ Guard Nz) as (_ & n & _ & N & _).
destruct(journal_record_used s t n M N Run) as (base & B & B' & N' & Cell).
unfold journal_window;rewrite B,B',N,N';apply record_credit_step,Cell.
Qed.

Lemma window_positive {F} (s:state 64 F):0<journal_window s.
Proof.
unfold journal_window;destruct(FLOOKUP(globals s)journal_base) as [[[base]| | ]|],(FLOOKUP(globals s)journal_key) as [[[n]| | ]|];try lia.
unfold record_credit;destruct (_ && _)%bool;lia.
Qed.
Local Opaque journal_pass_cost journal_prices normal_quote.
Lemma window_loop_price {F} (s t:state 64 F) r k:
mapped s -> evaluate(restore_loop,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps restore_loop s=Some k -> k<=4+(4+journal_pass_cost)*journal_window s.
Proof.
intros M E Good W;refine (ranked_fine_work statement_steps journal_guard journal_body
(fun st n=>mapped st /\ n=journal_window st) journal_pass_cost _ (journal_window s) s r t (conj M eq_refl) E Good k W).
intros st n v res u (Map & ->) Guard Nz Pos Run Nt;split.
- intros j J;exact(normal_quote_sound _ journal_env _ _ (f_equal snd journal_analysis) (dec_clock st) res u j Map Run Nt J).
- destruct res as [res|];[destruct res|];try exact(window_positive st).
+ exfalso;exact(falls_through_sound journal_body eq_refl (dec_clock st) u _ Run).
+ exists(journal_window u);split;[exact(journal_window_rank (dec_clock st) u v Map Guard Nz Run)|split;[exact(mapped_preserved _ _ _ _ Run Map)|reflexivity]].
Qed.
Definition mapped_restore_price:=restore_price 972029937.
Lemma mapped_restore_budget {F}:@fine_budget F statement_steps (function_body guestFn_state_restore) mapped_restore_price.
Proof.
intros s r t k M E Good W;change (evaluate(Seq restore_loop (panLang.Return(Const(n2w 0))),s)=(r,t)) in E.
change (source_work statement_steps (Seq restore_loop (panLang.Return(Const(n2w 0)))) s=Some k) in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;destruct(evaluate(restore_loop,s)) as [[res|] u] eqn:Loop in E,W.
all:pose proof(N.mul_le_mono_l _ _ (4+journal_pass_cost) (journal_window_bound s)) as Cap.
- injection E as <- <-;rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps restore_loop s) as (j & J);rewrite J in W;injection W as <-.
pose proof(window_loop_price _ _ _ _ M Loop Good J);change (1+j<=7+(4+journal_pass_cost)*972029937);lia.
- rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps restore_loop s) as (j & J);rewrite J in W;injection W as <-.
pose proof(window_loop_price _ _ _ _ M Loop ltac:(discriminate) J);change (1+(j+2)<=7+(4+journal_pass_cost)*972029937);lia.
Qed.
End QcsN.

Module QcsO.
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

Import Qfs QdG QG1.
Import ProtectedGlobal Qaot QDu QgF QcG QQ.
Import Qu4 QcsN QiL QrO QbV.
Definition cleanup_routines:=List.map strlit [
"refill_frame_state_gas";"frame_halt";"charge_state_gas";"jset";"acct_copy";
"set_account";"htab_item";"htab_del";"jdel";"destroy_storage";
"destroy_account";"modify_state_commit";"set_code";"create_finish";"incorporate_child_on_error";
"min";"credit_state_gas_refund";"set_retdata";"lst_push";"log_append";
"htab_union_into";"incorporate_child_on_success";"address_to_u256";"frame_mem_release";"frame_exception";
"frame_epilogue"].
Definition cleanup_base:=access_leaf_table |+ (strlit "state_restore",mapped_restore_price).
Definition cleanup_table:=List.fold_left add_with_ticks cleanup_routines cleanup_base.
Definition priced_rollback repair:=cleanup_table |+ (strlit "rollback_child_access",repair).
Definition finish_quote repair:=normal_quote (normal_lookup (priced_rollback repair)) (function_body guestFn_finish_child).




Import QrL QGX Qec.
Local Opaque access_leaf_table normal_lookup mapped_restore_price add_with_ticks normal_quote.




Local Opaque cleanup_table.
End QcsO.

Module Q2d.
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

Import Qfs QdG QG1.
Import ProtectedGlobal Qaot QDu QgF QcG QQ.
Import Qu4 QiL QrO QbV.
Import QcsO QJ QrL QGX Qec Qhm.
Local Opaque cleanup_table normal_quote guest_table function_body.
Lemma reached_put {F} root (start:state 64 F) m f ps p sh n:
reached_env root start (normal_lookup m) -> FLOOKUP guest_table f=Some(ps,(p,sh)) ->
reached_budget root start p n -> reached_env root start (normal_lookup(m |+ (f,n))).
Proof.
intros Env Fn Budget name args body ret price D Q;unfold normal_lookup in Q;rewrite FLOOKUP_UPDATE in Q;
destruct (decide _) as [->|Dif];[rewrite Fn in D;injection D as _ <- _;injection Q as <-;exact Budget|exact(Env _ _ _ _ _ D Q)].
Qed.
Local Opaque normal_lookup.
End Q2d.

Module QOz.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QT QN QaF QgF QdG QrL Qa2F QJ Q2d Q0I QQ Qa5 Qbs.
Open Scope N_scope.
Import panLang.
Definition chained_price base first p second q n:=
let m:=base |+ (first,n) in
match normal_quote(normal_lookup m)p with
|Some j=>normal_quote(normal_lookup(m |+ (second,j)))q|None=>None end.
Lemma chained_price_sound {F} root (s:state 64 F) base pre_name params body ret name ps p rt q n cap :
reached_env root s (normal_lookup base) ->
FLOOKUP guest_table pre_name=Some(params,(body,ret)) -> reached_budget root s body n ->
FLOOKUP guest_table name=Some(ps,(p,rt)) ->
chained_price base pre_name p name q n=Some cap -> reached_budget root s q cap.
Proof.
intros Base D Paid L;unfold chained_price;set(m:=base |+ (pre_name,n)).
assert (M:reached_env root s (normal_lookup m)) by exact(reached_put root s base pre_name params body ret n Base D Paid).
destruct(normal_quote(normal_lookup m)p) as [j|] eqn:P;[|discriminate].
intro Q;pose proof(reached_quote_sound root s _ _ M p j (default_loops p) P) as Pj.
pose proof(reached_put root s m name ps p rt j M L Pj) as Env.
exact(reached_quote_sound root s _ _ Env q cap (default_loops q) Q).
Qed.

Abbreviation entry_quote := (chained_price constructor_prices (strlit "run_precompile")
(function_body guestFn_frame_prologue) (strlit "frame_prologue") (function_body guestFn_frame_start)).
Example startup_lookups :
FLOOKUP guest_table(strlit "run_precompile")=Some([(strlit "idx",One)],(function_body guestFn_run_precompile,One)) /\
FLOOKUP guest_table(strlit "frame_prologue")=Some([],(function_body guestFn_frame_prologue,One)).
Proof. split;vm_compute;reflexivity. Qed.

Lemma reached_constructors {F} root (s:state 64 F):reached_env root s (normal_lookup constructor_prices).
Proof. intros f ps p sh price Fn Price;apply everywhere_reached;exact(@constructor_env F _ _ _ _ _ Fn Price). Qed.
Definition entry_quote_sound {F} root (s:state 64 F) pre cap
(paid:reached_budget root s (function_body guestFn_run_precompile) pre):
entry_quote pre=Some cap -> reached_budget root s (function_body guestFn_frame_start) cap :=
chained_price_sound root s constructor_prices (strlit "run_precompile") [(strlit "idx",One)]
(function_body guestFn_run_precompile) One (strlit "frame_prologue") [] (function_body guestFn_frame_prologue) One
(function_body guestFn_frame_start) pre cap (reached_constructors root s) (proj1 startup_lookups) paid (proj2 startup_lookups).





Local Opaque chained_price guest_table constructor_prices function_body.
End QOz.

Module Q0Y.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qhm QU QdQ Qd0 Qyi QaYM Qa0d QcG QQ QdG QaO QaF Qq1.
Open Scope N_scope.

Import QJ QyE.
Lemma context_unit_work {F} (valid:prog 64 -> state 64 F -> Prop) project key guard body limit price
(step:forall s q u,mapped s -> valid (While guard body) s -> child_run (While guard body) s q u -> valid q u)
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,mapped s -> valid (While guard body) s -> eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:contextual_budget valid body price) :
let p:=While guard body in contextual_budget valid p (statement_steps p+(statement_steps p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set (rank:=fun st:state 64 F=>limit-ordered_index project st key).
eapply N.le_trans with (m:=statement_steps p+(statement_steps p+price)*rank s);[|unfold rank;nia].
eapply (ranked_fine_work statement_steps guard body (fun st j=>valid p st /\ mapped st /\ j=rank st) price);
[|exact (conj Reach (conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u [Here [Map ->]] G nz fuel run ok;split.
- intros h H;exact (cost (dec_clock st) res u h (step _ _ _ Map Here (while_body_run _ _ _ _ G nz ltac:(lia))) Map run ok H).
- destruct (taken _ _ Map Here G nz) as (w & word & lt).
pose proof (nested_stride_sound _ _ _ stride (dec_clock st) w word) as delta;rewrite run in delta.
unfold rank;rewrite (ordered_index_word _ _ _ _ word).
destruct res as [res|];[destruct res|];try solve [lia|contradiction].
exists (limit-project (w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma context_iteration_price {F} (valid:prog 64 -> state 64 F -> Prop) g body b extra
(step:forall s q u,mapped s -> valid (While g body) s -> child_run (While g body) s q u -> valid q u) :
iteration_price statement_steps g body b=Some extra -> contextual_budget valid body b ->
contextual_budget valid (While g body) (statement_steps (While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn [iteration_price] in Q;match type of Q with context [?l <? ?u]=>destruct (N.ltb_spec l u) as [safe|] end;[|discriminate Q];
destruct (nested_stride _ _) as [[|[x|x|]]|] eqn:S;try discriminate Q;injection Q as <-.
- eapply (context_unit_work valid w2n);[exact step| | |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
+ intros st v _ _ G nz;destruct (lower_true _ _ _ _ G nz) as (w & upper & word & U & L).
exists w;split;[exact word|pose proof (literal_limit_sound _ _ _ U);lia].
- eapply (context_unit_work valid signed_index);[exact step| | |exact S|exact B].
+ intros;apply (signed_index_step _ 1 (signed_limit g2));lia.
+ intros;eapply signed_guard_taken;eassumption.
Qed.

Lemma reached_counted_quote {F} root (start:state 64 F) callee d :
reached_env root start callee -> forall p n,counted_quote callee d p=Some n -> reached_budget root start p n.
Proof.
intros env;induction d as [|d IH].
- intros p n;apply reached_quote_sound;[exact env|apply default_loops].
- intros p n;apply reached_quote_with_loops;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn [reached_loops];try exact Logic.I;try solve [split;apply rec|apply rec].
+ intros extra E;cbn [counted_loop_extra] in E.
destruct (normal_quote_using _ _ p) as [price|] eqn:P in E;[|discriminate].
eapply (context_iteration_price (reached root start));[intros;eapply reached_child;eassumption|exact E|exact (IH p price P)].
+ destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Q0Y.

Module Qc7k.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qli QdQ QU QN QuR Qut Qboc QdG Qhm QcG QaF QT QQ Qhx Qq1 QaO.
Open Scope N_scope.

Import asm.
Import QsE Qbuj Qbod QaM QaYM QbQ.
Import Qbuk.
Definition bn_division_work:=normal_quote_using (division_loop_extra 2) division_fine_seed (function_body guestFn_bn_divmnu).
Lemma bn_division_loops {F}:@loop_obligations (division_loop_extra 2) F (function_body guestFn_bn_divmnu).
Proof. cbv [function_body guestFn_bn_divmnu body];division_obligations. Qed.
Theorem bn_division_work_sound {F} n:bn_division_work=Some n -> @fine_budget F statement_steps (function_body guestFn_bn_divmnu) n.
Proof. apply normal_quote_using_sound;[apply division_fine_seed_sound|apply bn_division_loops]. Qed.
Definition division_price:=43556142965880123370332700395151978135777.
Example checked_bn_division:bn_division_work=Some division_price.
Proof. vm_compute;reflexivity. Qed.
Import QrL QgF.
Definition register_bn_division (m:summary_map):=m |+ (strlit "bn_divmnu",division_price).
Lemma register_bn_division_sound {F} m:@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (register_bn_division m)).
Proof.
intro Env;assert (D:FLOOKUP guest_table (strlit "bn_divmnu")=Some(List.map (fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n";"un";"vn"],(function_body guestFn_bn_divmnu,One))) by (vm_compute;reflexivity).
exact (@put_body_bound F m _ _ _ _ _ Env D (@bn_division_work_sound F _ checked_bn_division)).
Qed.
End Qc7k.

Module QcgT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import Qatn.
Local Opaque evaluate.
Import Qe5 QN QbE5.
Import QbE6.
Local Opaque guest_table evaluate.
Import QbJz QgS.
Import Qb0c Qaxn Qa9M QaBy.
Definition six_number {F} (s:state 64 F) k n:=exists a b c d e f,holds_limbs s k [a;b;c;d;e;f] /\ limbs_value [a;b;c;d;e;f]=n.
Definition limb_args k j:=[Var Local k;Var Local j]:list(exp 64).
Definition six_contract {F} fn (pred:N->N->v 64->Prop):=forall (s:state 64 F) k j a b args p ls sh ret t,
code s=guest_table -> six_number s k a -> six_number s j b ->
extra.OPT_MMAP(eval s)(limb_args k j)=Some args ->lookup_code (code s) fn args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),t) -> pred a b ret.
Lemma verify_six_pair {F} fn p sh (pred:N->N->v 64->Prop):
FLOOKUP guest_table fn=Some([(strlit "a",six_shape);(strlit "b",six_shape)],(p,sh)) ->
(forall (entry t:state 64 F) a b c d e f i j k l m n ret,holds_limbs entry (strlit "a") [a;b;c;d;e;f] ->
holds_limbs entry (strlit "b") [i;j;k;l;m;n] -> evaluate(p,entry)=(Some(panSem.Return ret),t) ->
pred (limbs_value [a;b;c;d;e;f]) (limbs_value [i;j;k;l;m;n]) ret) -> @six_contract F fn pred.
Proof.
intros D spec s k j x y args q ls shape ret t Code (a & b & c & d & e & f & X & <-) (i & h & z & l & m & n & Y & <-) A L E.
unfold holds_limbs in X,Y;cbn [limb_args extra.OPT_MMAP eval] in A;rewrite X,Y in A;injection A as <-.
change (lookup_code (code s) fn [six a b c d e f;six i h z l m n]=Some(q,(ls,shape))) in L.
rewrite Code,(lookup_sixes _ _ _ a b c d e f i h z l m n D) in L;injection L as <- <- <-.
eapply spec;[| |exact E];unfold holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma bls_compare_contract {F}:@six_contract F (strlit "bls_fp_lt_raw") (fun a b v=>v=ValWord(cmp_bit(a<?b))).
Proof.
eapply verify_six_pair with (p:=function_body guestFn_bls_fp_lt_raw)(sh:=One);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E;rewrite (bls_fp_lt_raw_value _ _ _ _ _ _ _ _ _ _ _ _ _ X Y) in E;now injection E.
Qed.
Lemma sub_chain_length xs ys c rs k:subtraction_chain xs ys c rs k -> List.length rs=List.length xs.
Proof. intro C;induction C;cbn;congruence. Qed.
Lemma bls_difference_contract {F}:@six_contract F (strlit "bls_fp_sub_raw") (fun x y v=>y<=x ->
exists a b c d e f k,v=packed[a;b;c;d;e;f;k] /\ limbs_value[a;b;c;d;e;f]=x-y).
Proof.
eapply verify_six_pair with (p:=function_body guestFn_bls_fp_sub_raw)(sh:=seven_shape);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E Order.
destruct (bls_fp_sub_raw_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y E) as (rs & carry & chain & ->).
destruct (ordered_subtraction _ _ _ _ chain Order) as [V _];pose proof (sub_chain_length _ _ _ _ _ chain) as Len.
do 6 (destruct rs as [|? rs];[discriminate Len|]);destruct rs;[|discriminate Len].
do 7 eexists;split;[reflexivity|exact V].
Qed.
End QcgT.

Module QcgU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import QaEV Qatn.
Local Opaque evaluate.
Import lemmas.
Import Qaep Qaxn QaFp QaEV QaI5 QgS Qe5 QU.
Import SourceSemantics.
Import QN.
Local Opaque guest_table.
Definition r_key:=strlit "r".
Definition c_key:=strlit "c".
Definition prime_arg:exp 64:=panLang.RStruct(List.map (fun w=>panLang.Const w) p256_limbs).
Definition prime_args:=[Var Local r_key;prime_arg].
Lemma prime_call_entry {F} (s:state 64 F) a b c d fn body shape args p ls sh :
code s=guest_table -> holds_limbs s r_key [a;b;c;d] ->
FLOOKUP guest_table fn=Some(quad_params,(body,shape)) ->
extra.OPT_MMAP (eval s) prime_args=Some args ->
lookup_code (code s) fn args=Some(p,(ls,sh)) ->
let entry:=set_locals ls (dec_clock s) in p=body /\ holds_limbs entry (strlit "a") [a;b;c;d] /\ holds_limbs entry (strlit "b") p256_limbs.
Proof.
intros Code R D A L entry;unfold holds_limbs in R;cbn [prime_args extra.OPT_MMAP eval] in A;rewrite R in A;injection A as <-.
rewrite Code in L;change (lookup_code guest_table fn [quad a b c d;quad (n2w 18446744073709551615) (n2w 4294967295) (n2w 0) (n2w 18446744069414584321)]=Some(p,(ls,sh))) in L.
rewrite (lookup_quads fn (strlit "a") (strlit "b") body shape _ _ _ _ _ _ _ _ ltac:(discriminate) D) in L.
injection L as <- <- <-;split;[reflexivity|];split;unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import asm.
Definition sa:=strlit "sa".
Definition add_tail : prog 64 :=Seq (Assign Local r_key (panLang.RStruct [digit_expr sa 0;digit_expr sa 1;digit_expr sa 2;digit_expr sa 3]))
(Assign Local c_key (Op Add [Var Local c_key;digit_expr sa 4])).
Definition add_correction:=DecCall sa (Comb [One;One;One;One;One]) (strlit "u256_add_carry") prime_args add_tail.
Lemma add_tail_effect {F} (s t:state 64 F) w a b c d k :
holds_limbs s sa [a;b;c;d;k] -> has_word s c_key w ->
evaluate(add_tail,s)=(None,t) ->
holds_limbs t r_key [a;b;c;d] /\ has_word t c_key (w+k)%w.
Proof.
intros A W E;unfold holds_limbs in A;unfold add_tail in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval extra.OPT_MMAP digit_expr] in E;rewrite A in E;cbn in E.
destruct (is_valid_value _ _ _ _) eqn:V;[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP digit_expr set_kvar set_var set_locals locals] in E;rewrite !FLOOKUP_UPDATE in E.
change (FLOOKUP(locals s)c_key=Some(ValWord w)) in W.
rewrite W,A in E;cbn in E;match type of E with context[if ?z then _ else _]=>destruct z end;[|discriminate E].
injection E as <-;unfold holds_limbs,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|].
change (Some(ValWord(w+(k+n2w 0))%w)=Some(ValWord(w+k)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition debt (w:word 64):=if w2n w=?0 then 0 else radix-w2n w.
Lemma carry_reduces_debt w k : 0<w2n w -> w2n k<=1 -> debt (w+k)%w=debt w-w2n k.
Proof.
intros NZ C;unfold debt,word_add;rewrite w2n_n2w;change (dimword 64) with radix.
pose proof (w2n_lt w) as B;change (w2n w<radix) in B.
assert (L:(w2n w=?0)=false) by (apply N.eqb_neq;lia);rewrite L.
destruct (N.eq_dec (w2n w+w2n k) radix) as [Eq|Ne].
- rewrite Eq,N.Div0.mod_same;change (0=radix-w2n w-w2n k);lia.
- rewrite N.mod_small by lia;assert (P:(w2n w+w2n k=?0)=false) by (apply N.eqb_neq;lia);rewrite P;lia.
Qed.
Lemma add_iteration {F} (s t:state 64 F) a b c d w :
code s=guest_table -> holds_limbs s r_key [a;b;c;d] -> has_word s c_key w -> 0<w2n w ->
evaluate(add_correction,s)=(None,t) ->
exists i j k l w',holds_limbs t r_key [i;j;k;l] /\ has_word t c_key w' /\
2*debt w'+add_phase quad_modulus p256_modulus (limbs_value [i;j;k;l]) <
2*debt w+add_phase quad_modulus p256_modulus (limbs_value [a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
assert (D:FLOOKUP guest_table (strlit "u256_add_carry")=Some(quad_params,(function_body guestFn_u256_add_carry,Comb [One;One;One;One;One]))) by (vm_compute;reflexivity).
destruct (prime_call_entry _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L) as (-> & X & Y).
destruct (add_carry_balance _ a b c d _ _ _ _ X Y) as (i & j & k & l & carry & Result & Small & Balance).
rewrite Run in Result;injection Result as ->.
set (entry:=set_var sa (packed [i;j;k;l;carry]) (set_locals (locals s) u)) in *.
assert (V:holds_limbs entry sa [i;j;k;l;carry]) by (unfold entry,holds_limbs;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (W:has_word entry c_key w) by (unfold entry,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct (add_tail_effect entry v w _ _ _ _ _ V W Tail) as [R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm;exact R'|].
split;[unfold has_word;rewrite End,FLOOKUP_pan_res_var_thm;exact C'|].
rewrite (carry_reduces_debt w carry NZ Small);destruct p256_range as (P & M & Half).
eapply add_correction_decreases;try eassumption.
- exact (limbs_below_modulus [a;b;c;d]).
- exact (limbs_below_modulus [i;j;k;l]).
- unfold debt;destruct (N.eqb_spec (w2n w) 0);[lia|];pose proof (w2n_lt w) as B;change (w2n w<radix) in B;lia.
- rewrite N.mul_comm;exact Balance.
Qed.
End QcgU.

Module QcsP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import QaEV Qatn.
Local Opaque evaluate.
Import lemmas.
Import Qaep Qaxn QaFp QaEV QaI5 QgS Qe5 QU.
Import SourceSemantics.
Import QN.
Local Opaque guest_table.
Import QcgU.
Import asm.
Definition ltp:=strlit "ltp".
Definition sub_tail:prog 64:=Seq (panLang.Call (Some(Some(Local,r_key),None)) (strlit "u256_sub") prime_args)
(Assign Local c_key (Op Sub [Var Local c_key;Var Local ltp])).
Definition sub_correction:=DecCall ltp One (strlit "u256_lt") prime_args sub_tail.
Lemma sub_iteration {F} (s t:state 64 F) a b c d w :
code s=guest_table -> holds_limbs s r_key [a;b;c;d] -> has_word s c_key w -> 0<w2n w ->
evaluate(sub_correction,s)=(None,t) ->
exists i j k l w',holds_limbs t r_key [i;j;k;l] /\ has_word t c_key w' /\
2*w2n w'+sub_phase p256_modulus (limbs_value [i;j;k;l]) <
2*w2n w+sub_phase p256_modulus (limbs_value [a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
assert (D:FLOOKUP guest_table (strlit "u256_lt")=Some(quad_params,(function_body guestFn_u256_lt,One))) by (vm_compute;reflexivity).
destruct (prime_call_entry _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L) as (-> & X & Y).
rewrite (u256_lt_value _ _ _ _ _ _ _ _ _ X Y) in Run;injection Run as <- <-.
set (flag:=cmp_bit(limbs_value [a;b;c;d]<?p256_modulus)).
change (evaluate(sub_tail,set_var ltp (ValWord flag) (set_locals (locals s) (empty_locals (set_locals ls (dec_clock s)))) )=(None,v)) in Tail.
set (entry:=set_var ltp (ValWord flag) (set_locals (locals s) (empty_locals (set_locals ls (dec_clock s))))) in *.
unfold sub_tail in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
destruct (evaluate(panLang.Call _ _ _,entry)) as [[z|] mid] eqn:Sub;[discriminate Tail|].
destruct (updated_local _ _ _ _ _ Sub) as (args' & p' & ls' & sh' & res & last & A' & L' & Body & Loc).
assert (R':holds_limbs entry r_key [a;b;c;d]) by (unfold entry,holds_limbs;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert (Ds:FLOOKUP guest_table (strlit "u256_sub")=Some(quad_params,(function_body guestFn_u256_sub,quad_shape))) by (vm_compute;reflexivity).
destruct (prime_call_entry entry _ _ _ _ _ _ _ _ _ _ _ Code R' Ds A' L') as (-> & X' & Y').
destruct (p256_sub_rank _ _ _ _ _ _ _ _ X' Y' Body NZ) as (rs & Out & Lower).
destruct (sub_returns_quad _ _ _ Body) as (i & j & k & l & ->).
assert (rs=[i;j;k;l]) as -> by (apply unpack_quad;symmetry;exact Out).
assert (W:has_word mid c_key w) by (unfold has_word;rewrite Loc;unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact C).
assert (B:has_word mid ltp flag) by (unfold has_word;rewrite Loc;unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval extra.OPT_MMAP] in Tail;unfold has_word in B,W;rewrite W,B in Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as <-;exists i,j,k,l,(w-flag)%w;split.
- unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc,FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;rewrite End,FLOOKUP_pan_res_var_thm;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert (Bnd:w2n flag<=w2n w) by (unfold flag,cmp_bit;destruct (_ <? _);change (1<=w2n w) || change (0<=w2n w);lia).
rewrite word_sub_w2n by (apply WORD_LS;exact Bnd).
unfold flag,cmp_bit;destruct (limbs_value [a;b;c;d]<?p256_modulus) eqn:Test;cbn zeta in Lower;rewrite Test in Lower;exact Lower.
Qed.
End QcsP.

Module QcJs.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import QaEV Qatn.
Local Opaque evaluate.
Import lemmas.
Import Qaep Qaxn QaFp QaEV QaI5 QgS Qe5 QU.
Import SourceSemantics.
Import QN.
Local Opaque guest_table.
Import QcgU.
Import asm.
Import QcsP.
Lemma five_return {F} (s t:state 64 F) w :
evaluate(function_body guestFn_u256_add_carry,s)=(Some(panSem.Return w),t) ->
exists a b c d k,w=packed [a;b;c;d;k].
Proof.
intro E;pose proof (row_result_sound (function_body guestFn_u256_add_carry) eq_refl s t w E) as Q.
cbn [function_body guestFn_u256_add_carry body] in Q;fold zero_pair in Q.
do 4 (let lo:=fresh "lo" in let hi:=fresh "hi" in apply returned_row in Q;destruct Q as (lo & hi & Q)).
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;do 5 eexists;reflexivity.
Qed.
Definition ready {F} (s:state 64 F):=exists a b c d w,holds_limbs s r_key [a;b;c;d] /\ has_word s c_key w.
Lemma add_ready {F} (s t:state 64 F) w : code s=guest_table -> has_word s c_key w ->
evaluate(add_correction,s)=(None,t) -> ready t.
Proof.
intros Code C E;destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
unfold lookup_code in L;rewrite Code,add_carry_decl in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct (five_return _ _ _ Run) as (i & j & k & l & carry & ->).
set (entry:=set_var sa (packed [i;j;k;l;carry]) (set_locals (locals s) u)) in *.
assert (V:holds_limbs entry sa [i;j;k;l;carry]) by (unfold entry,holds_limbs;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (W:has_word entry c_key w) by (unfold entry,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct (add_tail_effect entry v w _ _ _ _ _ V W Tail) as [R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold holds_limbs|unfold has_word];rewrite End,FLOOKUP_pan_res_var_thm;assumption.
Qed.
Lemma sub_ready {F} (s t:state 64 F) w : code s=guest_table -> has_word s c_key w ->
evaluate(sub_correction,s)=(None,t) -> ready t.
Proof.
intros Code C E;destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
set (entry:=set_var ltp ret (set_locals (locals s) u)) in *.
unfold sub_tail in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
destruct (evaluate(panLang.Call _ _ _,entry)) as [[z|] mid] eqn:Sub;[discriminate Tail|].
assert (Cm:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) Code).
destruct (quad_assigned _ _ _ _ _ sub_quad Cm Sub) as (i & j & k & l & R).
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval extra.OPT_MMAP] in Tail.
destruct (FLOOKUP (locals mid) c_key) as [[[cw]| | ]|];try discriminate Tail;
destruct (FLOOKUP (locals mid) ltp) as [[[fw]| | ]|];try discriminate Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as <-;exists i,j,k,l,(cw-fw)%w;split.
- unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R.
- unfold has_word;rewrite End,FLOOKUP_pan_res_var_thm;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcJs.

Module QcJt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import QaEV Qatn.
Local Opaque evaluate.
Import lemmas.
Import Qaep Qaxn QaFp QaEV QaI5 QgS Qe5 QU.
Import SourceSemantics.
Import QN.
Local Opaque guest_table.
Import QcgU.
Import asm.
Import QcsP.
Import QcJs QcG QaF QaO QQ QkT Qhh.
Definition correction_guard (negative:bool) :exp 64 :=
let z:=panLang.Const(n2w 0) in let c:=Var Local c_key in if negative then Cmp Less c z else Cmp Less z c.
Lemma guard_witness {F} neg (s:state 64 F) v : eval s (correction_guard neg)=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s c_key w /\ 0<w2n w.
Proof.
destruct neg;cbn [correction_guard eval];destruct (FLOOKUP (locals s) c_key) as [[[w]| | ]|] eqn:W;try discriminate;
intros [= <-] NZ;exists w;split;try exact W;destruct (N.eq_dec (w2n w) 0) as [Z|];try lia.
all:assert (w=n2w 0) as -> by (apply word_eq_w2n;exact Z);contradiction NZ;reflexivity.
Qed.
Definition correction_body (negative:bool):=if negative then add_correction else sub_correction.
Definition correction_rank (negative:bool) (w:word 64) r:=if negative then
2*debt w+add_phase quad_modulus p256_modulus r else 2*w2n w+sub_phase p256_modulus r.
Definition correction_limit:=2*radix+3.
Lemma rank_room neg w r:1+correction_rank neg w r<correction_limit.
Proof.
unfold correction_limit,correction_rank,debt,add_phase,sub_phase;pose proof (w2n_lt w) as B;change (w2n w<radix) in B;
destruct neg,(w2n w=?0),(r<?quad_modulus-p256_modulus),(r<?p256_modulus);lia.
Qed.
Definition correction_inv {F} neg (s:state 64 F) n:=mapped s /\ (n=correction_limit \/ exists a b c d w,
holds_limbs s r_key [a;b;c;d] /\ has_word s c_key w /\ n=1+correction_rank neg w (limbs_value [a;b;c;d])).
Theorem correction_budget {F} neg price : @fine_budget F statement_steps (correction_body neg) price ->
let loop:=While (correction_guard neg) (correction_body neg) in
@fine_budget F statement_steps loop (statement_steps loop+(statement_steps loop+price)*correction_limit).
Proof.
intros Paid loop s r t k Map Run Ok Work.
eapply (ranked_fine_work statement_steps _ _ (correction_inv neg) price);[|exact (conj Map (or_introl eq_refl))|exact Run|exact Ok|exact Work].
intros st n v out u [M I] G NZ Clock E good;split;[intro h;exact (Paid (dec_clock st) out u h M E good)|].
destruct (guard_witness _ _ _ G NZ) as (w & W & Pos).
assert (Npos:0<n) by (destruct I as [->|(a & b & c & d & cw & R & C & ->)];[unfold correction_limit|];lia).
destruct out as [out|];[destruct out|];try exact Npos.
- exfalso;apply (no_continue_checked (correction_body neg) ltac:(destruct neg;reflexivity) _ _ E).
- assert (M':mapped u) by exact (mapped_preserved _ _ _ _ E (M:mapped (dec_clock st))).
destruct I as [->|(a & b & c & d & cw & R & C & ->)].
+ assert (V:ready u) by (destruct neg;[exact (add_ready (dec_clock st) u _ (proj1 M) W E)|exact (sub_ready (dec_clock st) u _ (proj1 M) W E)]).
destruct V as (i & j & k' & l & w' & Rt & Wt).
exists (1+correction_rank neg w' (limbs_value [i;j;k';l]));split;[apply rank_room|split;[exact M'|right;do 5 eexists;eauto]].
+ assert (cw=w) as -> by (unfold has_word in C,W;rewrite C in W;now injection W).
assert (D:exists i j k' l w',holds_limbs u r_key [i;j;k';l] /\ has_word u c_key w' /\
correction_rank neg w' (limbs_value [i;j;k';l])<correction_rank neg w (limbs_value [a;b;c;d])).
{ destruct neg;[exact (add_iteration (dec_clock st) u _ _ _ _ _ (proj1 M) R W Pos E)|exact (sub_iteration (dec_clock st) u _ _ _ _ _ (proj1 M) R W Pos E)]. }
destruct D as (i & j & k' & l & w' & Rt & Wt & Lt).
exists (1+correction_rank neg w' (limbs_value [i;j;k';l]));split;[lia|split;[exact M'|right;do 5 eexists;eauto]].
Qed.
End QcJt.

Module QcsQ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qan0 QayB.
Open Scope N_scope.

Import asm.
Import QaNL QatH Qatn QN QQ.
Import Qe5 QaCB.
Import QgS Qaxn QaFo Qa9M.
Import Qaep QaBy.
Import QaFp QaF QcG Qf4 QOy QayB.
Local Opaque evaluate guest_table.
Import QhH QaqL QrO QbV.
Import Qzk QrL QdG.
Import Qb7q.
Import QcsF QcJt QQ QgF QcG QaF QaO.
Definition reduction_seed:=add_with_ticks bn_table (strlit "p256_fp_reduce").
Definition correction_extra c (g:exp 64) b:=option_map (fun cost=>(statement_steps (While g b)+cost)*correction_limit) (normal_quote c b).
Definition reduction_tail d:=let p:=function_body d in suffix_at (prefix_length p) p.
Definition reduction_quote c d:=let p:=function_body d in sum_grades (prefix_price c (prefix_length p) p)
(normal_quote_using (correction_extra c) c (reduction_tail d)).
Lemma actual_correction {F} c neg n : @normal_env F c ->
correction_extra c (correction_guard neg) (correction_body neg)=Some n ->
@fine_budget F statement_steps (While (correction_guard neg) (correction_body neg))
(statement_steps (While (correction_guard neg) (correction_body neg))+n).
Proof.
intros env;unfold correction_extra;destruct (normal_quote c (correction_body neg)) as [price|] eqn:Q;[|discriminate].
intros [= <-];exact (correction_budget neg price (@normal_quote_sound F _ env _ _ Q)).
Qed.
Lemma reduction_sound {F} c d n : @normal_env F c -> (d=guestFn_p256_fp_mul \/ d=guestFn_p256_fp_sqr) ->
reduction_quote c d=Some n -> @fine_budget F statement_steps (function_body d) n.
Proof.
intros env choice;unfold reduction_quote;destruct (prefix_price c _ _) as [a|] eqn:A,(normal_quote_using _ _ _) as [b|] eqn:B;try discriminate.
intros [= <-];apply (@prefix_price_sound F _ env _ _ _ A b).
refine (@normal_quote_using_sound F _ _ env _ _ _ B).
destruct choice as [->| ->].
all: repeat split;first [exact (@actual_correction F c true _ env)|exact (@actual_correction F c false _ env)|intro q;first [exact (@actual_correction F c true q env)|exact (@actual_correction F c false q env)]].
Qed.
Definition p256_mul_work:=9112691572412518501134.
Definition p256_sqr_work:=9112691572412518500836.
Example checked_reduction_prices :
(reduction_quote (normal_lookup reduction_seed) guestFn_p256_fp_mul,reduction_quote (normal_lookup reduction_seed) guestFn_p256_fp_sqr)=
(Some p256_mul_work,Some p256_sqr_work).
Proof. vm_compute;reflexivity. Qed.
Import Qe5 Qaep.
Definition reduction_table:=reduction_seed |+ (strlit "p256_fp_mul",p256_mul_work) |+ (strlit "p256_fp_sqr",p256_sqr_work).
Local Opaque bn_table reduction_quote normal_lookup.
Lemma reduction_table_sound {F} : @normal_env F (normal_lookup reduction_table).
Proof.
assert (env:@normal_env F (normal_lookup reduction_seed)) by (apply add_with_ticks_sound,bn_table_sound).
assert (M:FLOOKUP guest_table (strlit "p256_fp_mul")=Some(quad_params,(function_body guestFn_p256_fp_mul,quad_shape))) by (vm_compute;reflexivity).
assert (S:FLOOKUP guest_table (strlit "p256_fp_sqr")=Some([(strlit "a",quad_shape)],(function_body guestFn_p256_fp_sqr,quad_shape))) by (vm_compute;reflexivity).
pose proof (@put_body_bound F reduction_seed _ _ _ _ _ env M (@reduction_sound F _ _ _ env (or_introl eq_refl) (f_equal fst checked_reduction_prices))) as mid.
exact (@put_body_bound F _ _ _ _ _ _ mid S (@reduction_sound F _ _ _ env (or_intror eq_refl) (f_equal snd checked_reduction_prices))).
Qed.
End QcsQ.

Module QcgV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qan0 QayB.
Open Scope N_scope.

Import asm.
Import QaNL QatH Qatn QN QQ.
Import Qe5 QaCB.
Import QgS Qaxn QaFo Qa9M.
Import Qaep QaBy.
Import QaFp QaF QcG Qf4 QOy QayB.
Local Opaque evaluate guest_table.
Import QhH QaqL QrO QgF QbV.
Import Qzk QrL QdG.
Import QcsQ.
Definition p256_seed := List.fold_left add_with_ticks
(List.map strlit ["p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_set_infinity";"p256_set_affine";"p256_ec_double";"p256_ec_add_affine"]) reduction_table.
Definition p256_table := List.fold_left add_with_ticks (List.map strlit ["p256_verify";"pre_p256verify"])
(add_down p256_seed (strlit "p256_ec_mul2")).
Lemma p256_table_sound {F} : @normal_env F (normal_lookup p256_table).
Proof.
apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)).
apply add_down_sound,(fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)),reduction_table_sound.
Qed.
End QcgV.

Module QcgW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import Qatn.
Local Opaque evaluate.
Import Qe5 QN QbE5.
Import QbE6.
Local Opaque guest_table evaluate.
Import QQ QbJz QcG QdG QaO QaF Qf4 QrO QcgV QaCB Qaxn QaBy.
Definition bls_loop key aux:=While (half_guard key) (bls_half_body key aux).
Definition zero_six:list(word 64):=[n2w 0;n2w 0;n2w 0;n2w 0;n2w 0;n2w 0].
Lemma zero_six_digits a b c d e f:limbs_value [a;b;c;d;e;f]=0 -> [a;b;c;d;e;f]=zero_six.
Proof. cbn [limbs_value];intro Z;unfold zero_six;repeat f_equal;apply word_eq_w2n;match goal with |- w2n ?w = _ => change (w2n w=0);lia end. Qed.
Lemma bls_zero_timeout {F} key aux (s:state 64 F) : key<>aux -> code s=guest_table ->
holds_limbs s key zero_six -> has_six s aux -> fst(evaluate(bls_loop key aux,s))=Some TimeOut.
Proof.
intros D;remember (clock s) as n eqn:Eq;revert s Eq;induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros st Eq Code A X.
assert (G:eval st (half_guard key)=Some(ValWord(n2w 1))) by (unfold holds_limbs in A;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite A;reflexivity).
unfold bls_loop;rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;cbn [ValWord bool_decide negb].
destruct (clock st=?0) eqn:T;[reflexivity|];apply N.eqb_neq in T;rewrite fix_clock_evaluate.
destruct (evaluate(bls_half_body key aux,dec_clock st)) as [r u] eqn:Run.
destruct (classical_dec (r=Some TimeOut)) as [->|Ok];[reflexivity|].
destruct (bls_half_iteration (dec_clock st) u _ _ _ _ _ _ _ _ _ D Code A X Run Ok) as (-> & Z & Y & _).
pose proof (evaluate_clock _ _ _ _ Run) as Bound;cbn [dec_clock set_clock clock] in Bound.
exact (IH (clock u) ltac:(lia) u eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ Run) Code) Z Y).
Qed.
Lemma six_even_guard {F} (s:state 64 F) key a b c d e f :
holds_limbs s key [a;b;c;d;e;f] ->
eval s (half_guard key)=Some(ValWord(cmp_bit(N.even(limbs_value [a;b;c;d;e;f])))).
Proof.
intro H;unfold holds_limbs in H;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(ValWord(if bool_decide(word_and a (n2w 1)=n2w 0) then n2w 1 else n2w 0))=
Some(ValWord(cmp_bit(N.even(limbs_value [a;b;c;d;e;f]))))).
change (limbs_value [a;b;c;d;e;f]) with (w2n a+18446744073709551616*limbs_value [b;c;d;e;f]).
rewrite N.even_add,N.even_mul;change (N.even 18446744073709551616) with true;rewrite Bool.orb_true_l.
assert (Mask:word_and a (n2w 1)=(if N.even(w2n a) then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change (n2w (N.land (w2n a) 1)=(if N.even(w2n a) then n2w 0 else n2w 1):>word 64);destruct (w2n a) as [|[p|p|]];reflexivity. }
rewrite Mask;destruct (N.even(w2n a));reflexivity.
Qed.
Definition bls_shift_inv {F} key aux (s:state 64 F) n:=mapped s /\ has_six s aux /\ exists a b c d e f,
holds_limbs s key [a;b;c;d;e;f] /\ 0<limbs_value [a;b;c;d;e;f] /\ n=N.log2(limbs_value [a;b;c;d;e;f]).
Lemma bls_positive_work {F} key aux price : key<>aux -> @fine_budget F statement_steps (bls_half_body key aux) price ->
forall (s:state 64 F) r t k n,bls_shift_inv key aux s n -> evaluate(bls_loop key aux,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (bls_loop key aux) s=Some k ->
k<=statement_steps (bls_loop key aux)+(statement_steps (bls_loop key aux)+price)*n.
Proof.
intros D Paid s r t k n I E nt W;eapply (ranked_fine_work statement_steps _ _ (bls_shift_inv key aux) price);[|exact I|exact E|exact nt|exact W].
intros st z v o u (M & X & a & b & c & d & e & f & A & P & ->) G NZ Clock B ok.
split;[intro h;exact (Paid (dec_clock st) _ _ h M B ok)|].
destruct (bls_half_iteration (dec_clock st) u key aux _ _ _ _ _ _ _ D (proj1 M) A X B ok) as (-> & Post & Y & Keep).
rewrite (six_even_guard _ _ _ _ _ _ _ _ A) in G.
destruct (N.even(limbs_value [a;b;c;d;e;f])) eqn:Ev;[|change (Some(ValWord(n2w 0))=Some(ValWord v)) in G;injection G as <-;contradiction].
assert (1<limbs_value [a;b;c;d;e;f]) by (destruct (limbs_value [a;b;c;d;e;f]) as [|[p|p|]];try discriminate Ev;lia).
destruct (half_log_decreases _ H) as [Pos Less].
exists (N.log2(N.div2(limbs_value [a;b;c;d;e;f])));split;[exact Less|].
split;[exact (mapped_preserved _ _ _ _ B M)|split;[exact Y|]].
exists (half_word a b),(half_word b c),(half_word c d),(half_word d e),(half_word e f),(word_lsr f 1).
split;[exact Post|];change (0<limbs_value(half_limbs [a;b;c;d;e;f]) /\ N.log2(N.div2(limbs_value [a;b;c;d;e;f]))=N.log2(limbs_value(half_limbs [a;b;c;d;e;f])));rewrite half_limbs_value;auto.
Qed.
Definition bls_half_price c key aux :=
option_map (fun cost=>let g:=statement_steps(bls_loop key aux) in g+(g+cost)*383) (normal_quote c (bls_half_body key aux)).
Theorem bls_half_price_sound {F} c key aux price: @normal_env F c -> key<>aux -> bls_half_price c key aux=Some price ->
forall (s:state 64 F),mapped s -> has_six s key -> has_six s aux -> work_at s (bls_loop key aux) price.
Proof.
intros env D Q s M (a & b & h & d & e & f & A) X.
destruct (N.eq_dec (limbs_value [a;b;h;d;e;f]) 0) as [Z|P].
- rewrite (zero_six_digits _ _ _ _ _ _ Z) in A;pose proof (bls_zero_timeout _ _ _ D (proj1 M) A X) as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- unfold bls_half_price in Q;destruct (normal_quote _ _) as [cost|] eqn:B;[|discriminate Q];injection Q as <-.
intros r t k E nt W;set (n:=N.log2(limbs_value [a;b;h;d;e;f])).
assert (I:bls_shift_inv key aux s n) by (split;[exact M|split;[exact X|exists a,b,h,d,e,f;split;[exact A|split;[lia|reflexivity]]]]).
pose proof (bls_positive_work key aux cost D (@normal_quote_sound F _ env _ _ B) s r t k n I E nt W) as Paid.
set (g:=statement_steps(bls_loop key aux));change (k<=g+(g+cost)*383);eapply N.le_trans;[exact Paid|change (g+(g+cost)*n<=g+(g+cost)*383);apply N.add_le_mono_l,N.mul_le_mono_l].
pose proof (limbs_below_modulus [a;b;h;d;e;f]) as R;change (limbs_value [a;b;h;d;e;f]<2^384) in R.
assert (Pos:0<limbs_value [a;b;h;d;e;f]) by lia;apply (proj1 (N.log2_lt_pow2 _ _ Pos)) in R;unfold n;lia.
Qed.
Import QgF.
End QcgW.

Module QcsR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import Qatn.
Local Opaque evaluate.
Import Qe5 QN QbE5.
Import QbE6.
Local Opaque guest_table evaluate.
Import QQ QbJz QcG QdG QaO QaF Qf4 QrO QcgV QaCB Qaxn QaBy.
Import QcgW.
Theorem bls_half_loop_normal {F} key aux (s t:state 64 F) a b c d e f :
key<>aux -> code s=guest_table -> holds_limbs s key [a;b;c;d;e;f] -> has_six s aux ->
evaluate(bls_loop key aux,s)=(None,t) ->
exists i j k l m o,holds_limbs t key [i;j;k;l;m;o] /\ halves_to (limbs_value [a;b;c;d;e;f]) (limbs_value [i;j;k;l;m;o]) /\
has_six t aux /\ other_locals key aux s t.
Proof.
intro D;remember (clock s) as n eqn:Eq;revert s t a b c d e f Eq.
induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros s t a b c d e f Eq Code H A E.
unfold bls_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite (six_even_guard _ _ _ _ _ _ _ _ H) in E.
destruct (N.even(limbs_value [a;b;c;d;e;f])) eqn:G;cbn [cmp_bit ValWord bool_decide negb] in E.
2:{ injection E as <-;exists a,b,c,d,e,f;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct (clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct (evaluate(bls_half_body key aux,dec_clock s)) as [r u] eqn:B.
assert (nt:r<>Some TimeOut) by (intros ->;discriminate E).
destruct (bls_half_iteration (dec_clock s) u _ _ _ _ _ _ _ _ _ D Code H A B nt) as [-> [W [Au Keep]]].
pose proof (evaluate_clock _ _ _ _ B) as bound;cbn [dec_clock set_clock clock] in bound.
destruct (IH (clock u) ltac:(lia) u t (half_word a b) (half_word b c) (half_word c d) (half_word d e) (half_word e f) (word_lsr f 1)
eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ B) Code) W Au E)
as (i & j & k & l & m & o & Ht & Step & At & Tail).
exists i,j,k,l,m,o;split;[exact Ht|];split.
- apply strip_even;[exact G|];change (halves_to (limbs_value(half_limbs [a;b;c;d;e;f])) (limbs_value [i;j;k;l;m;o])) in Step.
rewrite half_limbs_value in Step;exact Step.
- split;[exact At|];intros name NK NA;rewrite Tail,Keep by assumption;reflexivity.
Qed.
End QcsR.

Module QcgX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qan0 QayB.
Open Scope N_scope.

Import asm.
Import QaNL QatH Qatn QN.
Import Qe5 Qf4.
Import QaBy QaCB QcG QQ QrO QgF QdG QbV QaF Qxo Qi5.
Import QaFo QbJz QcgW QcsR QcgV.
Definition bls_step_body:=outer_step guestFn_bls_fp_inv_raw.
Definition bls_first_exit:=seq_head bls_step_body.
Definition bls_second_exit:=seq_head(seq_tail 1 bls_step_body).
Definition bls_update:=seq_tail 4 bls_step_body.
Lemma bls_body_eq:bls_step_body=Seq bls_first_exit (Seq bls_second_exit
(Seq (bls_loop u_key x1_key) (Seq (bls_loop v_key x2_key) bls_update))).
Proof. reflexivity. Qed.
Definition bls_step_quotes := (normal_quote (normal_lookup p256_table) bls_first_exit,
normal_quote (normal_lookup p256_table) bls_second_exit,bls_half_price (normal_lookup p256_table) u_key x1_key,bls_half_price (normal_lookup p256_table) v_key x2_key,
normal_quote (normal_lookup p256_table) bls_update).
Definition bls_iteration_quote :=
match bls_step_quotes with (Some a,Some b,Some c,Some d,Some e)=>Some (1+(a+(1+(b+(1+(c+(1+(d+e))))))))
| _=>None end.

Lemma keep_six_after {F} key aux (s t:state 64 F) name : other_locals key aux s t ->
name<>key -> name<>aux -> has_six s name -> has_six t name.
Proof. intros K D E (a & b & c & d & e & f & V);exists a,b,c,d,e,f;unfold holds_limbs;rewrite K by assumption;exact V. Qed.
Local Opaque p256_table normal_lookup normal_quote bls_half_price.
Theorem bls_iteration_quote_sound {F} price : bls_iteration_quote=Some price ->
forall (s:state 64 F),mapped s -> has_six s u_key -> has_six s v_key -> has_six s x1_key ->
has_six s x2_key -> Qf4.work_at s bls_step_body price.
Proof.
intros Q s M U V X Y;unfold bls_iteration_quote,bls_step_quotes in Q.
destruct (normal_quote _ bls_first_exit) as [a|] eqn:A;[|discriminate Q].
destruct (normal_quote _ bls_second_exit) as [b|] eqn:B;[|discriminate Q].
destruct (bls_half_price (normal_lookup p256_table) u_key x1_key) as [c|] eqn:C;[|discriminate Q].
destruct (bls_half_price (normal_lookup p256_table) v_key x2_key) as [d|] eqn:D;[|discriminate Q].
destruct (normal_quote _ bls_update) as [e|] eqn:E;[|discriminate Q].
injection Q as <-;rewrite bls_body_eq;apply seq_after_work.
- intros r t k;exact (@normal_quote_sound F _ p256_table_sound _ _ A s r t k M).
- intros t T;rewrite (guard_normal_same bls_first_exit eq_refl s t T);apply seq_after_work.
+ intros r u k;exact (@normal_quote_sound F _ p256_table_sound _ _ B s r u k M).
+ intros u T2;rewrite (guard_normal_same bls_second_exit eq_refl s u T2);apply seq_after_work.
* exact (@bls_half_price_sound F _ u_key x1_key _ p256_table_sound ltac:(discriminate) C s M U X).
* intros mid Run;destruct U as (i & j & k & l & m & n & Us).
destruct (bls_half_loop_normal u_key x1_key s mid i j k l m n ltac:(discriminate)
(proj1 M) Us X Run) as (i' & j' & k' & l' & m' & n' & Ui & Half & X' & Keep).
pose proof (mapped_preserved _ _ _ _ Run M) as Mmid.
apply seq_after_work.
-- apply (@bls_half_price_sound F _ v_key x2_key _ p256_table_sound ltac:(discriminate) D mid Mmid).
all:eapply keep_six_after;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact (@normal_quote_sound F _ p256_table_sound _ _ E last r t' k0 (mapped_preserved _ _ _ _ R Mmid)).
Qed.
End QcgX.

Module QcsS.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import Qatn.
Local Opaque evaluate.
Import Qe5 QN QbE5.
Import QbE6.
Local Opaque guest_table evaluate.
Import QbJz QgS.
Import Qb0c Qaxn Qa9M QaBy.
Import QcgT QcgX QaFo.
Definition bls_side key other aux aux2 tmp:= DecCall tmp seven_shape (strlit "bls_fp_sub_raw") (limb_args key other)
(Seq (Assign Local key (low_six tmp)) (panLang.Call (Some(Some(Local,aux),None)) (strlit "bls_fp_sub") (limb_args aux aux2))).
Lemma bls_side_effect {F} (s t:state 64 F) key other aux aux2 tmp a b :
key<>tmp -> aux<>tmp -> key<>aux -> code s=guest_table -> six_number s key a -> six_number s other b -> b<=a ->
evaluate(bls_side key other aux aux2 tmp,s)=(None,t) ->
six_number t key (a-b) /\ has_six t aux /\ other_locals key aux s t.
Proof.
intros KT AT KA Code X Y Le E;unfold bls_side in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & last & A & L & Sub & Tail & End).
destruct (@bls_difference_contract F s key other a b _ _ _ _ _ _ Code X Y A L Sub Le) as (i & j & k & l & m & n & carry & -> & Eq).
set (entry:=set_var tmp (packed[i;j;k;l;m;n;carry]) (set_locals (locals s) u)) in *.
assert (V:holds_limbs entry tmp [i;j;k;l;m;n;carry]) by (unfold holds_limbs,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite (low_six_eval _ _ _ _ _ _ _ _ _ V) in Tail.
destruct (is_valid_value _ _ _ _);[|discriminate Tail].
set (mid:=set_var key (six i j k l m n) entry) in *.
destruct (updated_local mid last _ _ _ Tail) as (vs & pc & ls2 & shape & value & z & Args & Lookup & Diff & Loc).
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Sub) Code).
rewrite Cm in Lookup;assert (D:FLOOKUP guest_table (strlit "bls_fp_sub")=Some([(strlit "a",six_shape);(strlit "b",six_shape)],(function_body guestFn_bls_fp_sub,six_shape))) by (vm_compute;reflexivity).
rewrite (lookup_actual _ _ _ _ _ _ _ _ _ D Lookup) in Diff.
destruct (bls_sub_six (set_locals ls2 (dec_clock mid)) z value Cm Diff) as (p0 & p1 & p2 & p3 & p4 & p5 & ->).
split.
- exists i,j,k,l,m,n;split;[|exact Eq];unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);try congruence;reflexivity.
- split;[exists p0,p1,p2,p3,p4,p5;unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;repeat destruct (decide _);congruence || reflexivity|].
intros z0 K A0;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid,entry;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence.
Qed.
End QcsS.

Module QcJu.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import Qatn.
Local Opaque evaluate.
Import Qe5 QN QbE5.
Import QbE6.
Local Opaque guest_table evaluate.
Import QbJz QgS.
Import Qb0c Qaxn Qa9M QaBy.
Import QcgT QcgX QaFo.
Import QcsS.
Import asm.
Definition bls_values {F} (s:state 64 F) a b:=six_number s u_key a /\ six_number s v_key b /\ has_six s x1_key /\ has_six s x2_key.
Lemma transfer_six_number {F} (s t:state 64 F) k n : FLOOKUP(locals t) k=FLOOKUP(locals s) k -> six_number s k n -> six_number t k n.
Proof. intros Eq (a & b & c & d & e & f & H & V);exists a,b,c,d,e,f;split;[unfold holds_limbs;rewrite Eq;exact H|exact V]. Qed.
Lemma transfer_six {F} (s t:state 64 F) k : FLOOKUP(locals t) k=FLOOKUP(locals s) k -> has_six s k -> has_six t k.
Proof. intros Eq (a & b & c & d & e & f & H);exists a,b,c,d,e,f;unfold holds_limbs;rewrite Eq;exact H. Qed.
Lemma transfer_bls {F} (s t:state 64 F) a b :
(forall k,k<>strlit "ult" -> FLOOKUP(locals t) k=FLOOKUP(locals s) k) ->
bls_values s a b -> bls_values t a b.
Proof.
intros Loc (U & V & X & Y);repeat split;
first [eapply transfer_six_number;[apply Loc;discriminate|eassumption]|eapply transfer_six;[apply Loc;discriminate|eassumption]].
Qed.
Definition bls_select : prog 64 :=If (Cmp asm.Equal (Var Local(strlit "ult"))(panLang.Const(n2w 0)))
(bls_side u_key v_key x1_key x2_key (strlit "d")) (bls_side v_key u_key x2_key x1_key (strlit "e")).
Lemma bls_update_eq : bls_update=DecCall (strlit "ult") One (strlit "bls_fp_lt_raw") [Var Local u_key;Var Local v_key] bls_select.
Proof. reflexivity. Qed.
Local Opaque guest_table evaluate.
Theorem bls_update_decreases {F} (s t:state 64 F) a b : code s=guest_table ->
bls_values s a b -> N.odd a=true -> N.odd b=true -> evaluate(bls_update,s)=(None,t) ->
exists i j,bls_values t i j /\ inverse_rank i j<inverse_rank a b.
Proof.
intros Code I Oa Ob E;rewrite bls_update_eq in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & w & u & last & A & L & C & Branch & End).
destruct I as (U & V & X & Y).
pose proof (@bls_compare_contract F s u_key v_key a b args p ls sh w u Code U V A L C) as ->.
set (entry:=set_var (strlit "ult") (ValWord(cmp_bit(a<?b))) (set_locals (locals s) u)) in *.
assert (Mid:bls_values entry a b).
{ eapply (transfer_bls s);[|repeat split;assumption].
intros k D;unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (Out:forall n m,bls_values last n m -> bls_values t n m).
{ intros n m;apply transfer_bls;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct (decide _);congruence. }
assert (Code':code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ C) Code).
destruct Mid as (U' & V' & X' & Y').
unfold bls_select in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body eval] in Branch.
assert (G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(cmp_bit(a<?b)))) by
(unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct (a<?b) eqn:Ord;cbn [cmp_bit ValWord asm.word_cmp bool_decide negb] in Branch.
- apply N.ltb_lt in Ord.
destruct (bls_side_effect entry last v_key u_key x2_key x1_key (strlit "e") b a ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Code' V' U' ltac:(lia) Branch) as [New [Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+ eapply transfer_six_number;[apply Keep;discriminate|exact U'].
+ exact New.
+ eapply transfer_six;[apply Keep;discriminate|exact X'].
+ exact Coeff.
+ unfold inverse_rank;apply N.add_lt_mono_l,odd_difference_rank;assumption || lia.
- apply N.ltb_ge in Ord.
destruct (bls_side_effect entry last u_key v_key x1_key x2_key (strlit "d") a b ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Code' U' V' Ord Branch) as [New [Coeff Keep]].
exists (a-b),b;split;[apply Out;repeat split|].
+ exact New.
+ eapply transfer_six_number;[apply Keep;discriminate|exact V'].
+ exact Coeff.
+ eapply transfer_six;[apply Keep;discriminate|exact Y'].
+ unfold inverse_rank;apply N.add_lt_mono_r,odd_difference_rank;assumption.
Qed.
End QcJu.

Module Qc7l.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import Qatn.
Local Opaque evaluate.
Import Qe5 QN QbE5.
Import QbE6.
Local Opaque guest_table evaluate.
Import QbJz QgS.
Import Qb0c Qaxn Qa9M QaBy.
Import QcgT QcgX QaFo.
Import QcsS.
Import asm.
Import QOy QcJu QcgW QcsR Qiv Qhh QcG QaF QQ Qf4 QdG.
Lemma bls_numeric_half {F} key aux (s t:state 64 F) a : key<>aux -> code s=guest_table ->
six_number s key a -> has_six s aux -> evaluate(bls_loop key aux,s)=(None,t) ->
exists n,six_number t key n /\ N.odd n=true /\ inverse_operand_rank n<=inverse_operand_rank a /\ has_six t aux /\ other_locals key aux s t.
Proof.
intros D Code (i & j & k & l & m & n & A & <-) X E.
destruct (bls_half_loop_normal key aux s t i j k l m n D Code A X E) as (a & b & c & d & e & f & V & Step & Xt & Keep).
destruct (halves_properties _ _ Step) as [P [Odd Bound]];exists (limbs_value [a;b;c;d;e;f]);split;[|auto].
exists a,b,c,d,e,f;auto.
Qed.
Theorem bls_back {F} (s t:state 64 F) a b :
code s=guest_table -> bls_values s a b -> evaluate(bls_step_body,s)=(None,t) ->
exists i j,bls_values t i j /\ inverse_rank i j<inverse_rank a b.
Proof.
intros Code (U & V & X & Y) E;rewrite bls_body_eq in E.
destruct (sequence_normal _ _ _ _ E) as (st & Fst & E1);rewrite (guard_normal_same bls_first_exit eq_refl s st Fst) in E1.
destruct (sequence_normal _ _ _ _ E1) as (st2 & Snd & E2);rewrite (guard_normal_same bls_second_exit eq_refl s st2 Snd) in E2.
destruct (sequence_normal _ _ _ _ E2) as (mid & Uloop & E3).
destruct (sequence_normal _ _ _ _ E3) as (last & Vloop & Tail).
destruct (bls_numeric_half u_key x1_key s mid a ltac:(discriminate)
Code U X Uloop) as (i & Ui & Oi & Li & Xm & Keep).
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Uloop) Code).
assert (Vm:six_number mid v_key b) by (eapply transfer_six_number;[apply Keep;discriminate|exact V]).
assert (Ym:has_six mid x2_key) by (eapply transfer_six;[apply Keep;discriminate|exact Y]).
destruct (bls_numeric_half v_key x2_key mid last b ltac:(discriminate)
Cm Vm Ym Vloop) as (j & Vj & Oj & Lj & Yt & Keep2).
assert (I:bls_values last i j).
{ repeat split;try assumption;first [eapply transfer_six_number;[apply Keep2;discriminate|eassumption]|
eapply transfer_six;[apply Keep2;discriminate|eassumption]]. }
destruct (bls_update_decreases last t i j (eq_trans (evaluate_code_invariant _ _ _ _ Vloop) Cm) I Oi Oj Tail)
as (n & m & Out & Less);exists n,m;split;[exact Out|unfold inverse_rank in *;lia].
Qed.

Definition bls_outer_loop :=While (panLang.Const (n2w 1)) bls_step_body.
Definition bls_outer_inv {F} (s:state 64 F) n :=mapped s /\ exists a b,bls_values s a b /\ n=1+inverse_rank a b.
Lemma number_six {F} (s:state 64 F) key n : six_number s key n -> has_six s key.
Proof. intros (a & b & c & d & e & f & H & V);exists a,b,c,d,e,f;exact H. Qed.
Lemma six_width {F} (s:state 64 F) key n : six_number s key n -> n<2^384.
Proof. intros (a & b & c & d & e & f & H & <-);exact (limbs_below_modulus [a;b;c;d;e;f]). Qed.
Lemma bls_no_continue {F} : forall s t:state 64 F,evaluate(bls_step_body,s)<>(Some panSem.Continue,t).
Proof.
rewrite bls_body_eq;repeat apply seq_no_continue;
first [apply guarded_no_continue;reflexivity|apply while_catches_continue|apply no_continue_checked;reflexivity].
Qed.
Local Opaque bls_iteration_quote.
Lemma bls_outer_loop_work {F} price : bls_iteration_quote=Some price -> forall (s:state 64 F) n,
bls_outer_inv s n -> work_at s bls_outer_loop (statement_steps bls_outer_loop+(statement_steps bls_outer_loop+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply (ranked_fine_work statement_steps _ _ (@bls_outer_inv F) price);
[|exact I|exact E|exact nt|exact W].
intros st m g z u (M & a & b & Inv & ->) G NZ Clock Run ok.
split.
- destruct Inv as (U & V & X & Y).
intro j;exact (@bls_iteration_quote_sound F price Q (dec_clock st) M (number_six _ _ _ U) (number_six _ _ _ V) X Y z u _ Run ok).
- destruct z as [z|].
+ destruct z;try lia;exfalso;exact (bls_no_continue _ _ Run).
+ destruct (bls_back (dec_clock st) u _ _ (proj1 M) Inv Run) as (i & j & Next & Less).
exists (1+inverse_rank i j);split;[lia|];split;[exact (mapped_preserved _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition bls_outer_loop_quote :=option_map (fun p=>let g:=statement_steps bls_outer_loop in g+(g+p)*1535) bls_iteration_quote.
Theorem bls_outer_loop_quote_sound {F} n : bls_outer_loop_quote=Some n -> forall (s:state 64 F) a b,
mapped s -> bls_values s a b -> work_at s bls_outer_loop n.
Proof.
intros Q s a b M I r t k E nt W;unfold bls_outer_loop_quote in Q.
destruct bls_iteration_quote as [p|] eqn:P;[|discriminate Q];injection Q as <-.
assert (Inv:bls_outer_inv s (1+inverse_rank a b)) by (split;[exact M|exists a,b;auto]).
pose proof (@bls_outer_loop_work F p P s _ Inv r t k E nt W) as Bound.
destruct I as [U [V _]];pose proof (inverse_width_rank 384 a b ltac:(lia) (six_width _ _ _ U) (six_width _ _ _ V)) as Cap.
set (g:=statement_steps bls_outer_loop) in *;change (inverse_rank a b<=1534) in Cap.
change (k<=g+(g+p)*1535);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qc7l.

Module QcJv.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qan0 QayB.
Open Scope N_scope.

Import QaNL QatH.
Import Qatn.
Local Opaque evaluate.
Import Qe5 QN QbE5.
Import QbE6.
Local Opaque guest_table evaluate.
Import QbJz QgS.
Import Qb0c Qaxn Qa9M QaBy.
Import QcgT QcgX QaFo.
Import QcsS.
Import asm.
Import QOy QcJu QcgW QcsR Qiv Qhh QcG QaF QQ Qf4 QdG.
Import QcgV Qc7l QhH Qaih Qxo QgT QgF QrO.
Definition bls_routine :=function_body guestFn_bls_fp_inv_raw.
Definition bls_entry_tail:=match bls_routine with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition bls_zero_test :=seq_head bls_entry_tail.
Definition bls_initializers :=seq_tail 1 bls_entry_tail.
Definition bls_after_loop :=seq_tail 1 (drop_declarations bls_initializers).
Definition bls_zero_fn:=function_body guestFn_bls_fp_is_zero.
Definition bls_routine_quote :=match normal_quote (normal_lookup p256_table) bls_zero_fn,
normal_quote (normal_lookup p256_table) bls_zero_test, bls_outer_loop_quote,
normal_quote (normal_lookup p256_table) bls_after_loop with
| Some a,Some b,Some c,Some d=>Some (statement_steps bls_routine+(a+(1+(b+declaration_work bls_initializers (1+(c+d))))))|_,_,_,_=>None end.

Lemma shape_is_six (v0:v 64):shape_of v0=six_shape -> six_words v0.
Proof.
destruct v0 as [|vs|];try discriminate;intro H.
do 6 (let x:=fresh "x" in destruct vs as [|x vs];[discriminate H|];destruct x as [[x]| | ];try discriminate H).
destruct vs;[do 6 eexists;reflexivity|discriminate H].
Qed.
Lemma bls_init_ready {F} (s:state 64 F) (P:state 64 F->Prop) : mapped s ->
(forall u a b,mapped u -> bls_values u a b -> P u) -> checked_declarations s bls_initializers P.
Proof.
intros M use;cbn [bls_initializers seq_tail bls_entry_tail bls_routine function_body guestFn_bls_fp_inv_raw body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct (shape_is_six v Sv) as (a & b & c & d & e & f & ->).
destruct (shape_is_six w Sw) as (h & k & l & m & n & o & ->).
injection Iv as <-;injection Jv as <-.
apply (use _ (limbs_value [a;b;c;d;e;f]) (limbs_value [h;k;l;m;n;o]));[exact M|].
repeat split.
- exists a,b,c,d,e,f;split;[unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists h,k,l,m,n,o;split;[unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists (n2w 1),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists (n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Local Opaque p256_table normal_lookup normal_quote bls_outer_loop_quote.
Lemma bls_routine_quote_sound {F} price : bls_routine_quote=Some price ->
forall (s:state 64 F),mapped s ->
Qf4.work_at s bls_routine price.
Proof.
intros Q s M;unfold bls_routine_quote in Q.
destruct (normal_quote _ bls_zero_fn) as [a|] eqn:Z;[|discriminate Q].
destruct (normal_quote _ bls_zero_test) as [b|] eqn:T;[|discriminate Q].
destruct bls_outer_loop_quote as [c|] eqn:Loop;[|discriminate Q].
destruct (normal_quote _ bls_after_loop) as [d|] eqn:D;[|discriminate Q].
injection Q as <-;apply (scoped_cost s (strlit "az") One (strlit "bls_fp_is_zero") [Var Local(strlit "a")] bls_entry_tail a (1+(b+declaration_work bls_initializers (1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert (Decl:FLOOKUP guest_table (strlit "bls_fp_is_zero")=Some([(strlit "a",six_shape)],(bls_zero_fn,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Decl in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split.
- intros r t k;exact (@normal_quote_sound F _ p256_table_sound _ _ Z entry r t k M).
- intros ret u E;set (st:=set_var (strlit "az") ret (set_locals (locals s) u)).
assert (Mu:mapped u) by exact (mapped_preserved _ entry u _ E M).
change (Qf4.work_at st (Seq bls_zero_test bls_initializers) (1+(b+declaration_work bls_initializers (1+(c+d))))).
apply seq_after_work;[intros r t k;exact (@normal_quote_sound F _ p256_table_sound _ _ T st r t k Mu)|].
intros v Test;rewrite (guard_normal_same bls_zero_test eq_refl st v Test).
apply checked_prefix;apply bls_init_ready;[exact Mu|].
intros mid n m Mm I;change (Qf4.work_at mid (Seq bls_outer_loop bls_after_loop) (1+(c+d))).
apply seq_after_work;[exact (@bls_outer_loop_quote_sound F _ Loop mid n m Mm I)|].
intros last R r t k;exact (@normal_quote_sound F _ p256_table_sound _ _ D last r t k (mapped_preserved _ _ _ _ R Mm)).
Qed.
Definition bls_inverse_work:=325364813.
Example checked_bls_inverse : bls_routine_quote=Some bls_inverse_work.
Proof. vm_compute;reflexivity. Qed.
Import QrL.
Definition bls_inverse_table:=p256_table |+ (strlit "bls_fp_inv_raw",bls_inverse_work).
Lemma bls_inverse_table_sound {F} : @normal_env F (normal_lookup bls_inverse_table).
Proof.
assert (D:FLOOKUP guest_table (strlit "bls_fp_inv_raw")=Some([(strlit "a",six_shape)],(bls_routine,six_shape))) by (vm_compute;reflexivity).
apply (@put_body_bound F p256_table _ _ _ _ _ p256_table_sound D).
intros s r t k M;exact (@bls_routine_quote_sound F _ checked_bls_inverse s M r t k).
Qed.
End QcJv.

Module Qc7m.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT Qan0 QayB.
Open Scope N_scope.

Import asm.
Import QaNL QatH Qatn QN QQ.
Import Qe5 QaCB.
Import QgS Qaxn QaFo Qa9M.
Import Qaep QaBy.
Import QaFp QaF QcG Qf4 QOy QayB.
Local Opaque evaluate guest_table.
Import QhH QaqL QrO QgF QbV.
Import Qzk QrL QdG.
Import QcJv.
Definition bls_helpers:=List.map strlit ["bls_fp_inv";"g1_normalize";"g1_encode";"bls_g1_add_exec";"pre_bls_g1_add";"fp2_inv";"g2_normalize";"g2_encode";"bls_g2_add_exec";"pre_bls_g2_add";"swu_sqrt_division_fp";"swu_g1";"map_fp_to_g1";"bls_map_fp_to_g1_exec";"pre_bls_map_fp_to_g1";"swu_sqrt_division_fp2";"swu_g2";"map_fp2_to_g2";"bls_map_fp2_to_g2_exec";"pre_bls_map_fp2_to_g2";"bls_g1_msm_exec";"pre_bls_g1_msm";"bls_g2_msm_exec";"pre_bls_g2_msm";"pair_accumulate";"fp6_inv";"fp12_inv";"fp12_final_exp";"bls_pairing_exec";"pre_bls_pairing";"kzg_decompress_g1";"kzg_load_g1";"kzg_verify";"kzg_point_evaluation_exec";"pre_kzg_point_evaluation"].
Definition bls_prices:=List.fold_left add_with_ticks bls_helpers bls_inverse_table.
Lemma bls_prices_sound {F}:@normal_env F (normal_lookup bls_prices).
Proof. apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)),bls_inverse_table_sound. Qed.
End Qc7m.

Module Qa5m.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qhm QU QdQ Qd0 Qyi QaYM Qa0d QcG QQ QdG QaO QaF Qq1.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import QsE QrO QgF QN QT.
Import Ast.
Open Scope N_scope.
Import QaM.
Import Qc7k Qzk QrL Qc7m QaqL.
Definition signed_pos key:=Cmp Less (panLang.Const(n2w 0)) (Var Local key):exp 64.
Lemma signed_positive_taken {F} key (s:state 64 F) v:
eval s (signed_pos key)=Some(ValWord v) -> v<>n2w 0 -> exists w,has_word s key w /\ 0<w2n w.
Proof.
cbn [signed_pos eval];destruct (FLOOKUP (locals s) key) as [[[w]| | ]|] eqn:H;try discriminate.
intros A nz;exists w;split;[exact H|];destruct (N.eq_dec (w2n w) 0) as [Z|];[|lia].
assert (w=n2w 0) as -> by (apply word_eq_w2n;exact Z);injection A as <-;contradiction nz;reflexivity.
Qed.
Lemma signed_countdown_fine {F} key rest b : framed key rest=true ->
let body:=Seq (subtract_one key) rest in @fine_budget F statement_steps body b ->
let p:=While (signed_pos key) body in forall (s:state 64 F) r t k,mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k ->
k<=statement_steps p+(statement_steps p+b)*ordered_index w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st key) b);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u [Map ->] G nz _ run ok;split.
- intros h H;exact (paid (dec_clock st) res u h Map run ok H).
- destruct (signed_positive_taken _ _ _ G nz) as (w & local & pos).
rewrite (ordered_index_word _ _ _ _ local).
assert (pred:w2n (w-n2w 1)%w=w2n w-1) by (rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change ((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as [exit|];[destruct exit|];try exact pos.
all:pose proof (decrement_then_frame key rest (dec_clock st) u w _ local keep run I) as step;
exists (w2n w-1);split;[lia|split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ step);lia]].
Qed.

Definition modexp_seed m:=add_with_ticks (register_bn_division m) (strlit "bn_mod").
Lemma modexp_seed_sound {F} m:@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (modexp_seed m)).
Proof. intro E;apply add_with_ticks_sound,register_bn_division_sound,E. Qed.
Definition exp_extra c g b:=option_map (fun price=>(statement_steps (While g b)+price)*(dimword 64-1)) (normal_quote c b).
Definition exp_quote c:=normal_quote_using (exp_extra c) c (function_body guestFn_modexp).
Lemma exp_quote_sound {F} c n : @normal_env F c -> exp_quote c=Some n -> @fine_budget F statement_steps (function_body guestFn_modexp) n.
Proof.
intro env;apply normal_quote_using_sound;[exact env|].
cbn [function_body guestFn_modexp body loop_obligations];repeat split.
match goal with |- forall j,exp_extra c ?g (Seq ?head ?tail)=Some j -> _ =>
set (rest:=tail);change head with (subtract_one (strlit "t"));change g with (signed_pos (strlit "t")) end.
intros j;unfold exp_extra;destruct (normal_quote _ _) as [price|] eqn:Q;[|discriminate].
intros [= <-] s r t k M E ok W.
pose proof (signed_countdown_fine (strlit "t") rest price ltac:(reflexivity) (@normal_quote_sound F _ env _ _ Q) s r t k M E ok W) as H.
eapply N.le_trans;[exact H|apply N.add_le_mono_l,N.mul_le_mono_l];unfold ordered_index.
destruct (FLOOKUP _ _) as [[[w]| | ]|];try apply N.le_0_l;pose proof (w2n_lt w) as Lt;change (w2n w<18446744073709551616) in Lt;change (w2n w<=18446744073709551615);lia.
Qed.
Definition exp_price:=2109106183089924738311444891210203504175570656824480969523461.
Definition exp_table:=modexp_seed bls_prices |+ (strlit "modexp",exp_price).
Example checked_exp_cost:exp_quote (normal_lookup (modexp_seed bls_prices))=Some exp_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque bls_prices exp_quote modexp_seed normal_lookup.
Lemma exp_table_sound {F}:@normal_env F (normal_lookup exp_table).
Proof.
pose proof (@modexp_seed_sound F bls_prices bls_prices_sound) as Env.
assert (D:FLOOKUP guest_table (strlit "modexp")=Some(List.map (fun k=>(strlit k,One)) ["bp";"blen";"ep";"elen";"mp";"mlen";"out"],(function_body guestFn_modexp,One))) by (vm_compute;reflexivity).
exact (@put_body_bound F _ _ _ _ _ _ Env D (@exp_quote_sound F _ _ Env checked_exp_cost)).
Qed.
Definition modexp_table:=add_with_ticks exp_table (strlit "pre_modexp").
Lemma modexp_table_sound {F}:@normal_env F (normal_lookup modexp_table).
Proof. apply add_with_ticks_sound,exp_table_sound. Qed.
End Qa5m.

Module QIO.
Import Base.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaqL QT QN QaF QaO QJ QQ QgF QdG QU Qf4 QOz.
Open Scope N_scope.
Import QyE Q0Y Q2d QaGJ QrL.
Definition add_counted_call m name:=match FLOOKUP guest_table name with
|Some(_, (body,_))=>match counted_quote(normal_lookup m) 2 body with
| Some n=>m |+ (name,n)|None=>m end |None=>m end.
Lemma add_counted_reached {F} root (s:state 64 F) m name :
reached_env root s (normal_lookup m) -> reached_env root s (normal_lookup(add_counted_call m name)).
Proof.
intro Env;unfold add_counted_call;destruct(FLOOKUP guest_table name) as [[ps [b sh]]|] eqn:D;[|exact Env].
destruct(counted_quote _ _ _) as [j|] eqn:Q;[|exact Env].
exact(reached_put root s m name ps b sh j Env D (reached_counted_quote root s _ 2 Env b j Q)).
Qed.
Definition inverse_table pre:= scalar_table |+ (strlit "fq12_inv",pre).
Definition check_table pre:=add_counted_call (inverse_table pre)(strlit "bn254_pairing_check").
Definition pairing_table_pre pre:=add_counted_call (check_table pre)(strlit "pre_alt_bn128_pairing_check").
Import Qa5m.
Local Opaque scalar_table modexp_table normal_lookup guest_table counted_quote.
Lemma inverse_reached_env {F} root (s:state 64 F) inv :
reached_budget root s (function_body guestFn_fq12_inv) inv -> reached_env root s (normal_lookup(inverse_table inv)).
Proof.
intro Inv;apply(reached_put root s scalar_table (strlit "fq12_inv") [(strlit "d",One);(strlit "a",One)] (function_body guestFn_fq12_inv) One inv).
- intros f ps p rt j D Q;apply everywhere_reached;exact(@scalar_table_sound F f ps p rt j D Q).
- vm_compute;reflexivity.
- exact Inv.
Qed.
Lemma collected_pairing_env {F} root (s:state 64 F) inv :
reached_budget root s (function_body guestFn_fq12_inv) inv ->reached_env root s (normal_lookup(pairing_table_pre inv)).
Proof. intro Inv;unfold pairing_table_pre,check_table;exact(add_counted_reached root s _ (strlit "pre_alt_bn128_pairing_check") (add_counted_reached root s (inverse_table inv) (strlit "bn254_pairing_check") (inverse_reached_env root s inv Inv))). Qed.

Definition import_quote base imported name p:=match normal_lookup imported name with
|Some n=>normal_quote(normal_lookup(base |+ (name,n)))p|None=>None end.
Lemma import_quote_sound {F} root (s:state 64 F) base imported name args body rt p cap :
reached_env root s (normal_lookup base) ->reached_env root s (normal_lookup imported) ->
FLOOKUP guest_table name=Some(args,(body,rt)) ->import_quote base imported name p=Some cap ->
reached_budget root s p cap.
Proof.
intros Bas Prices D;unfold import_quote;destruct(normal_lookup imported name) as [j|] eqn:Q;[|discriminate].
intro Checked;pose proof(reached_put root s base name args body rt j Bas D (Prices name args body rt j D Q)) as Env.
exact(reached_quote_sound root s _ _ Env p cap (default_loops p) Checked).
Qed.
Example pairing_declaration:FLOOKUP guest_table(strlit "pre_alt_bn128_pairing_check")=
Some([],(function_body guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma modexp_reached_env {F} root (s:state 64 F):reached_env root s (normal_lookup modexp_table).
Proof. intros f args p rt j D Q;apply everywhere_reached;exact(@modexp_table_sound F _ _ _ _ _ D Q). Qed.
Definition all_precompile_work {F} root (s:state 64 F) inv cap
(Inv:reached_budget root s (function_body guestFn_fq12_inv) inv) :=
import_quote_sound root s modexp_table (pairing_table_pre inv) (strlit "pre_alt_bn128_pairing_check")
[] (function_body guestFn_pre_alt_bn128_pairing_check) One pre_body cap
(modexp_reached_env root s) (collected_pairing_env root s inv Inv) pairing_declaration.

Abbreviation inverse_dispatch_quote inv := (import_quote modexp_table (pairing_table_pre inv) (strlit "pre_alt_bn128_pairing_check") pre_body).
Definition inverse_free_dispatch:=24199884344845902238829632352856609983107506262228795842481192904.
Definition bounded_inverse_dispatch:=124199884344845902238829632352856609983107506262228795842481192904.
Example reflected_inverse_quotes:(inverse_dispatch_quote 0,inverse_dispatch_quote (10^65))=
(Some inverse_free_dispatch,Some bounded_inverse_dispatch).
Proof. vm_compute;reflexivity. Qed.


Definition bounded_inverse_dispatch_work {F} root (s:state 64 F)
(Inv:reached_budget root s (function_body guestFn_fq12_inv) (10^65)):=
all_precompile_work root s _ _ Inv (f_equal snd reflected_inverse_quotes).
End QIO.

Module Qr3.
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
Import QrV QIO.
Definition ether_deps:=List.map strlit ["htab_item";"htab_del";"jdel";"jset";"set_account";"destroy_storage";"destroy_account";"u256_is_zero";"u256_add";"acct_is_empty";"modify_state_commit";"acct_copy";"create_ether";"mul64x64";"u256_mul"].
Definition ether_table:=fold_left add_counted_call ether_deps system_table.
Definition ether_lookup:=normal_lookup ether_table.
Definition ether_loops:=counted_loop_extra ether_lookup 1.
Definition withdraw_calls:=[strlit "incorporate_tx_into_block"].
Definition withdraw_symbol f:=if bool_decide(f=strlit "incorporate_tx_into_block") then Some(0,[f])
else option_map static_cost(ether_lookup f).
Definition withdrawals_shape:=open_loop_quote ether_loops withdraw_symbol (function_body guestFn_process_withdrawals).
Definition withdrawals_fixed:=91707334739996094044070975941090572139322628231525354636366121820823336204167638.
Example withdrawals_reflect:withdrawals_shape=Some(withdrawals_fixed,withdraw_calls).
Proof. vm_compute;reflexivity. Qed.
Import QrL.
Local Opaque system_table.
Lemma ether_lookup_sound {F}:@normal_env F ether_lookup.
Proof.
unfold ether_lookup,ether_table;refine(fold_selected add_counted_call (fun m=>@normal_env F (normal_lookup m)) ether_deps _ ether_deps system_table (fun b H=>H) system_lookup_sound).
intros m f Env _;unfold add_counted_call;destruct(FLOOKUP guest_table f) as [[ps [b sh]]|] eqn:D;[|exact Env].
destruct(counted_quote _ _ _) as [j|] eqn:Q;[|exact Env].
exact(put_body_bound m f ps b sh j Env D (counted_quote_sound _ 2 Env b j Q)).
Qed.
Local Opaque ether_lookup.
Definition withdrawals_env (inc:N) f:=if bool_decide(f=strlit "incorporate_tx_into_block") then Some inc else ether_lookup f.
Theorem withdrawal_work {F} root (start:state 64 F) inc:
reached_budget root start (function_body guestFn_incorporate_tx_into_block) inc ->
reached_budget root start (function_body guestFn_process_withdrawals) (withdrawals_fixed+inc).
Proof.
intro Merge.
assert(Env:reached_env root start (withdrawals_env inc)).
{ intros f ps p sh n D;unfold withdrawals_env;destruct(bool_decide _) eqn:F0.
- apply bool_decide_spec in F0;subst;intros [= <-];use_decl D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block (@nil (mlstring*shape)) One Merge.
- intros Q;apply everywhere_reached;exact(ether_lookup_sound _ _ _ _ _ D Q). }
assert(Q:quoted_by (fun _:mlstring=>inc) withdrawals_shape (normal_quote_using ether_loops (withdrawals_env inc) (function_body guestFn_process_withdrawals))).
{ apply open_loop_correct;intro f;unfold withdraw_symbol,withdrawals_env;destruct(bool_decide _);[|apply static_quoted].
intros c [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
specialize(Q _ withdrawals_reflect);change (normal_quote_using ether_loops (withdrawals_env inc) (function_body guestFn_process_withdrawals)=Some(withdrawals_fixed+(inc+0))) in Q;rewrite N.add_0_r in Q.
refine(reached_quote_sound root start ether_loops (withdrawals_env inc) Env _ _ _ Q).
unfold function_body;cbn [guestFn_process_withdrawals body loop_obligations];repeat apply conj;try exact I.
intros v P;unfold ether_loops in P;cbn [counted_loop_extra] in P.
match type of P with context[normal_quote_using ?e ?env ?p]=>destruct(normal_quote_using e env p) eqn:Row;[|discriminate] end.
exact(terminating_iteration_price _ _ _ _ P (counted_quote_sound _ 0 ether_lookup_sound _ _ Row)).
Qed.
End Qr3.

Module QHY.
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
Import QDu QrL.
Definition access_leaf_table:=validation_prices |+ (strlit "htab_find_leaf",167189148973).
Definition access_helpers:=List.map strlit ["htab_item";"htab_has"].
Definition access_calls:=fold_left add_with_ticks access_helpers access_leaf_table.
Definition access_check:=function_body guestFn_validate_block_access_list_gas_limit.
Definition access_check_quote:=counted_quote (normal_lookup access_calls) 2 access_check.
Definition access_check_price:=1792744387588633399111040715717100026696692364388999.
Lemma access_check_reflects:access_check_quote=Some access_check_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque validation_prices.
Lemma access_calls_sound {F}:@normal_env F (normal_lookup access_calls).
Proof.
apply(fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) access_helpers
(fun a b H _=>add_with_ticks_sound a b H) access_helpers access_leaf_table (fun b H=>H)).
apply(put_body_bound validation_prices (strlit "htab_find_leaf") [(strlit "t",One);(strlit "key",One)]
(function_body guestFn_htab_find_leaf) One 167189148973);[apply validation_prices_sound|vm_compute;reflexivity|].
apply (@from_ticks_sound F _ (2+mapped_cells));[vm_compute;reflexivity|exact mapped_leaf_budget].
Qed.
Theorem block_access_gas_work {F}:@fine_budget F statement_steps access_check access_check_price.
Proof. exact(counted_quote_sound _ 2 access_calls_sound _ _ access_check_reflects). Qed.
End QHY.
