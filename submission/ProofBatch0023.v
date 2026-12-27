From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0019 ProofBatch0016 ProofBatch0005 ProofBatch0009 ProofBatch0012 ProofBatch0007 ProofBatch0004 ProofBatch0003 ProofBatch0011 ProofBatch0006 ProofBatch0014 ProofBatch0017 ProofBatch0018 ProofBatch0020 ProofBatch0021 ProofBatch0010 ProofBatch0015 ProofBatch0008 ProofBatch0013 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.

Module Qtz.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT Qb5 QrM QpO Qec Qbf Qc5 QaU Qac QU QY Qc0 Qa6.
Open Scope N_scope.

Import extra.
Import panLang.
Import panProps.
Import QbQ QgT QZ QaC Qe6 Qfr QaF QaO Qpo Qaj QbO QbM QbB.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition halted_active {F} (s:state 64 F):=eval s (gas_load(strlit "ev")104)=Some(ValWord(n2w 0)).



Lemma halted_frame_selection {F} (s t:state 64 F) k:
halted_active s ->evaluate(frame_step_select,s)=(None,t) ->source_work statement_steps frame_step_select s=Some k ->
t=set_var(strlit "done")(ValWord(n2w 1))s /\ (k=9 \/ k=16).
Proof.
intros Halt E W;destruct(choose_frame_step _ _ _ _ _ E W) as [(-> & ->)|(j & Next & J & ->)].
- split;[reflexivity|left;reflexivity].
- rewrite evaluate_eqn in Next;cbn [evaluate_body] in Next.
rewrite source_work_unfold in J;cbn [work_layer] in J.
lazymatch type of Next with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 1))) by
(change(eval s (Cmp asm.Equal (gas_load(strlit "ev")104)(Const(n2w 0)))=Some(ValWord(n2w 1)));
unfold halted_active in Halt;cbn [eval] in *;rewrite Halt;reflexivity);rewrite Off in Next,J end.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Next,J.
destruct(assignment_state _ _ _ _ Next) as (v & [= <-] & ->).
split;[reflexivity|right;injection J as <-;reflexivity].
Qed.

Lemma halted_iteration_cleanup {F} (s t:state 64 F) k:
halted_active s ->evaluate(frame_iteration,s)=(None,t) -> source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k.
Proof.
intros Stop E W;destruct(scoped_step_work _ _ _ _ _ _ _ E W) as (v & u & n & [= <-] & Body & N & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body N) as (mid & j & h & Sel & J & Fin & H & ->).
destruct(halted_frame_selection (before_selection s) mid j Stop Sel J) as (-> & Cases).
exists (set_var(strlit "done")(ValWord(n2w 1))(before_selection s)),u,h.
split;[exact Sel|split;[apply Qba.bind_same|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h)) in K;lia.
Qed.
Definition needs_cleanup {F} (s:state 64 F):=halted_active s \/frame_stopped s.



Fixpoint stop_work es:=match es with
| []=>0 | e::tl=>(match e with opcode_returned b _=>if bool_decide(b=n2w 0) then event_work e else 0 | _=>0 end)+stop_work tl end.
End Qtz.

Module QiW.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QoZ QG QT QQ Qax QJ QS8 Qxl QE4 QzI QKW.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QGP QwY Qb4 QEJ QtM QWv QJz QN.
Import QHV QrV Qr4 QHW.
Import QuY QA7.
Import QXA QRX QSm QzC Qph.
Import QYE Qyj.
Import QZw Q0g QJy QPy Qao.
Import QgF QZC Q0E QOy QIW.
Import words.
Import QbM Qbf QpO QrM QY QcG QaF QdG QJ QbB QfG.
Import Qtz.
Definition executing {F} (s:state 64 F):=if classical_dec(needs_cleanup s) then false else true.
Definition frame_balance {F} (s:state 64 F) gas depth:=exists root rec stack live,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\pending_refunds s root rec stack /\
live_gas s live /\gas=live+refundable_total stack /\depth=N.of_nat(List.length stack).
Definition driver_active {F} (s:state 64 F):=exists w,eval s frame_guard=Some(ValWord w) /\ w<>n2w 0.
Definition row_rank g d (exec:bool):=1+4*g+2*d+(if exec then 1 else 0).








Definition row_inv {F} root (start s:state 64 F) j:=
reached root start frame_loop s /\ mapped s /\
((~driver_active s /\ j=0) \/ exists g d,frame_balance s g d /\ j=row_rank g d (executing s)).




Import Qf4 Qxp QIs QtW.
End QiW.

Module QvA.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT Qb5 QrM QpO Qec Qbf Qc5 QaU Qac QU QY Qc0 Qa6.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Definition outside_jump (ev addr:word 64):=forall i,List.In i jump_slots ->addr<>(ev+n2w i)%w.
End QvA.

Module QDI.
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
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.

Import QaU QG9 Qcs.
Import Qac QbQ.
Import Qc5 QLk QaZ.
Import Qbf QfG QbB.
Import QbM Qe6 QbeX.

Import Qfr QdG QG1.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Import Qu4 QbBf QbG QaW Qaf ProtectedGlobal QpO QJ.




Lemma root_restore_memory {F} (s t:state 64 F):evaluate(root_finish,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(seq_done _ _ _ _ E) as (x & A & More);destruct(seq_done _ _ _ _ More) as (y & B & D).
assert(Assign:forall k n e (st u:state 64 F),evaluate(Assign k n e,st)=(None,u) ->memory u=memory st).
{ intros k n e st u;rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try discriminate.
intros [= <-];destruct k;reflexivity. }
rewrite(Assign _ _ _ _ _ D),(Assign _ _ _ _ _ B);exact (Assign _ _ _ _ _ A).
Qed.
End QDI.

Module QdL.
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
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.

Import QaU QG9 Qcs.
Import Qac QbQ.
Import Qc5 QLk QaZ.
Import Qbf QfG QbB.
Import QbM Qe6 QbeX.

Import Qfr QdG QG1.
Import ProtectedGlobal Qaoy QDt QgF QcG QQ.
Import Qu4 QiL QrR QbV.
Import QcsJ QJ QrL QGW Qec Qhm.
Local Opaque cleanup_table normal_quote guest_table.
Import Q2s QbM Qbf Qfr Qec.
Lemma frame_loop_enter {F} (s:state 64 F):
enters_loop frame_guard s=true -> exists w,eval s frame_guard=Some(ValWord w) /\ w<>n2w 0 /\ clock s<>0.
Proof.
unfold enters_loop;destruct(eval s frame_guard) as [[[w]| | ]|] eqn:Guard;try discriminate.
intros Both;apply Bool.andb_true_iff in Both as (Test & Time);exists w;split;[reflexivity|].
apply Bool.negb_true_iff in Test,Time;apply N.eqb_neq in Time;split;[intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence|exact Time].
Qed.
Definition initial_frames {F} (s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))s.
Lemma reaches_frame_loop {F} (s:state 64 F):
reached (function_body guestFn_run_frames) s frame_loop (initial_frames s).
Proof.
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply dec_run;reflexivity].
Qed.
End QdL.

Module Qc7j.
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
Import Qak2 QbE7 Qaae Qaen QaL Qbu QQ.
Import QbBf QblD Qaya Qec Qbf Qfr QaU Qc5 Qaj QbM Qac QdL QbOo QbT4 QbJH Qa2F.



Definition event_reservation {F} (s:state 64 F) e fee:Prop:=match e with
| opcode_returned b j=>if access_opcode b then
exists pc z rv f paid next inner before after amount,
let at_call:=frame_call_state (before_selection s) pc in
let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc /\eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\source_work statement_steps dispatcher entry=Some j /\
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\fee=w2n amount /\
access_debit (function_body f) (set_locals FEMPTY(dec_clock entry)) paid next inner before after amount /\
(helper_write_layout (after_access(function_body f)) next ->reservation_observed f next inner before after amount)
else fee=0
| _=>fee=0 end.




Inductive reservation_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| reservation_end s:reservation_trace s s [] []
| reservation_next s u t e es fee fees:
event_reservation (dec_clock s) e fee ->evaluate(frame_iteration,dec_clock s)=(None,u) ->
reservation_trace u t es fees ->reservation_trace s t (e::es) (fee::fees).
End Qc7j.

Module Qc7k.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import QpO QDI QbBf Qc7j QcY Qfr Qbf Qec QbM QbJH QdL QbB QJ Qaa Qa5 QY QU Qaj QT QN QQ QaF QaO QbT4 QbOo.
Open Scope N_scope.

Definition root_credit {F} (s:state 64 F) root n:=exists r b,
gas_cell s root 64=panSem.Word r /\gas_cell s root 72=panSem.Word b /\n=w2n r+w2n b.
End Qc7k.

Module Qna.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QT QU Qaj QaT Qat Qaq Qae Qax QpO Qg8 QY QaW QcY Qkc QZ QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.









Theorem heap_root_gas_layout {F} (s t:state 64 F) parent prev msg len reg bank ret:
mapped s ->guest_arenas s ->w2n msg+176<=scratchStart ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s (strlit "kind")(n2w 0) ->has_word s (strlit "msg") msg ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word reg ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t rec 16=panSem.Word(n2w 0) /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
w2n rec+104<=w2n child /\w2n child+280<=dimword 64 /\
gas_cell t child 64=panSem.Word reg /\gas_cell t child 72=panSem.Word bank /\live_gas t (w2n reg+w2n bank).
Proof.
intros Map (hp & fp & sp & (Hp & Fp & Sp) & Lo & Cap & Floor & Order & _) Range Ev Cur K Msg Len Fit G B Run.
destruct(frame_open_saved_link _ _ _ _ _ _ _ (proj1 Map) Ev Cur K Msg Run) as (child & rec & Ret & Active & Current & P & V & Kind & Payload).
destruct(frame_open_disjoint_memory s t parent (n2w 0) msg fp sp len reg bank ret Map Ev (ex_intro _ prev Cur) K Msg Fp Sp Order
ltac:(left;lia) ltac:(pose proof(w2n_lt fp);lia) Len Fit G B Run)
as (p & _ & Result & _ & Gap & _ & Reg & Bank & r & Rc & Pos).
rewrite Ret in Result;injection Result as <-;rewrite Current in Rc;injection Rc as <-.
exists child,rec;split;[exact Ret|split;[exact Current|split;[exact Kind|split;[exact Active|split;[exact Pos|split;[pose proof(w2n_lt sp);lia|split;[exact Reg|split;[exact Bank|]]]]]]]].
exists child,rec,reg,bank,0;repeat first [assumption|split|lia];apply saved_root;try lia;try exact Kind;pose proof(w2n_lt sp);lia.
Qed.
End Qna.

Module Qb7.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaL Qbu QJ Qag.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem before_mark_state {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\memory_globals t=memory_globals u.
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
End Qb7.

Module QeP.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qna QaL Qb7 Qbs Qbu Qag QJ Qaa Qa5 Qcy Qao QaS QN QT QU Qaj QY QpO Qax QQ.
Open Scope N_scope.

Definition open_mark:=binding_name "child".
Definition root_open:=DecCall(strlit "child") One (strlit "frame_open") [loc "msg";Const(n2w 0)]
(Seq Skip (Seq preparation prepared)).
Example open_site:prefix_target open_mark [strlit "msg"] process_body=Some root_open.
Proof. reflexivity. Qed.


Local Opaque process_body preparation prepared guest_table evaluate.
Local Lemma root_lookup tab (msg:word 64) pc ls sh:
FLOOKUP tab (strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One)) ->
lookup_code tab (strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->
pc=function_body guestFn_frame_open /\FLOOKUP ls (strlit "msg")=Some(ValWord msg) /\FLOOKUP ls (strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
End QeP.

Module Qqz.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QoZ QG QT QQ Qax QJ QS8 Qxl QE4 QzI QKW.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QGP QwY Qb4 QEJ QtM QWv QJz QN.
Import QHV QrV Qr4 QHW.
Import QuY QA7.
Import QXA QRX QSm QzC Qph.
Import QYE Qyj.
Import QZw Q0g QJy QPy Qao.
Import QgF QZC Q0E QOy QIW.
Import words.
Import QbM Qbf QpO QrM QY QcG QaF QdG QJ QbB QfG.

Import QiW QvA Qb5 Qtz Qpo QbO Qbo Qfr QaU Qc5 QU Qa6 Qec Qac QDI Qc7k QeP.
Local Opaque guest_table evaluate dispatcher.
Definition stop_slots:list N:=[0;104].
Definition stop_helpers:=List.map strlit ["pc_add"].
Definition outside_stop (ev addr:word 64):=forall i,List.In i stop_slots ->addr<>(ev+n2w i)%w.
Lemma stop_event_cells {F} (s t:state 64 F) j ev:
panSem.code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
event_step (dec_clock s) t (opcode_returned(n2w 0) j) ->
globals t=globals s /\forall addr,outside_stop ev addr ->memory t addr=memory s addr.
Proof.
intros C Ev (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry(frame_call_state(before_selection(dec_clock s))pc)(w2w(n2w 0:word 8))) in Work,Run.
assert(Op:has_word en (strlit "op")(n2w 0)) by reflexivity.
pose proof(dispatched_stop_halts en z ev rv j C Op Ev Run Work) as (Globals & _).
pose proof(f_equal (@globals 64 F) End) as G;change(globals t=globals z) in G.
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
split;[exact(eq_trans G Globals)|].
destruct(dispatch_route_sound _ _ _ stop_route en Op) as (_ & Path & _).
rewrite Path in Run;destruct(nullary_leaf_returns _ _ en z rv C stop_lookup Run) as (v & u & Body & Mem & _).
intros addr Sep;rewrite M,Mem.
set(entry:=set_locals FEMPTY(dec_clock en)) in Body.
assert(Calls:List.forallb(slot_routine(member_name stop_helpers)stop_slots)stop_helpers=true) by reflexivity.
assert(Check:frame_writes(member_name stop_helpers)stop_slots(function_body guestFn_op_stop)=true) by reflexivity.
assert(Glob:List.forallb (QaW.preserves_key(strlit "ev") 2) stop_helpers=true) by(vm_compute;reflexivity).
pose proof(@slot_globals_checked F stop_helpers 2 Glob) as Env.
pose proof(frame_slots_separate (function_body guestFn_op_stop) entry ev _ _ addr C Ev Env (slot_calls_checked _ _ Calls) Check Sep) as Safe.
exact(run_memory_cell (function_body guestFn_op_stop) entry addr C Safe (_,_) (reached_root _ _) eq_refl _ _ Body).
Qed.
End Qqz.

Module Qff.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Definition outside_live_frame (ev addr:word 64):=w2n addr<w2n ev \/ w2n ev+280<=w2n addr.
Lemma frame_address (p:word 64) i:w2n p+i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small i) by lia;apply N.mod_small;exact H. Qed.
Lemma separated_live_slot ev addr i:outside_live_frame ev addr ->w2n ev+280<=dimword 64 ->i<280 ->
addr<>(ev+n2w i)%w.
Proof. intros Sep End I ->;unfold outside_live_frame in Sep;rewrite frame_address in Sep by lia;lia. Qed.
End Qff.

Module QzN.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QaU Qbf Qec Qac QbO QaF QaB.
Import extra.
Import Qec QbO QaF QaO.
Definition raises_directly (op:word 8):=match dispatch_route (w2w op) dispatcher with
|Some(_,Some(Raise _ _))=>true|_=>false end.


Lemma direct_dispatch_no_return {F} (s t:state 64 F) op rv:
has_word s(strlit "op")(w2w op) ->raises_directly op=true ->
evaluate(dispatcher,s)<>(Some(panSem.Return rv),t).
Proof.
intros Op;unfold raises_directly;destruct(dispatch_route (w2w op) dispatcher) as [[n [leaf|]]|] eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.
Theorem returned_byte_valid {F} (s t:state 64 F) op j:
event_step s t (opcode_returned op j) ->raises_directly op=false.
Proof.
intros (pc & z & rv & _ & _ & _ & Run & _);destruct(raises_directly op) eqn:B;[|reflexivity].
exfalso;refine(direct_dispatch_no_return (dispatch_entry(frame_call_state(before_selection s)pc)(w2w op)) z op rv _ B Run).
unfold has_word,dispatch_entry;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QzN.

Module Qee.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QaU Qbf Qec Qac QbO QaF QaB.
Import extra.
Import Qec QbO QaF QaO.
Import QzN Qac QbM Qfr Qe6 Qpw QLk.
Import Qat QaI Qhm.
Local Opaque guest_table function_body evaluate.
Lemma single_arg_word (nm:mlstring)(v:panSem.v 64):
list.LIST_REL (fun p e=>snd p=shape_of e) [(nm,One)] [v] ->exists w,v=ValWord w.
Proof.
intros Sh;inversion Sh as [|x y xs ys Eq Tail];subst x y xs ys.
destruct v as [[w]|fs|name fs];[exists w;reflexivity|discriminate Eq|discriminate Eq].
Qed.
Lemma caught_handler_body {F} (s t:state 64 F) exn:
code s=guest_table ->FLOOKUP(locals s)(strlit "err")=Some exn ->
evaluate(frame_error_call,s)=(None,t) ->
exists err ls u rv,exn=ValWord err /\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(function_body guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\state_frame t=state_frame u.
Proof.
intros C Err Call;destruct(QaO.source_work_total statement_steps frame_error_call s) as (h & H).
destruct(discard_returned_grade _ _ _ _ h Call H) as (vs & b & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn [frame_error_call extra.OPT_MMAP eval] in Args;rewrite Err in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:A;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(single_arg_word _ _ Shape) as [err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body || reflexivity.
Qed.
End Qee.

Module QbP.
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
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QFZ Qi3.
Import Qzn QqD.
Import QQ.
Import Qax Qae.
Import Parameters.
Import QcX.
Import QnS Qih QOI.
Definition release_mark_ok {F} f (s:state 64 F) :=
forall hp fp sp m,arena_pointers s hp fp sp ->has_word s(strlit "m")m ->
(f=strlit "heap_release" ->valid_heap_mark m) /\
(f=strlit "frame_mem_release" ->safe_frame_mark sp m) /\
(f=strlit "scratch_release" ->safe_scratch_mark fp m).
Import Qee.
Lemma unary_entry_value f name (vs:list(panSem.v 64)) pc ls sh expected rt:
FLOOKUP guest_table f=Some([(name,One)],(expected,rt)) ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
exists m,vs=[ValWord m] /\ FLOOKUP ls name=Some(ValWord m) /\ pc=expected.
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_ && _)%bool eqn:A;[|discriminate].
intros [= <- <- <-];apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct vs as [|v [|v' vs]]; try discriminate A.
- inversion Shape.
- destruct (single_arg_word _ _ Shape) as [m ->];exists m;repeat split.
change(FLOOKUP(FEMPTY |+ (name,ValWord m))name=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence.
- inversion Shape as [|x y xs ys E Tail];subst x y xs ys;inversion Tail.
Qed.
Theorem primitive_return_arenas {F} f vs pc ls sh (s t:state 64 F) value:
List.In f arena_functions ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->code s=guest_table ->
base_addr s=n2w sourceBase ->guest_arenas s ->release_mark_ok f (set_locals ls s) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->guest_arenas t.
Proof.
intros Listed L C Base Arenas Marks Run;cbn [arena_functions List.map List.In] in Listed.
destruct Listed as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- assert(D:FLOOKUP guest_table(strlit "mem_init")=Some([],(function_body guestFn_mem_init,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(init_arenas (set_locals ls s)t value Base Run).
- assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (n & _ & Arg & ->).
exact(heap_preserves_arenas (set_locals ls s)t n value Arenas C Arg Run).
- destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry L) as (m & -> & Arg & Body).
destruct Arenas as (hp & fp & sp & P & O).
exact(release_arenas _ _ _ s t m value L (proj1(Marks hp fp sp m P Arg) eq_refl) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj P O)))) Run).
- assert(D:FLOOKUP guest_table(strlit "scratch_alloc")=Some([(strlit "n",One)],(function_body guestFn_scratch_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (n & _ & Arg & ->).
exact(scratch_preserves_arenas (set_locals ls s)t n value Arenas C Arg Run).
- assert(D:FLOOKUP guest_table(strlit "scratch_release")=Some([(strlit "m",One)],(function_body guestFn_scratch_release,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (m & _ & Arg & ->).
destruct Arenas as (hp & fp & sp & P & O);exists hp,fp,m.
exact(restored_scratch_arenas (set_locals ls s)t hp fp sp m value P O Arg (proj2(proj2(Marks hp fp sp m P Arg)) eq_refl) Run).
- assert(D:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (n & _ & Arg & ->).
exact(frame_allocation_ordered (set_locals ls s)t value C Arenas Run).
- assert(D:FLOOKUP guest_table(strlit "frame_mem_release")=Some([(strlit "m",One)],(function_body guestFn_frame_mem_release,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (m & _ & Arg & ->).
destruct Arenas as (hp & fp & sp & P & O);exists hp,m,sp.
exact(restored_frame_arenas (set_locals ls s)t hp fp sp m value P O Arg (proj1(proj2(Marks hp fp sp m P Arg)) eq_refl) Run).
Qed.
End QbP.

Module QaQs.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Open Scope N_scope.
Import Ast.
Import QW4 QJ Qau0 Qax9 QaGD QgF QyH.
Import QaLK QayB QcG QaO QaF QQ.
Definition euclid_guard:exp 64:=panLang.Const(n2w 1).
Definition euclid_outer:=While euclid_guard euclid_pass.


Definition outer_cost:=statement_steps euclid_outer+(statement_steps euclid_outer+pass_cost)*14.
Lemma divisor_rank_cap {F} (s:state 64 F):divisor_rank s<=13.
Proof. unfold divisor_rank;destruct (FLOOKUP(locals s)(strlit "r1")) as [[[b]|fields|name fields]|];try solve[cbn;lia].
apply polynomial_rank_high;intros j k J K;lia.
Qed.


Local Opaque euclid_pass statement_steps source_work evaluate divisor_rank.
End QaQs.

Module QaQt.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Open Scope N_scope.
Import Ast.
Import QW4 QJ Qau0 Qax9 QaGD QgF QyH.
Import QaLK QayB QcG QaO QaF QQ.
Import QaL QaB QaQs.
Import extra.
Fixpoint normal_tail (mark:prog 64->bool) (key:mlstring) (p:prog 64):option(prog 64):=
if mark p then Some p else match p with
| Dec k _ _ q|DecCall k _ _ _ q=>if bool_decide(key=k) then None else normal_tail mark key q
| Seq _ q=>normal_tail mark key q
| _=>None end.
Lemma normal_tail_run {F} mark key p target:normal_tail mark key p=Some target ->
forall root (start s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
exists u last,caller_path mark target u p s /\reached root start target u /\
evaluate(target,u)=(None,last) /\ memory t=memory last /\
FLOOKUP(locals t)key=FLOOKUP(locals last)key.
Proof.
induction p;intros Q root start st t Reach E;cbn [normal_tail] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- destruct (bool_decide _) eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate E].
match type of E with context [bool_decide ?test]=>destruct (bool_decide test) eqn:Shape end;[apply bool_decide_spec in Shape|discriminate E].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> <-.
destruct(IHp Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) Tail)
as (u & last & Path & R & Run & Mem & Loc).
exists u,last;split;[eapply after_dec;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change (FLOOKUP(res_var (locals z) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _) as [Same|];[subst;assert (B:bool_decide(m=m)=true) by (apply bool_decide_spec;reflexivity);congruence|exact Loc].
- destruct(QaZ.seq_done _ _ _ _ E) as (z & A & Tail).
destruct(IHp2 Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) Tail)
as (u & last & Path & R & Run & Mem & Loc);exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct (bool_decide _) eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate E].
destruct (clock st=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [r endst] eqn:Tail;injection E as -> <-.
assert (Called:entry_call st m0 l b ls rt) by (exists vs;auto).
destruct(IHp Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) Tail)
as (u & last & Path & R & Run & Mem & Loc).
exists u,last;split;[eapply after_bind;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change (FLOOKUP(res_var (locals endst) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _) as [Same|];[subst;assert (B:bool_decide(m=m)=true) by (apply bool_decide_spec;reflexivity);congruence|exact Loc].
Qed.
Definition reduction_site_mark (p:prog 64):=match reduction_mark p with Some _=>true|None=>false end.
Example inverse_normal_tail:normal_tail reduction_site_mark (strlit "r1") euclid_pass=Some reduce_then_rotate.
Proof. reflexivity. Qed.
Lemma pass_rotation_run {F} root (start s t:state 64 F):
reached root start euclid_pass s ->evaluate(euclid_pass,s)=(None,t) ->
exists u last,caller_path reduction_site_mark reduce_then_rotate u euclid_pass s /\
reached root start reduce_then_rotate u /\ evaluate(reduce_then_rotate,u)=(None,last) /\
divisor_rank t=divisor_rank last.
Proof.
intros R E;destruct(normal_tail_run _ _ _ _ inverse_normal_tail _ _ _ _ R E) as (u & last & Path & Here & Run & Mem & Loc).
exists u,last;repeat split;try assumption;unfold divisor_rank;rewrite Loc.
destruct (FLOOKUP(locals last)(strlit "r1")) as [[[b]|fields|name fields]|];try reflexivity;exact(rank_same_memory _ _ b Mem).
Qed.
End QaQt.

Module QaBY.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Open Scope N_scope.
Import Ast.
Import QW4 QJ Qau0 Qax9 QaGD QgF QyH.
Import QaLK QayB QcG QaO QaF QQ.
Import QaL QaB QaQs.
Import extra.
Import QaQt QaM Qhi QOx.
Definition guard_falls_through (p:prog 64):=match p with If _ panLang.Break panLang.Skip=>true|_=>false end.
Lemma guarded_fallthrough {F} p (s t:state 64 F):guard_falls_through p=true ->evaluate(p,s)=(None,t) ->t=s.
Proof.
destruct p;try discriminate;destruct p1;try discriminate;destruct p2;try discriminate;intros _ E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as [[[w]|fs|nm fs]|];try discriminate E.
destruct (negb _) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;try discriminate E;congruence.
Qed.
Fixpoint incoming_slot (mark:prog 64->bool) key (p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k)) && incoming_slot mark key b
|Seq a b=>(guard_falls_through a || framed key a) && incoming_slot mark key b
|_=>false end.
Lemma incoming_slot_sound {F} mark key target (u:state 64 F) p s :
caller_path mark target u p s ->incoming_slot mark key p=true ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intros Check;[reflexivity|..];cbn [incoming_slot] in Check;rewrite H in Check;
apply Bool.andb_true_iff in Check as [Left Tail];rewrite (IHcaller_path Tail).
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true) by (apply bool_decide_spec;reflexivity);congruence|reflexivity].
- apply Bool.orb_true_iff in Left as [G|Fr];[rewrite(guarded_fallthrough _ _ _ G H0);reflexivity|exact(framed_sound _ _ Fr _ _ _ H0 Logic.I)].
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true) by (apply bool_decide_spec;reflexivity);congruence|reflexivity].
Qed.
Definition after_divisor_degree:=match euclid_pass with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example pass_initial_degree:euclid_pass=DecCall(strlit "d1") One (strlit "fq_poly_deg")
[Var Local(strlit "r1");Const(n2w 13)] after_divisor_degree.
Proof. reflexivity. Qed.
Example keeps_initial_degree:incoming_slot reduction_site_mark (strlit "d1") after_divisor_degree=true.
Proof. reflexivity. Qed.
Local Opaque after_divisor_degree reduce_then_rotate guest_table evaluate.
Lemma scanned_pass_degree {F} (s u:state 64 F) base n:
code s=guest_table ->has_word s (strlit "r1") base ->accessible_coefficients s base ->
n<13 ->has_word u (strlit "d1")(n2w n) ->
caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->n<divisor_rank s.
Proof.
intros C B Access Cap D Path;rewrite pass_initial_degree in Path;inversion Path;subst.
pose proof(incoming_slot_sound _ (strlit "d1") _ _ _ _ H10 keeps_initial_degree) as Same.
unfold has_word in D;rewrite Same in D;cbn [set_var set_locals locals] in D;rewrite FLOOKUP_UPDATE in D;injection D as ->.
destruct H5 as (vs & Args & Look & _);cbn [extra.OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H7 with evaluate(_,?entry)=_=>set (ent:=entry) in H7 end.
destruct(fq_degree_exact ent mid base _ C eq_refl eq_refl Access H7) as [[Z _]|(d & Small & V & NZ & _)].
- injection Z as Eq;change(n mod dimword 64=18446744073709551615) in Eq;rewrite N.mod_small in Eq by (change(n<18446744073709551616);lia);lia.
- injection V as Eq;change(n mod 18446744073709551616=d mod 18446744073709551616) in Eq;rewrite !N.mod_small in Eq by lia;subst d.
unfold divisor_rank;rewrite B;exact(polynomial_rank_lower s base n Cap NZ).
Qed.
End QaBY.

Module QAu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qjt.
Import Ast.

Import QsE Qli.
Import Qut.
Local Opaque evaluate.
Definition digit_nonzero := match digits_head with If g _ _=>g|_=>Const (n2w 0) end.
Lemma digits_step_exit {F} (s t:state 64 F) n exit :
has_word s (strlit "n") n -> evaluate(digits_step,s)=(Some exit,t) -> exit=panSem.Return(ValWord n) \/ exit=Error.
Proof.
intros Nw E;change digits_step with (Seq (If digit_nonzero (panLang.Return (Var Local (strlit "n"))) Skip) (subtract_one (strlit "n"))) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s digit_nonzero) as [[[bit]| | ]|];try solve [injection E as <- <-;auto].
destruct (negb _).
- rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Nw in E;destruct (_<=?_) in E;injection E as <- <-;auto.
- rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [subtract_one evaluate_body] in E;destruct (eval s _);[destruct (is_valid_value _ _ _ _)| ];try discriminate;injection E as <- <-;auto.
Qed.

Lemma digits_loop_result {F} (s t:state 64 F) n ret :
has_word s (strlit "n") n ->
evaluate(While (positive_guard (strlit "n")) digits_step,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\ w2n w<=w2n n.
Proof.
remember (clock s) as fuel;revert s n Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s n -> Slot E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s _) as [[[bit]| | ]|] eqn:G;try discriminate;destruct (negb _) eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert (Nz:bit<>n2w 0) by (intro Eq;apply (proj2 (bool_decide_spec _)) in Eq;congruence).
destruct (positive_guard_word _ _ _ G Nz) as (w & W & Pos);unfold has_word in W;rewrite Slot in W;injection W as <-.
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C].
destruct (evaluate(digits_step,dec_clock s)) as [r u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as Time;change (clock u<=clock s-1) in Time.
pose proof (digits_effect (dec_clock s) n Slot) as Delta;rewrite B in Delta.
destruct r as [res|].
- destruct (digits_step_exit (dec_clock s) u n res Slot B) as [Good|Bad];subst res;[injection E as <- <-;exists n;split;[reflexivity|lia]|discriminate].
- destruct (IH (clock u) ltac:(lia) u _ eq_refl Delta E) as (v & -> & Bound);exists v;split;[reflexivity|].
all:rewrite word_sub_w2n in Bound;[change (w2n(n2w 1:word 64)) with 1 in Bound;lia|apply WORD_LS;change (1<=w2n n);lia].
Qed.

Theorem digits_length_result {F} (s t:state 64 F) n ret :
has_word s (strlit "n") n -> evaluate(function_body guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\ w2n w<=w2n n.
Proof.
intros Slot E;change (function_body guestFn_digits_len) with (Seq (While (positive_guard (strlit "n")) digits_step) (panLang.Return (Const(n2w 0)))) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(While _ _,s)) as [[res|] u] eqn:L;[destruct res;try discriminate;injection E as -> ->;eapply digits_loop_result;eassumption|].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;[injection E as <- <-;exists (n2w 0);split;[reflexivity|apply N.le_0_l]|discriminate].
Qed.

Import QaF QaO QtQ Qq1.
Example digits_work_coefficients :
loop_prices statement_steps (function_body guestFn_digits_len)=Some(7,22).
Proof. reflexivity. Qed.

Theorem digits_length_work {F} (s t:state 64 F) n r k :
has_word s (strlit "n") n ->
evaluate(function_body guestFn_digits_len,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_digits_len) s=Some k ->
k<=7+22*w2n n.
Proof.
intros Slot Run NT Work;pose proof (reflected_loop_work _ _ _ _ s k digits_work_coefficients Work) as Bound.
rewrite Run in Bound;cbn [snd] in Bound.
assert (Ticks:clock s<=w2n n+clock t).
{ change (function_body guestFn_digits_len) with (Seq (While (positive_guard (strlit "n")) digits_step) (panLang.Return (Const(n2w 0)))) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(While _ _,s)) as [o u] eqn:L.
assert (Good:o<>Some TimeOut) by (intro Eq;subst o;injection Run as <- <-;contradiction).
pose proof (digits_scan _ _ _ L Good) as B;rewrite (ordered_index_word w2n _ _ _ Slot) in B.
destruct o;[injection Run as <- <-;exact B|].
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_) in Run;injection Run as <- <-;exact B. }
lia.
Qed.

Import QJ.
Local Opaque guest_table function_body.
Lemma length_lookup (tab:fmap mlstring (list (mlstring*shape)*(prog 64*shape))) body ptr (n:word 64) prog ls rt :
FLOOKUP tab (strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(body,One)) ->
lookup_code tab (strlit "digits_len") [ptr;ValWord n]=Some(prog,(ls,rt)) ->
prog=body /\ FLOOKUP ls (strlit "n")=Some(ValWord n).
Proof.
intros Decl Look;unfold lookup_code in Look;rewrite Decl in Look.
destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
split;[reflexivity|]. change (FLOOKUP ((FEMPTY |+ (strlit "p",ptr)) |+ (strlit "n",ValWord n)) (strlit "n")=Some(ValWord n)).
rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma digits_length_entry {F} (s:state 64 F) ptr len n prog ls rt :
code s=guest_table -> eval s len=Some(ValWord n) ->
entry_call s (strlit "digits_len") [ptr;len] prog ls rt ->
prog=function_body guestFn_digits_len /\ has_word (set_locals ls (dec_clock s)) (strlit "n") n.
Proof.
intros Code Len (args & Read & Look & _);cbn [extra.OPT_MMAP] in Read;rewrite Len in Read.
destruct (eval s ptr);[injection Read as <-|discriminate].
assert (Decl:FLOOKUP guest_table (strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by (vm_compute;reflexivity).
rewrite Code in Look;exact (length_lookup _ _ _ _ _ _ _ Decl Look).
Qed.
End QAu.

Module Qvt.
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
Import QAu QaL Qcp Qgb QU QJ QT QN Qa5 QaF QaO QgT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition scan_body:=function_body guestFn_digits_divmod.
Definition scan_suffix:=match find_binding (strlit "mm") scan_body with
|Some(DecCall _ _ _ _ p)=>p|_=>Skip end.
Definition local_arg k:exp 64:=Var Local (strlit k).
Definition length_bind k ptr len p:prog 64:=
DecCall (strlit k) One (strlit "digits_len") [local_arg ptr;len] p.
Definition scan_pair:=length_bind "n" "v" (Const(n2w 8))
(length_bind "mm" "u" (local_arg "m") scan_suffix).
Definition first_scan (p:prog 64) := match p with DecCall key _ _ _ _=>bool_decide(key=strlit "n")|_=>false end.
Example scan_prefix : prefix_target first_scan [strlit "m"] scan_body=Some scan_pair.
Proof. reflexivity. Qed.







Definition scan_keys:=map strlit ["mm";"n"].
Definition split_site (p:prog 64) := match p with Seq (If _ _ _) _=>true|_=>false end.
Definition below:=Cmp Lower (local_arg "mm") (local_arg "n").
Definition shorter:=If below (Call None (strlit "digits_to_u256") [local_arg "u"]) Skip.
Definition division_tail:=match scan_suffix with Dec _ _ _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Example guard_path : prefix_target split_site scan_keys scan_suffix=Some(Seq shorter division_tail).
Proof. reflexivity. Qed.
Definition division_args:=map local_arg ["q";"r";"u";"mm";"v";"n"].


Definition divide_call:=Call (Some(None,None)) (strlit "divmnu") division_args.
Definition finish_digits:=Call None (strlit "digits_to_u256") [local_arg "r"].


Definition div_params:=map (fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"].
Lemma division_lookup (tab:fmap mlstring (list(mlstring*shape)*(prog 64*shape))) body q r u (mm:word 64) v (n:word 64) pc ls rt :
FLOOKUP tab (strlit "divmnu")=Some(div_params,(body,One)) ->
lookup_code tab (strlit "divmnu") [q;r;u;ValWord mm;v;ValWord n]=Some(pc,(ls,rt)) ->
pc=body /\ FLOOKUP ls (strlit "m")=Some(ValWord mm) /\ FLOOKUP ls (strlit "n")=Some(ValWord n).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
set (slots:=((((((FEMPTY |+ (strlit "q",q)) |+ (strlit "r",r)) |+ (strlit "u",u)) |+ (strlit "m",ValWord mm)) |+ (strlit "v",v)) |+ (strlit "n",ValWord n))).
split;[reflexivity|];change (FLOOKUP slots (strlit "m")=Some(ValWord mm) /\ FLOOKUP slots (strlit "n")=Some(ValWord n));unfold slots;rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.

Lemma divide_arguments {F} (s:state 64 F) n m args :
has_word s (strlit "n") n -> has_word s (strlit "mm") m ->
extra.OPT_MMAP (eval s) division_args=Some args ->
exists q r u v,args=[q;r;u;ValWord m;v;ValWord n].
Proof.
intros N M A;change (eval s (local_arg "n")=Some(ValWord n)) in N;change (eval s (local_arg "mm")=Some(ValWord m)) in M.
cbn [division_args map extra.OPT_MMAP] in A;rewrite M,N in A.
destruct (eval s (local_arg "q")), (eval s (local_arg "r")), (eval s (local_arg "u")), (eval s (local_arg "v"));try discriminate.
injection A as <-;eauto 8.
Qed.



Definition scan_params:=[(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])].
Lemma scan_lookup (tab:fmap mlstring (list(mlstring*shape)*(prog 64*shape))) body u (m:word 64) d pc ls rt :
FLOOKUP tab (strlit "digits_divmod")=Some(scan_params,(body,Comb[One;One;One;One])) ->
lookup_code tab (strlit "digits_divmod") [u;ValWord m;d]=Some(pc,(ls,rt)) ->
pc=body /\ FLOOKUP ls (strlit "m")=Some(ValWord m).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
split;[reflexivity|];change (FLOOKUP (((FEMPTY |+ (strlit "u",u)) |+ (strlit "m",ValWord m)) |+ (strlit "d",d)) (strlit "m")=Some(ValWord m)).
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition packed_args:=[local_arg "u";Const(n2w 8);local_arg "b"].


Lemma packed_values {F} (s:state 64 F) args :
extra.OPT_MMAP (eval s) packed_args=Some args ->
exists u d,args=[u;ValWord(n2w 8);d].
Proof.
intro A;cbn [packed_args extra.OPT_MMAP] in A.
change (eval s (Const(n2w 8))) with (Some(ValWord(n2w 8:word 64))) in A.
destruct (eval s (local_arg "u")), (eval s (local_arg "b"));try discriminate.
injection A as <-;eauto.
Qed.
End Qvt.

Module Qab.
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
Import QaZ Qbod Qvt Qf4 Qxp QgT Qaid QbQ QaB.
Local Opaque evaluate.
Definition short_test:exp 64:=Cmp Equal (local_arg "n") (panLang.Const(n2w 1)).
Definition short_assign:prog 64:=Assign Local (strlit "j") (local_arg "m").
Definition short_finish:prog 64:=Seq (panLang.Store (local_arg "r") (local_arg "k")) (panLang.Return (panLang.Const(n2w 0))).
Definition short_case:prog 64:=Dec (strlit "d") One (panLang.Load One (local_arg "v"))
(Dec (strlit "k") One (panLang.Const(n2w 0))
(Seq short_assign (Seq short_division_loop short_finish))).
Definition long_case:=match function_body guestFn_divmnu with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition div_dispatch:=Seq (If short_test short_case panLang.Skip) long_case.
Example div_dispatch_shape : function_body guestFn_divmnu=
Dec (strlit "i") One (panLang.Const(n2w 0)) (Dec (strlit "j") One (panLang.Const(n2w 0)) div_dispatch).
Proof. reflexivity. Qed.

Fixpoint ends_with_return (p:prog 64) := match p with
|panLang.Return _=>true |Dec _ _ _ b|Seq _ b=>ends_with_return b| _=>false end.
Lemma ends_with_return_sound {F} p : ends_with_return p=true -> forall s t:state 64 F,
evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Check st fin E.
- destruct (normal_decl _ _ _ _ _ _ E) as (val & u & _ & Body & _);exact (IHp Check _ _ Body).
- destruct (seq_done _ _ _ _ E) as (u & _ & Body);exact (IHp2 Check _ _ Body).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (_<=?_)|];discriminate.
Qed.

















Import QJ.
Lemma path_mapped {F} root (s:state 64 F) p t :
mapped s -> reached root s p t -> mapped t.
Proof.
intros M R;induction R;[exact M|];destruct H;try exact IHR;
match goal with E:evaluate(_,?src)=(_,?dst) |- _=>exact (mapped_preserved _ src dst _ E IHR) end.
Qed.
End Qab.

Module QaGE.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Open Scope N_scope.
Import Ast.
Import QW4 QJ Qau0 Qax9 QaGD QgF QyH.
Import QaLK QayB QcG QaO QaF QQ.
Import QaQs QdG.
Definition inverse_body:=function_body guestFn_fq12_inv.
Definition inverse_marks (post:N)(p:prog 64):option N:=match p with
| While (panLang.Const _) _=>Some outer_cost | While _ _=>Some post|_=>None end.
Definition post_loop:=match marked_regions (inverse_marks 0) inverse_body with _::(p,_)::_=>p|_=>panLang.Skip end.


Abbreviation final_loop_quote := (counted_quote (normal_lookup scalar_table) 2 post_loop).
Definition post_cost:=37876.


Abbreviation inverse_quote := (region_quote (inverse_marks post_cost) (fun _ _=>None) (normal_lookup scalar_table) inverse_body).
Definition inverse_cost:=177627395532729877925206767894319362694054.


Local Opaque post_loop euclid_outer outer_cost region_quote normal_lookup scalar_table inverse_body.
End QaGE.

Module Qaw1.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Open Scope N_scope.
Import Ast.
Import QW4 QJ Qau0 Qax9 QaGD QgF QyH.
Import QaLK QayB QcG QaO QaF QQ.
Import QaL QaB QaQs.
Import extra.
Import QaQt QaM Qhi QOx.
Import QaBY QaQr Qau0 QayB Qax9 QaA1 Q45 Qapj Qiv QaAD.
Definition rotation_inputs {F} (s:state 64 F) n:=exists a b qb x y tmp lead inv v,
n<13 /\lead<bn_prime /\fq_inv_result lead inv /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
division_context s a b qb n lead inv /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.




Definition continuing_free (p:prog 64):Prop:=forall F (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Lemma bind_cont_free key sh f args p:continuing_free p ->continuing_free(DecCall key sh f args p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[r|] z];[destruct r|];try discriminate E.
destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(p,_)) as [r u] eqn:Run;injection E as -> _;exact(Free _ _ _ Run).
Qed.
Lemma decl_cont_free key sh e p:continuing_free p ->continuing_free(Dec key sh e p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:Run;injection E as -> _;exact(Free _ _ _ Run).
Qed.
Lemma seq_cont_free a b:continuing_free a ->continuing_free b ->continuing_free(Seq a b).
Proof. intros A B F;exact(@seq_no_continue F a b (A F)(B F)). Qed.
Lemma pass_cont_free:continuing_free euclid_pass.
Proof.
repeat first [apply bind_cont_free|apply decl_cont_free|apply seq_cont_free|
solve[intros F;apply while_catches_continue]|solve[intros F;apply no_continue_checked;reflexivity]|
solve[intros F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[w]|vs|nm vs]|];try discriminate E;destruct(negb _) in E;rewrite evaluate_eqn in E;discriminate E]].
Qed.

Import Qaa Qab QaGE.
End Qaw1.

Module QaBZ.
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
Import QU QR9 QgB QT QN QaM QY8 Qi5 QaB QaZ Qcy.
Open Scope N_scope.
Definition loop_parts(i:nat)(p:prog 64):=List.nth i (outer_loops p) (Const(n2w 0),panLang.Skip).
Definition width_parts:=loop_parts 0 (function_body guestFn_sort_elems).
Definition left_parts:=loop_parts 0 (snd width_parts).
Definition merge_parts:=loop_parts 0 (snd left_parts).
Definition copy_i_parts:=loop_parts 1 (snd left_parts).
Definition copy_j_parts:=loop_parts 2 (snd left_parts).
Definition cursor:=strlit "k".


Definition width_prefix:=match snd width_parts with Dec _ _ _ (Seq p _) =>p|_=>panLang.Skip end.
Definition double_width:=Assign Local (strlit "width") (Panop Mul [loc "width";Const(n2w 2)]).
Definition swap_tail:=Dec(strlit "swap") One (loc "src")
(Seq (Assign Local(strlit "src")(loc "dst"))(Seq(Assign Local(strlit "dst")(loc "swap")) double_width)).
Lemma width_row_shape:snd width_parts=Dec(strlit "left") One (Const(n2w 0)) (Seq width_prefix swap_tail).
Proof. reflexivity. Qed.
Lemma kept_word {F} key p (s t:state 64 F) w:
QaM.framed key p=true ->evaluate(p,s)=(None,t) ->has_word s key w ->has_word t key w.
Proof. intros Safe E W;unfold has_word;rewrite(framed_sound _ _ Safe _ _ _ E I);exact W. Qed.
Lemma assigned_value {F} key e (s t:state 64 F) w:
eval s e=Some(ValWord w) ->evaluate(Assign Local key e,s)=(None,t) ->has_word t key w.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite W in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
Lemma sort_width_step {F} (s t:state 64 F) width:
has_word s (strlit "width") width ->evaluate(snd width_parts,s)=(None,t) ->
has_word t (strlit "width") (width*n2w 2)%w.
Proof.
intros W Run;rewrite width_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (v & out & V & SeqRun & ->);apply leave_word;[discriminate|].
destruct(seq_done _ _ _ _ SeqRun) as (mid & Pre & Tail).
assert(Wm:has_word mid(strlit "width") width).
{ eapply kept_word;[|exact Pre|];[vm_compute;reflexivity|].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
destruct(normal_decl _ _ _ _ _ _ Tail) as (tmp & end_ & Tmp & Swaps & ->);apply leave_word;[discriminate|].
destruct(seq_done _ _ _ _ Swaps) as (a & A & Next).
destruct(seq_done _ _ _ _ Next) as (b & B & Double).
assert(Wb:has_word b(strlit "width") width).
{ eapply kept_word;[|exact B|];[reflexivity|];eapply kept_word;[|exact A|];[reflexivity|].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Wm. }
eapply assigned_value;[|exact Double];cbn [loc eval extra.OPT_MMAP];rewrite Wb;reflexivity.
Qed.
Definition clamp_to_n key:=If (Cmp Lower (loc "n") (Var Local key))
(Assign Local key (loc "n")) panLang.Skip.
Definition add_clamped key x y tail:=Dec key One (Op Add[Var Local x;Var Local y])
(Seq(clamp_to_n key) tail).
Lemma choose_clamp {F} key (s t:state 64 F) limit value:key<>strlit "n" ->
has_word s (strlit "n") limit ->has_word s key value ->
evaluate(clamp_to_n key,s)=(None,t) ->
has_word t key (if w2n limit <? w2n value then limit else value) /\
(forall k,k<>key ->FLOOKUP(locals t) k=FLOOKUP(locals s) k).
Proof.
intros Diff N V E;unfold clamp_to_n in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval loc] in E;rewrite N,V in E;
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;destruct(w2n limit<?w2n value).
- change (evaluate(Assign Local key (loc "n"),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body loc eval] in E;rewrite N in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
unfold has_word;cbn [set_kvar set_var set_locals locals];split;rewrite FLOOKUP_UPDATE || idtac.
+ destruct(decide(key=key));congruence.
+ intros k K;rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence.
- change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto.
Qed.
Lemma clamped_entry {F} key x y body (s t:state 64 F) a b n:
key<>strlit "n" ->has_word s x a ->has_word s y b ->has_word s (strlit "n") n ->
evaluate(add_clamped key x y body,s)=(None,t) ->exists mid out,
evaluate(body,mid)=(None,out) /\ t=leave_local s out key /\
has_word mid key (if w2n n<?w2n (a+b)%w then n else (a+b)%w) /\
(forall k,k<>key ->FLOOKUP(locals mid) k=FLOOKUP(locals s) k).
Proof.
intros Diff A B N E;destruct(normal_decl _ _ _ _ _ _ E) as (v & z & V & SQ & End).
cbn [eval extra.OPT_MMAP] in V;rewrite A,B in V.
change(Some(ValWord(a+(b+n2w 0))%w)=Some v) in V;rewrite(proj1 WORD_ADD_0) in V;injection V as <-.
destruct(seq_done _ _ _ _ SQ) as (mid & C & Tail).
set(entry:=set_var key (ValWord(a+b)%w) s) in *.
assert(Kept:forall k,k<>key ->FLOOKUP(locals entry) k=FLOOKUP(locals s) k)
by(intros k K;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence).
assert(Ne:has_word entry(strlit "n") n) by(unfold has_word;rewrite Kept by congruence;exact N).
assert(Ve:has_word entry key (a+b)%w) by(unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(choose_clamp key entry mid n _ Diff Ne Ve C) as (Vm & Rest).
exists mid,z;split;[exact Tail|split;[exact End|split;[exact Vm|intros k K;rewrite Rest,Kept by exact K;reflexivity]]].
Qed.
Definition left_tail:=match snd left_parts with
Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ tail)))=>tail|_=>panLang.Skip end.
Lemma left_row_shape:snd left_parts=add_clamped (strlit "mid")(strlit "left")(strlit "width")
(add_clamped (strlit "right")(strlit "mid")(strlit "width") left_tail).
Proof. reflexivity. Qed.

Definition sort_loop (parts:exp 64*prog 64):=While(fst parts)(snd parts).
Definition finish_left:=Assign Local(strlit "left")(loc "right").
Lemma left_tail_commit {F} (s t:state 64 F) right:
has_word s(strlit "right") right ->evaluate(left_tail,s)=(None,t) ->
has_word t(strlit "left") right.
Proof.
intros R Run;change left_tail with (Dec(strlit "i") One (loc "left")
(Dec(strlit "j") One (loc "mid") (Dec(strlit "k") One (loc "left")
(Seq(sort_loop merge_parts)(Seq(sort_loop copy_i_parts)(Seq(sort_loop copy_j_parts) finish_left)))))) in Run.
do 3 (lazymatch type of Run with evaluate(Dec ?key _ _ _,?st)=_ =>
let v:=fresh "v" in let out:=fresh "out" in let V:=fresh "V" in let Next:=fresh "Next" in
destruct(normal_decl _ _ _ _ _ _ Run) as (v & out & V & Next & ->);
apply leave_word;[discriminate|];
assert (Rn:has_word(set_var key v st)(strlit "right") right)
by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R);
clear R;rename Rn into R;clear Run;rename Next into Run end).
do 3 (let mid:=fresh "middle" in destruct(seq_done _ _ _ _ Run) as (mid & Pre & Tail);
assert(Rn:has_word mid(strlit "right") right) by
(eapply kept_word;[|exact Pre|exact R];vm_compute;reflexivity);
clear R Pre;rename Rn into R;clear Run;rename Tail into Run).
eapply assigned_value;[|exact Run];exact R.
Qed.

Definition clipped n a b : word 64:=if w2n n<?w2n (a+b)%w then n else (a+b)%w.
Lemma sort_left_step {F} (s t:state 64 F) left width n:
has_word s(strlit "left") left ->has_word s(strlit "width") width ->has_word s(strlit "n") n ->
evaluate(snd left_parts,s)=(None,t) ->
has_word t(strlit "left")(clipped n (clipped n left width) width).
Proof.
intros L W N Run;rewrite left_row_shape in Run.
destruct(clamped_entry (strlit "mid") _ _ _ _ _ _ _ _ ltac:(discriminate) L W N Run) as (a & b & Next & -> & Mid & Frame).
assert(Wa:has_word a(strlit "width") width) by(unfold has_word;rewrite Frame by discriminate;exact W).
assert(Na:has_word a(strlit "n") n) by(unfold has_word;rewrite Frame by discriminate;exact N).
destruct(clamped_entry (strlit "right") _ _ _ _ _ _ _ _ ltac:(discriminate) Mid Wa Na Next) as (c & d & End & -> & Right & _).
apply leave_word;[discriminate|];apply leave_word;[discriminate|];exact(left_tail_commit _ _ _ Right End).
Qed.

Lemma clipped_value n a b:w2n a+w2n b<18446744073709551616 ->
w2n(clipped n a b)=N.min(w2n n)(w2n a+w2n b).
Proof.
intro Fit;assert(V:w2n(a+b)%w=w2n a+w2n b) by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact Fit).
unfold clipped;rewrite V;destruct(N.ltb_spec (w2n n)(w2n a+w2n b));rewrite ?V;lia.
Qed.
Theorem sort_left_advances {F} (s t:state 64 F) left width n:
has_word s(strlit "left") left ->has_word s(strlit "width") width ->has_word s(strlit "n") n ->
w2n left<w2n n ->0<w2n width<=4294967296 ->w2n n<=4294967296 ->
evaluate(snd left_parts,s)=(None,t) ->exists next,has_word t(strlit "left") next /\
w2n next=N.min(w2n n)(w2n left+2*w2n width) /\ w2n left<w2n next.
Proof.
intros L W N Less Width Size Run; eexists;split;[exact(sort_left_step _ _ _ _ _ L W N Run)|].
assert(M:w2n(clipped n left width)=N.min(w2n n)(w2n left+w2n width)) by(apply clipped_value;lia).
rewrite clipped_value by lia;rewrite M;lia.
Qed.
End QaBZ.

Module QjO.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QoZ QG QT QQ Qax QJ QS8 Qxl QE4 QzI QKW.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QGP QwY Qb4 QEJ QtM QWv QJz QN.
Import QHV QrV Qr4 QHW.
Import QuY QA7.
Import QXA QRX QSm QzC Qph.
Import QYE Qyj.
Import QZw Q0g QJy QPy Qao.
Import QZC Q0E QOy QIW.
Import Qi5 Qig Qhi QgJ Qhg QdG QgF QaF Qhm.
Import words.
Import QdQ QU Qaw1 QaBZ QcG QQ QbB.
Import Parameters.
Definition trie_loop_on {F} (g:exp 64)(s:state 64 F):=exists w,eval s g=Some(ValWord w) /\ w<>n2w 0.


Definition trie_iter_bound:=2^64.


Definition local_index {F} (s:state 64 F) key:=ordered_index w2n s (strlit key).


Definition address_rank {F} key (s:state 64 F):=trie_iter_bound-local_index s key.
Definition scratch_index n:=N.min(scratchEnd-scratchStart)(n-scratchStart).
End QjO.

Module Qje.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ QcG QgF QdG QZC QIW Qi5 QgJ Qig Qhi Qhg QaF Qhm.
Open Scope N_scope.
Definition trie_ops_helpers:=List.map strlit ["key_to_nibbles";"mpt_nibble_key";"mpt_fail";"scratch_mark";"scratch_release";"node_hash_cached"].
Definition trie_ops_table:=fold_left add_counted_call trie_ops_helpers depth_table.








Definition outer_quote tab extra f:=normal_quote_using (fun _ _=>Some extra) (normal_lookup tab)(function_body f).






Import QjO QaBZ QdQ Qaw1 QcG QQ Qig.
Definition ins_cost:=4621034552769848181339238339137038637334541.
Definition del_cost:=9242069085572688670675209568354012160327698.
Definition fill_cost:=207414727900823564752229649694701785248421386722984913.




Definition trie_wrappers:=List.map strlit ["_mpt_delete_node";"node_rlp";"node_hash";"mpt_set";"mpt_root"].


Import QyH Q07 QbV Q2s Qli.
Local Opaque guest_table ins_cost del_cost fill_cost.
Lemma trie_base_env {F} root (start:state 64 F):reached_env root start (normal_lookup trie_ops_table).
Proof.
apply(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m)) (add_counted_reached root start)).
intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q).
Qed.
Definition insert_row:=outer_step guestFn__mpt_insert_node.
Lemma insert_fine_row {F}:@fine_budget F statement_steps insert_row (segment_price insert_row insert_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1 (@traversal_step_budgets F))]. Qed.
Lemma erase_fine_row {F}:@fine_budget F statement_steps erase_step (segment_price erase_step erase_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1(proj2 (@traversal_step_budgets F)))]. Qed.
Lemma unwind_fine_row {F}:@fine_budget F statement_steps erase_unwind (segment_price erase_unwind unwind_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1(proj2(proj2 (@traversal_step_budgets F))))]. Qed.
Lemma fill_fine_row {F}:@fine_budget F statement_steps rlp_walk (segment_price rlp_walk fill_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj2(proj2(proj2 (@traversal_step_budgets F))))]. Qed.
End Qje.

Module QOz.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT Qb5 QrM QpO Qec Qbf Qc5 QaU Qac QU QY Qc0 Qa6.
Open Scope N_scope.

Import extra.
Import panLang.
Import panProps.
Import QbQ QgT QZ QaC Qe6 Qfr QaF QaO Qpo Qaj QbO QbM QbB.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qpw Qtz QaB QLk QfG.
Lemma call_keeps_go {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(frame_dispatch_call,s)=(None,t) ->source_work statement_steps frame_dispatch_call s=Some k ->
FLOOKUP(locals t)(strlit "go")=FLOOKUP(locals s)(strlit "go").
Proof.
intros C E W;destruct(frame_fetch_byte s t E) as (b & B).
destruct(frame_call_execution _ _ _ _ C B E W) as (z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- reflexivity.
- destruct (discard_returned_grade _ _ _ _ _ Handler H) as (vs & p & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma leave_other_local {F} (s t:state 64 F) key name:key<>name ->
FLOOKUP(locals(leave_local s t key))name=FLOOKUP(locals t)name.
Proof.
intro D;unfold leave_local;cbn [set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.

Lemma guard_or_cleanup {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/eval t frame_guard=eval s frame_guard.
Proof.
intros C E W.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin,h;split;[exact Select|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h)) in K;lia.
- right;assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last;apply leave_word;[discriminate|apply leave_word;[discriminate|exact D]]. }
destruct(finish_skipped last fin h Dl Finish H) as (-> & _).
unfold frame_guard;cbn [eval];rewrite leave_other_local by discriminate;unfold last;rewrite !leave_other_local by discriminate.
rewrite(call_keeps_go (frame_call_state(before_selection s)pc) u n C Call N);unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QOz.

Module QaYN.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaL QaM QaB QJ Qiv QOz.
Open Scope N_scope.
Definition unbound_key (keys:list mlstring) name:=negb(existsb (fun x=>bool_decide(x=name)) keys).
Fixpoint check_local_post (marks:prog 64->bool) keys (p:prog 64):bool:=
if marks p then true else match p with
|Seq a b|If _ a b=>check_local_post marks keys a && check_local_post marks keys b
|Dec k _ _ b|DecCall k _ _ _ b=>unbound_key keys k && check_local_post marks keys b
|_=>forallb(fun k=>framed k p)keys end.
Section LocalPost.
Context {F:Type} (root:prog 64) (start:state 64 F) (keys:list mlstring)
(P:state 64 F->Prop) (keep:forall s t,same_slots keys s t->P s->P t)
(marks:prog 64->bool)
(marked:forall p s t,marks p=true->reached root start p s->evaluate(p,s)=(None,t)->P s->P t).
Lemma restore_post k (s t:state 64 F):unbound_key keys k=true -> P t -> P(leave_local s t k).
Proof.
intros K;apply keep;intros key In;apply leave_other_local;intro Eq;subst key.
unfold unbound_key in K;apply Bool.negb_true_iff in K.
assert(existsb (fun x=>bool_decide(x=k))keys=true) by(apply existsb_exists;exists k;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Local Opaque evaluate.
Theorem check_local_post_sound p:check_local_post marks keys p=true ->
forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;intro C;cbn [check_local_post] in C;
match type of C with context[if ?test then true else _]=>destruct test eqn:Mark end;
try solve[intros;eapply marked;eassumption].
all:try solve[intros st t R E;apply keep;intros k In;apply forallb_forall with (x:=k) in C;[exact(framed_sound k _ C st t None E I)|exact In]].
all:apply Bool.andb_true_iff in C as [A B];intros st t R E Old.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e) as [v|] eqn:Val;[|discriminate].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:T;injection E as -> <-.
apply(restore_post m st z A);eapply(IHp B);[eapply reached_child;[exact R|eapply dec_run;[exact Val|exact Sh]]|exact T|].
apply(keep st);[exact(unshadowed keys m st st v (proj1(Bool.negb_true_iff _) A))|exact Old].
- destruct(sequence_normal _ _ _ _ E) as (u & L & T);eapply(IHp2 B);[eapply reached_child;[exact R|eapply seq_right_run;exact L]|exact T|].
apply(IHp1 A st u);[eapply reached_child;[exact R|constructor]|exact L|exact Old].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e) as [[[w]| | ]|] eqn:Val;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R (branch_run e p1 p2 st w Val)) as Here.
destruct(negb _) eqn:Which;[exact(IHp1 A st t Here E Old)|exact(IHp2 B st t Here E Old)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate];destruct(clock st=?0) eqn:Clock;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(pc,set_locals ls(dec_clock st))) as [[exit|] u] eqn:Call;[destruct exit|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:Run;injection E as -> <-.
apply(restore_post m st z A);eapply(IHp B);[eapply reached_child;[exact R|exact(continuation_run m s m0 l p st pc ls rt v u (ex_intro _ vs (conj Args(conj L Clock))) Call S T)]|exact Run|].
eapply(keep st);[eapply unshadowed;exact(proj1(Bool.negb_true_iff _) A)|exact Old].
Qed.
End LocalPost.
End QaYN.

Module Qab2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Definition advance_by (delta:exp 64):prog 64:=
Seq (Assign Local(strlit "next_level")(Op Add [Var Local(strlit "level");delta]))
(Assign Local(strlit "go")(panLang.Const(n2w 1))).


Definition advance_arg (p:prog 64):option (exp 64):=match p with
|Seq (Assign Local k (Op Add [Var Local l;d])) (Assign Local g (panLang.Const w))=>
if bool_decide(k=strlit "next_level" /\l=strlit "level" /\g=strlit "go" /\w=n2w 1) then Some d else None
|_=>None end.




Definition pending_level {F} (s:state 64 F):=inactive (strlit "go") s \/ local_index s "level"<local_index s "next_level".
Definition insert_keys:=map strlit ["go";"level";"next_level"].
Lemma keep_pending {F} (s t:state 64 F):same_slots insert_keys s t ->pending_level s ->pending_level t.
Proof.
intros Keep;unfold pending_level,inactive,local_index,ordered_index,has_word;
rewrite (Keep (strlit "go") ltac:(left;reflexivity)),(Keep (strlit "level") ltac:(right;left;reflexivity)),
(Keep (strlit "next_level") ltac:(right;right;left;reflexivity));tauto.
Qed.
Local Opaque evaluate.


Definition insert_choice:=match insert_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq p _)))))=>p
|_=>panLang.Skip end.
End Qab2.

Module Qaez.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Qab2 QaZ Qi5 QbB.


Local Opaque evaluate.


Definition insert_tail:=match insert_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ p)))))=>p
|_=>panLang.Skip end.
Definition final_level_copy:=Assign Local (strlit "level")(Var Local(strlit "next_level")):prog 64.
End Qaez.

Module Q5I.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Ast.
Import QT QaT Qau QaM Qcy QZP Qcp Qda Qat QsE.
Definition prefix_scan_guard:=Cmp Lower (Var Local(strlit "i"))(Var Local(strlit "n")):exp 64.
Definition prefix_scan_body:=match function_body guestFn_common_prefix_length with DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ p) _))=>p|_=>panLang.Skip end.
Local Opaque evaluate guest_table.
Lemma prefix_row_return {F} (s t:state 64 F) i v:has_word s(strlit "i") i ->
evaluate(prefix_scan_body,s)=(Some(panSem.Return v),t) ->v=ValWord i.
Proof.
intros I0 E;
unfold prefix_scan_body in E;cbn [function_body guestFn_common_prefix_length body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| | ]|];try discriminate;destruct(negb _).
- rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;rewrite I0 in E;destruct(_<=?_) in E;[injection E as -> _;reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate.
Qed.
Lemma prefix_scan_return {F} (s t:state 64 F) n v:has_word s(strlit "n")n ->
evaluate(While prefix_scan_guard prefix_scan_body,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<w2n n.
Proof.
remember(clock s) as k eqn:K;revert s K;induction k as [k IH] using(well_founded_induction N.lt_wf_0);intros s -> N0 E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s _) as [[[w]| | ]|] eqn:G;try discriminate;destruct(bool_decide(w=n2w 0)) eqn:Z;[discriminate|].
destruct(clock s=?0) eqn:K;[discriminate|apply N.eqb_neq in K].
assert(Nz:w<>n2w 0) by(intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz) as (i & bound & I0 & Upper & Less).
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord bound)) in Upper;rewrite N0 in Upper;injection Upper as <-.
destruct(evaluate(prefix_scan_body,dec_clock s)) as [[exit|] u] eqn:R;[destruct exit|];try discriminate E.
all:try solve[injection E as <- _;exists i;split;[exact(prefix_row_return (dec_clock s) u i _ I0 R)|exact Less]].
all:pose proof(evaluate_clock _ _ _ _ R) as Clock;cbn [clock dec_clock set_clock] in Clock;
apply(IH (clock u) ltac:(lia) u eq_refl);[unfold has_word;rewrite(framed_sound (strlit "n") prefix_scan_body eq_refl (dec_clock s) u _ R I);exact N0|exact E].
Qed.

Lemma prefix_scan_result {F} (s t:state 64 F) n v:has_word s(strlit "n")n ->
evaluate(Seq (While prefix_scan_guard prefix_scan_body) (panLang.Return(Var Local(strlit "n"))),s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<=w2n n.
Proof.
intros N0 E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While prefix_scan_guard prefix_scan_body,s)) as [[r|] u] eqn:R.
- injection E as -> _;destruct(prefix_scan_return _ _ _ _ N0 R) as (w & V & B);exists w;split;[exact V|lia].
- apply returned_expression in E;cbn [eval] in E;rewrite(framed_sound (strlit "n") (While prefix_scan_guard prefix_scan_body) eq_refl s u None R I),N0 in E.
exists n;injection E as <-;split;reflexivity.
Qed.
Lemma prefix_min_decl:FLOOKUP guest_table(strlit "min")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_min,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem common_prefix_length_bound {F} (s t:state 64 F) al bl out:
code s=guest_table ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_common_prefix_length,s)=(Some(panSem.Return out),t) ->
exists w,out=ValWord w /\w2n w<=w2n al /\w2n w<=w2n bl.
Proof.
intros Code Al Bl E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & end_ & Args & Look & Call & Tail & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "al");Var Local(strlit "bl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Al,Bl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Code,prefix_min_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
assert(A:has_word en(strlit "a")al /\has_word en(strlit "b")bl) by(unfold en,has_word;split;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
change(evaluate(function_body guestFn_min,en)=(Some(panSem.Return val),z)) in Call.
rewrite(min_execution en al bl (proj1 A)(proj2 A)) in Call;injection Call as <- _.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & u & [= <-] & Scan & _).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st) in Scan end.
assert(N0:has_word entry(strlit "n")(select_word true al bl)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(prefix_scan_result entry u _ _ N0 Scan) as (w & Val & B);exists w;split;[exact Val|].
unfold select_word in B;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
Qed.
End Q5I.

Module Q3Q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Ast.
Import QT QaT Qau QaM Qcy QZP Qcp Qda Qat QsE.
Import list.
Import Q5I Qaj Qab2.
Definition insertion_prefix_args:list(exp 64):=[Var Local(strlit "seg");Var Local(strlit "sl");
Op Add[Var Local(strlit "key");Var Local(strlit "level")];Op Sub[Var Local(strlit "klen");Var Local(strlit "level")]].
Example prefix_decl:FLOOKUP guest_table(strlit "common_prefix_length")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma insertion_matched_prefix {F} (s u:state 64 F) pc ls rt val seg sl key level klen:
code s=guest_table ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")klen ->
QJ.entry_call s (strlit "common_prefix_length") insertion_prefix_args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
exists w,val=ValWord w /\w2n w<=w2n sl /\w2n w<=w2n(klen-level)%w.
Proof.
intros Code Seg Sl Key Level Len (vs & Args & L & Clock) Run.
unfold insertion_prefix_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some [ValWord seg;ValWord sl;ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,prefix_decl in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
apply(common_prefix_length_bound en u sl (klen-level)%w val Code);[| |exact Run].
all:unfold en,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Q3Q.
