From Candidate Require Import ProofBatch0000 ProofBatch0021 ProofBatch0018 ProofBatch0014 ProofBatch0013 ProofBatch0002 ProofBatch0006 ProofBatch0010 ProofBatch0003 ProofBatch0009 ProofBatch0004 ProofBatch0007 ProofBatch0017 ProofBatch0019 ProofBatch0020 ProofBatch0005 ProofBatch0001 ProofBatch0012 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.finite_maps Require finite_map.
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

Module Qz2c0.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2bf Qz2bb Qz2b5 Qz251 Qz1c5 Qz1c2 Qz1bf Qz50 Qz1 Qzdb Qz152 Qz64.
Open Scope N_scope.

Import extra.
Import panLang.
Import panProps.
Import Qz60 Qz11 Qz46 Qz4c Qz1c1 Qz250 Qzc Qz10 Qz125 Qz7f Qz90 Qz1c6 Qzf.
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
split;[exact Sel|split;[apply Qz159.bind_same|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h)) in K;lia.
Qed.
Definition needs_cleanup {F} (s:state 64 F):=halted_active s \/frame_stopped s.



Fixpoint stop_work es:=match es with
| []=>0 | e::tl=>(match e with opcode_returned b _=>if bool_decide(b=n2w 0) then event_work e else 0 | _=>0 end)+stop_work tl end.
End Qz2c0.

Module Qz2c1.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import words.
Import Qz1c6 Qz1c5 Qz2b5 Qz2bb Qzdb Qz7b Qzc Qz7d Qz7e Qzf Qz6f.
Import Qz2c0.
Definition executing {F} (s:state 64 F):=if classical_dec(needs_cleanup s) then false else true.
Definition frame_balance {F} (s:state 64 F) gas depth:=exists root rec stack live,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\pending_refunds s root rec stack /\
live_gas s live /\gas=live+refundable_total stack /\depth=N.of_nat(List.length stack).
Definition driver_active {F} (s:state 64 F):=exists w,eval s frame_guard=Some(ValWord w) /\ w<>n2w 0.
Definition row_rank g d (exec:bool):=1+4*g+2*d+(if exec then 1 else 0).








Definition row_inv {F} root (start s:state 64 F) j:=
reached root start frame_loop s /\ mapped s /\
((~driver_active s /\ j=0) \/ exists g d,frame_balance s g d /\ j=row_rank g d (executing s)).




Import Qzd2 Qzfe Qz14b Qzbc.
End Qz2c1.

Module Qz2c2.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2bf Qz2bb Qz2b5 Qz251 Qz1c5 Qz1c2 Qz1bf Qz50 Qz1 Qzdb Qz152 Qz64.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Definition outside_jump (ev addr:word 64):=forall i,List.In i jump_slots ->addr<>(ev+n2w i)%w.
End Qz2c2.

Module Qz2c3.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz6f Qzf.
Import Qz1c6 Qz1c1 Qz1c3.

Import Qz250 Qz7d Qz8f.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Import Qz25f Qz2bd Qz2b7 Qz2a5 Qz19d ProtectedGlobal Qz2b5 Qz7e.




Lemma root_restore_memory {F} (s t:state 64 F):evaluate(root_finish,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(seq_done _ _ _ _ E) as (x & A & More);destruct(seq_done _ _ _ _ More) as (y & B & D).
assert(Assign:forall k n e (st u:state 64 F),evaluate(Assign k n e,st)=(None,u) ->memory u=memory st).
{ intros k n e st u;rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try discriminate.
intros [= <-];destruct k;reflexivity. }
rewrite(Assign _ _ _ _ _ D),(Assign _ _ _ _ _ B);exact (Assign _ _ _ _ _ A).
Qed.
End Qz2c3.

Module Qz2c4.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz6f Qzf.
Import Qz1c6 Qz1c1 Qz1c3.

Import Qz250 Qz7d Qz8f.
Import ProtectedGlobal Qz1bc Qz158 Qzce Qz7b Qz17.
Import Qz25f Qz260 Qzcf Qz72.
Import Qz262 Qz7e Qzd6 Qz16b Qz251 Qzb.
Local Opaque cleanup_table normal_quote guest_table.
Import Qz263 Qz1c6 Qz1c5 Qz250 Qz251.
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
End Qz2c4.

Module Qz2c5.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz24e Qz247 Qz24a Qz24d Qz191 Qz248 Qz17.
Import Qz2bd Qz2b6 Qz24f Qz251 Qz1c5 Qz250 Qz1bf Qz1c2 Qz7f Qz1c6 Qz50 Qz2c4 Qz2a1 Qz2a2 Qz252 Qz25d.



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
End Qz2c5.

Module Qz2c6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import Qz2b5 Qz2c3 Qz2bd Qz2c5 Qz150 Qz250 Qz1c5 Qz251 Qz1c6 Qz252 Qz2c4 Qzf Qz7e Qz1a3 Qz19b Qzdb Qz1 Qz7f Qz3 Qz5 Qz17 Qzc Qz10 Qz2a2 Qz2a1.
Open Scope N_scope.

Definition root_credit {F} (s:state 64 F) root n:=exists r b,
gas_cell s root 64=panSem.Word r /\gas_cell s root 72=panSem.Word b /\n=w2n r+w2n b.
End Qz2c6.

Module Qz2c7.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz7f Qz49 Qz63 Qze5 Qz4b Qz5f Qz2b5 Qz2b4 Qzdb Qz2a5 Qz150 Qz2a6 Qz46 Qz17.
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
End Qz2c7.

Module Qz2c8.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz191 Qz248 Qz7e Qz51.
Open Scope N_scope.
Local Opaque evaluate.

(** Lexical scope can change the locals returned by the cut program. Its
    memory and globals are precisely those seen by the marked statement. *)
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
End Qz2c8.

Module Qz2c9.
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
Import Qz2c7 Qz191 Qz2c8 Qz1c8 Qz248 Qz51 Qz7e Qz1a3 Qz19b Qz195 Qz1a2 Qz2a3 Qz5 Qz3 Qz1 Qz7f Qzdb Qz2b5 Qz5f Qz17.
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
End Qz2c9.

Module Qz2ca.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import words.
Import Qz1c6 Qz1c5 Qz2b5 Qz2bb Qzdb Qz7b Qzc Qz7d Qz7e Qzf Qz6f.

Import Qz2c1 Qz2c2 Qz2bf Qz2c0 Qz125 Qz90 Qz2b8 Qz250 Qz1bf Qz1c2 Qz1 Qz64 Qz251 Qz50 Qz2c3 Qz2c6 Qz2c9.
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
assert(Glob:List.forallb (Qz2a5.preserves_key(strlit "ev") 2) stop_helpers=true) by(vm_compute;reflexivity).
pose proof(@slot_globals_checked F stop_helpers 2 Glob) as Env.
pose proof(frame_slots_separate (function_body guestFn_op_stop) entry ev _ _ addr C Ev Env (slot_calls_checked _ _ Calls) Check Sep) as Safe.
exact(run_memory_cell (function_body guestFn_op_stop) entry addr C Safe (_,_) (reached_root _ _) eq_refl _ _ Body).
Qed.
End Qz2ca.

Module Qz2cb.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Definition outside_live_frame (ev addr:word 64):=w2n addr<w2n ev \/ w2n ev+280<=w2n addr.
Lemma frame_address (p:word 64) i:w2n p+i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small i) by lia;apply N.mod_small;exact H. Qed.
Lemma separated_live_slot ev addr i:outside_live_frame ev addr ->w2n ev+280<=dimword 64 ->i<280 ->
addr<>(ev+n2w i)%w.
Proof. intros Sep End I ->;unfold outside_live_frame in Sep;rewrite frame_address in Sep by lia;lia. Qed.
End Qz2cb.

Module Qz2cc.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz1c5 Qz251 Qz50 Qz90 Qzc Qz3c.
Local Opaque guest_table evaluate.
Lemma charge_return_domain {F} (s t:state 64 F) ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Ev E;destruct(classical_dec(memaddrs s(ev+n2w 64)%w)) as [Dom|Bad];[exact Dom|].
assert(G:eval s(gas_load(strlit "ev")64)=None).
{ unfold gas_load;cbn [eval];rewrite(gas_address_eval s _ _ _ Ev);cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold function_body in E;cbn [guestFn_charge_gas body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;match type of E with context [eval s ?x]=>change x with (gas_load(strlit "ev")64) in E end;rewrite G in E;discriminate.
Qed.
Theorem returned_jump_domain {F} (s t:state 64 F) ev j:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
event_step(dec_clock s)t(opcode_returned(n2w 91)j) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Code Ev (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(dispatch_route_sound _ _ _ jumpdest_route en Op) as (_ & Route & _);rewrite Route in Run.
destruct(nullary_leaf_returns _ _ en z rv Code jumpdest_lookup Run) as (r & u & Body & _).
unfold function_body in Body;cbn [guestFn_op_jumpdest body] in Body.
destruct(literal_call_then_return _ _ _ _ _ _ (set_locals FEMPTY (dec_clock en)) _ _ Code (proj1 jumpdest_lookups) Body) as (v & mid & Debit & _).
exact(charge_return_domain _ mid ev v (Ev:FLOOKUP(globals(set_locals (one_arg "amount") (dec_clock(set_locals FEMPTY(dec_clock en)))))(strlit "ev")=Some(ValWord ev)) Debit).
Qed.
End Qz2cc.

Module Qz2cd.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2c1 Qzdb Qz150 Qz2c9.
Definition cell_nat {F} (s:state 64 F) (p:word 64) off:=
match gas_cell s p off with panSem.Word w=>w2n w end.
Definition runnable_bit {F} (s:state 64 F) ev rec:=
if ((cell_nat s rec 32 =? 0) && negb(cell_nat s ev 104 =? 0))%bool then 1 else 0.
Definition frame_weight {F} (s:state 64 F) (f:word 64*word 64):=
cell_nat s (fst f) 64+cell_nat s (fst f) 192+1+runnable_bit s (fst f) (snd f).
Definition chain_weight {F} (s:state 64 F) fs:=fold_right (fun f n=>frame_weight s f+n) 0 fs.
Inductive spill_chain {F} (s:state 64 F):word 64->word 64->list(word 64*word 64)->Prop:=
| spill_root ev rec:gas_cell s rec 16=panSem.Word(n2w 0) ->spill_chain s ev rec [(ev,rec)]
| spill_child ev rec parent prev kind msg tail: kind<>n2w 0 ->frame_link s rec parent prev kind msg ->
spill_chain s parent prev tail ->spill_chain s ev rec ((ev,rec)::tail).
Definition gas_potential {F} (s:state 64 F) n:=exists ev rec chain,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
spill_chain s ev rec chain /\ n=chain_weight s chain.
Lemma chain_determined {F} (s:state 64 F) ev rec xs:spill_chain s ev rec xs ->
forall ys,spill_chain s ev rec ys ->xs=ys.
Proof.
intro A;induction A;intros ys B;inversion B;subst;unfold frame_link in *;try congruence.
all: repeat match goal with H:_ /\ _ |- _=>destruct H end;try congruence.
f_equal;eapply IHA;repeat match goal with H:memory s _=_, K:memory s _=_ |- _=>rewrite H in K;injection K as <- end.
match goal with H:spill_chain s ?p ?v ?tail |- spill_chain s ?p2 ?v2 ?tail =>replace p2 with p by congruence;replace v2 with v by congruence;exact H end.
Qed.
Lemma potential_determined {F} (s:state 64 F) x y:gas_potential s x ->gas_potential s y ->x=y.
Proof.
intros (a & b & fs & A & B & C & ->) (p & q & gs & P & Q & D & ->).
rewrite A in P;injection P as <-;rewrite B in Q;injection Q as <-;rewrite(chain_determined s _ _ fs C gs D);reflexivity.
Qed.


Lemma potential_positive {F} (s:state 64 F) n:gas_potential s n ->0<n.
Proof.
intros (ev & rec & fs & _ & _ & H & ->);inversion H;subst;
cbn [chain_weight List.fold_right];unfold frame_weight;lia.
Qed.
End Qz2cd.

Module Qz2ce.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2c1 Qz2c9.
Import Qz2cd Qz2cb Qz150 Qzdb.
Definition record_offsets:list N:=[0;8;16;32;40].
Definition gas_offsets:list N:=[64;104;192].
Definition protected_offsets (p:word 64) (offsets:list N) (P:word 64->Prop):=
forall i,List.In i offsets ->P (p+n2w i)%w.
Definition frame_footprint (f:word 64*word 64) (P:word 64->Prop):=
protected_offsets(fst f) gas_offsets P /\ protected_offsets(snd f) record_offsets P.
Definition chain_footprint fs P:=forall f,List.In f fs ->frame_footprint f P.
Lemma weight_footprint {F} (s t:state 64 F) f P:frame_footprint f P ->
(forall a,P a ->memory t a=memory s a) ->frame_weight t f=frame_weight s f.
Proof.
intros [E C] Safe;unfold frame_weight,runnable_bit,cell_nat,gas_cell.
repeat rewrite Safe by(first [apply E|apply C];cbv [gas_offsets record_offsets List.In];tauto);reflexivity.
Qed.
Lemma total_footprint {F} (s t:state 64 F) fs P:chain_footprint fs P ->
(forall a,P a ->memory t a=memory s a) ->chain_weight t fs=chain_weight s fs.
Proof.
induction fs as [|f fs IH];intros Cells Safe;[reflexivity|].
change(frame_weight t f+chain_weight t fs=frame_weight s f+chain_weight s fs).
rewrite(weight_footprint s t f P (Cells f (or_introl eq_refl)) Safe);f_equal.
apply IH;[intros p I;exact(Cells p (or_intror I))|exact Safe].
Qed.
Lemma transport_spill_chain {F} (s t:state 64 F) ev rec fs P:
spill_chain s ev rec fs ->
(forall f,List.In f fs ->protected_offsets (snd f) record_offsets P) ->
(forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold gas_cell in *;rewrite Safe;[assumption|exact(Fields (ev,rec)(or_introl eq_refl) 16 ltac:(cbv [record_offsets List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f (or_intror I))|exact Safe]].
unfold frame_link,gas_cell in *;specialize(Fields (ev,rec) (or_introl eq_refl));cbn [snd] in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite (proj1 WORD_ADD_0) in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv [record_offsets List.In];tauto);assumption.
Qed.
End Qz2ce.

Module Qz2cf.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz2c1 Qz1c5 Qz251 Qz7e Qz17 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Definition inside_frame_effect {F} (s t:state 64 F) (ev:word 64):=
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\
(forall addr,outside_live_frame ev addr ->memory t addr=memory s addr).


Theorem stop_frame_effect {F} (s t:state 64 F) ev k:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->
event_step(dec_clock s)t(opcode_returned(n2w 0) k) ->inside_frame_effect s t ev.
Proof.
intros C Ev Room E;destruct(stop_event_cells s t k ev C Ev E) as (G & Safe).
split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|]].
intros addr Out;apply Safe;intros i [<-|[<-|[]]];apply separated_live_slot;try assumption;reflexivity.
Qed.
Theorem jump_frame_effect {F} (s t:state 64 F) ev k:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->
event_step(dec_clock s)t(opcode_returned(n2w 91) k) ->inside_frame_effect s t ev.
Proof.
intros C Ev Room E;pose proof(returned_jump_domain s t ev k C Ev E) as Dom.
destruct E as (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(gas_cell s ev 64) as [reg] eqn:R.
destruct(jump_dispatch_footprint en z ev reg rv k C Op Ev (frame_slot_read en ev 64 reg Ev Dom R) Run Work)
as (after & New & Debit & Cap & Active & Pointer & Writes).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
pose proof(f_equal (@globals 64 F) End) as G;change(globals t=globals z) in G.
split;[rewrite G,Active,Ev;reflexivity|split;[rewrite G;exact Pointer|]].
intros addr Out;rewrite M;apply Writes;intros i [<-|[<-|[<-|[]]]];apply separated_live_slot;try assumption;reflexivity.
Qed.
End Qz2cf.

Module Qz2d0.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz2c1 Qz1c5 Qz251 Qz7e Qz17 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Definition separated_chain (ev rec:word 64) tail:=protected_offsets rec record_offsets (outside_live_frame ev) /\
chain_footprint tail (outside_live_frame ev).
Lemma active_chain_effect {F} (s t:state 64 F) ev rec tail:
spill_chain s ev rec ((ev,rec)::tail) -> separated_chain ev rec tail ->
inside_frame_effect s t ev ->
spill_chain t ev rec ((ev,rec)::tail) /\chain_weight t tail=chain_weight s tail.
Proof.
intros Chain [Head Rest] (_ & _ & Safe);split.
- apply(transport_spill_chain s t ev rec _ (outside_live_frame ev) Chain);[|exact Safe].
intros f [<-|I];[exact Head|exact(proj2(Rest f I))].
- exact(total_footprint s t tail _ Rest Safe).
Qed.
Lemma jump_unchanged_slot ev i:(i=104 \/i=192) ->outside_jump ev (ev+n2w i)%w.
Proof.
intros D;destruct D as [->| ->];intros j [<-|[<-|[<-|[]]]] Eq;
lazymatch type of Eq with (ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(offset_equal ev a b ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) Eq);discriminate end.
Qed.
Theorem jump_spill_debit {F} (s t:state 64 F) ev rec tail k:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->
spill_chain s ev rec ((ev,rec)::tail) ->separated_chain ev rec tail ->
event_step(dec_clock s)t(opcode_returned(n2w 91) k) ->
exists n,gas_potential t n /\ n+1=chain_weight s ((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Step;pose proof(returned_jump_domain s t ev k C Ev Step) as Dom.
pose proof(jump_frame_effect s t ev k C Ev Room Step) as Eff.
destruct(active_chain_effect s t ev rec tail Chain Sep Eff) as (Next & Equal).
destruct Eff as (G & K & Safe).
destruct Step as (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(gas_cell s ev 64) as [reg] eqn:R.
destruct(jump_dispatch_footprint en z ev reg rv k C Op Ev (frame_slot_read en ev 64 reg Ev Dom R) Run Work)
as (after & New & Debit & Cap & Active & Pointer & Writes).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
exists(chain_weight t ((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite G,K;auto.
- change(frame_weight t (ev,rec)+chain_weight t tail+1=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Equal;unfold frame_weight,runnable_bit,cell_nat;cbn [fst snd];unfold gas_cell in *.
rewrite(Safe _ (proj1 Sep 32 ltac:(cbv [record_offsets List.In];tauto))).
rewrite M,New,R.
rewrite(Writes _ (jump_unchanged_slot ev 192 (or_intror eq_refl))),(Writes _ (jump_unchanged_slot ev 104 (or_introl eq_refl))).
change(memory en) with (memory s);lia.
Qed.
End Qz2d0.

Module Qz2d1.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz1c5 Qz251 Qz50 Qz90 Qzc Qz3c.
Import extra.
Import Qz251 Qz90 Qzc Qz10.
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
End Qz2d1.

Module Qz2d2.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz2c1 Qz1c5 Qz251 Qz7e Qz17 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Lemma stop_clears_running {F} (s t:state 64 F) ev j:
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
event_step(dec_clock s)t(opcode_returned(n2w 0)j) ->cell_nat t ev 104=0.
Proof.
intros C Ev (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state(before_selection(dec_clock s))pc)(w2w(n2w 0:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 0)) by reflexivity.
destruct(dispatched_stop_halts en z ev rv j C Op Ev Run Work) as (_ & Zero & _).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
unfold cell_nat,gas_cell;rewrite M,Zero;reflexivity.
Qed.
Lemma stop_unchanged_slot ev i:(i=64 \/i=192) ->outside_stop ev (ev+n2w i)%w.
Proof.
intros D;destruct D as [->| ->];intros j [<-|[<-|[]]] Eq;
lazymatch type of Eq with (ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(offset_equal ev a b ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) Eq);discriminate end.
Qed.
Theorem stop_spill_debit {F} (s t:state 64 F) ev rec tail k:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->
spill_chain s ev rec ((ev,rec)::tail) ->separated_chain ev rec tail ->runnable_bit s ev rec=1 ->
event_step(dec_clock s)t(opcode_returned(n2w 0) k) ->
exists n,gas_potential t n /\ n+1=chain_weight s ((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Ready Step;pose proof(stop_frame_effect s t ev k C Ev Room Step) as Eff.
destruct(active_chain_effect s t ev rec tail Chain Sep Eff) as (Next & Equal).
destruct(stop_event_cells s t k ev C Ev Step) as (Glob & Keep).
pose proof(stop_clears_running s t ev k C Ev Step) as Halt.
assert(Off:runnable_bit t ev rec=0) by(unfold runnable_bit;rewrite Halt;destruct(_=?_);reflexivity).
exists(chain_weight t ((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite Glob;auto.
- change(frame_weight t (ev,rec)+chain_weight t tail+1=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Equal;unfold frame_weight;cbn [fst snd];rewrite Ready,Off;unfold cell_nat,gas_cell.
rewrite(Keep _ (stop_unchanged_slot ev 64 (or_introl eq_refl))),(Keep _ (stop_unchanged_slot ev 192 (or_intror eq_refl)));lia.
Qed.
End Qz2d2.

Module Qz2d3.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import words.
Import Qz1c6 Qz1c5 Qz2b5 Qz2bb Qzdb Qz7b Qzc Qz7d Qz7e Qzf Qz6f.
Import Qz2c0.
Import Qz2c1 Qz2cd.
Definition spill_transitions {F} root (start:state 64 F):=
forall s t n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
gas_potential s n ->evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
exists m,gas_potential t m /\ m<n.
Definition spill_invariant {F} root (start s:state 64 F) j:=
reached root start frame_loop s /\ mapped s /\ ((~driver_active s /\ j=0) \/ gas_potential s j).


Import Qzd2 Qzfe Qz14b Qzbc.
End Qz2d3.

Module Qz2d4.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2c1 Qzdb Qz150 Qz2c9.
Import Qz2cd Qz1c0 Qz7f Qz3.
Definition spendable {F} (s:state 64 F) ev:=cell_nat s ev 64+cell_nat s ev 192.
Lemma word_add_no_gain (a b:word 64):w2n(a+b)%w<=w2n a+w2n b.
Proof. unfold word_add;rewrite w2n_n2w;apply N.mod_le;discriminate. Qed.
Lemma refill_no_gain {F} (s t:state 64 F) ev reg spill ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(gas_load(strlit "ev")64)=Some(ValWord reg) ->
eval s(gas_load(strlit "ev")192)=Some(ValWord spill) ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=w2n reg+w2n spill.
Proof.
intros Ev G S E;destruct(refill_exception_slots s t ev reg spill ret Ev G S E) as (Sum & Zero & _).
unfold spendable,cell_nat,gas_cell;rewrite Sum,Zero;change(w2n(reg+spill)%w+0<=w2n reg+w2n spill).
rewrite N.add_0_r;apply word_add_no_gain.
Qed.
End Qz2d4.

Module Qz2d5.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.

Import Qze5 Qz14e Qz152 Qzdb Qzda Qz46 Qza8.
Import Qz1c0 Qz2d4.
Lemma halt_keeps_spill {F} (s t:state 64 F) ev spent left err ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "err") err ->
eval s (gas_load (strlit "ev") 184)=Some(ValWord spent) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
gas_cell t ev 192=gas_cell s ev 192.
Proof.
intros Ev Err Spent Left Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Burn & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Clear & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Flag & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
pose proof (gas_address_eval s _ ev 184 Ev) as A.
destruct (stored_word _ _ _ _ _ _ A (sum_of_loads s _ _ _ _ Spent Left) Burn) as (_ & Charged & OtherBurn).
destruct (store_keeps_bindings _ _ _ _ Burn) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 64 Eu) (eq_refl:eval u (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (Lv & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Er:eval v (Var Local (strlit "err"))=Some(ValWord err)) by (cbn [eval];rewrite Lv,Lu;exact Err).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 160 Evv) Er Flag) as (_ & Error & Rest).
destruct (store_keeps_bindings _ _ _ _ Flag) as (_ & Gz).
change(memory z (ev+n2w 192)%w=memory s (ev+n2w 192)%w);rewrite Rest,Other,OtherBurn by frame_offsets;reflexivity.
Qed.
Lemma scalar_keeps_spill {F} (s t:state 64 F) ev addr value ptr w:
eval s addr=Some(ValWord ptr) ->eval s value=Some(ValWord w) ->(ev+n2w 192)%w<>ptr ->
evaluate(Store addr value,s)=(None,t) ->gas_cell t ev 192=gas_cell s ev 192.
Proof. intros A V D E;exact(proj2(proj2(stored_word _ _ _ _ _ _ A V E)) _ D). Qed.
Lemma done_keeps_spill {F} (s t:state 64 F) ev rec ret:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->(ev+n2w 192)%w<>(rec+n2w 32)%w ->
evaluate(exception_done,s)=(Some(panSem.Return ret),t) ->gas_cell t ev 192=gas_cell s ev 192.
Proof.
intros C D E;destruct(return_after_store _ _ _ _ _ _ E) as (u & W & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_);[injection End as _ <-|discriminate].
exact(scalar_keeps_spill s u ev _ (panLang.Const(n2w 1)) _ (n2w 1) (gas_address_eval s _ rec 32 C) eq_refl D W).
Qed.
Theorem handler_clears_spill {F} (s t:state 64 F) ev rec empty err left spill spent ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
has_word s (strlit "err") err -> eval s (frame_slot 64)=Some(ValWord left) ->
eval s (frame_slot 192)=Some(ValWord spill) -> gas_cell s ev 184=panSem.Word spent ->
memaddrs s (ev+n2w 64)%w -> memaddrs s (ev+n2w 184)%w ->
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
gas_cell t ev 192=panSem.Word(n2w 0).
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert (Fn:FLOOKUP guest_table (strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct (refill_exception_slots (set_locals (FEMPTY |++ []) (dec_clock s)) u ev left spill rv Ev Left Spill Refill) as (Credit & Clear & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set (v:=st) in Body end.
assert (D:memaddrs v=memaddrs s) by exact (proj1 (evaluate_invariants _ _ _ _ Refill)).
assert (Cu:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Refill) C).
change (globals v=globals s) in G;change (gas_cell v ev 184=gas_cell s ev 184) in Same.
assert (Reg:exception_slots v ev (left+spill)%w spent) by (split;[exact Credit|rewrite Same;exact Spent]).
assert (Eu:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
assert (Uerr:has_word v (strlit "err") err) by exact Err.
assert (Apart:forall i,i=64 \/ i=184 \/ i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite (evaluate_eqn (Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body.
cbn [evaluate_body eval] in Body;rewrite Uerr in Body;cbn [ValWord word_cmp] in Body.
destruct (bool_decide (err=n2w 1)) eqn:Eq.
- cbn [negb] in Body;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (write:=p) in Body end.
destruct (evaluate(write,v)) as [[r|] z] eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact (Qze5.frame_statement_exit write eq_refl _ _ _ Store). }
destruct (scalar_write_slots v z ev (left+spill)%w spent _ (Var Local (strlit "err")) _ err (gas_address_eval _ _ _ 160 Eu) Uerr ltac:(frame_offsets) ltac:(frame_offsets) Reg Store) as (Slots & Gz).
rewrite(done_keeps_spill z t ev rec ret ltac:(rewrite Gz,G;exact Rec) (Apart 192 ltac:(auto)) Body).
rewrite(scalar_keeps_spill v z ev _ (Var Local(strlit "err")) _ err (gas_address_eval _ _ _ 160 Eu) Uerr ltac:(frame_offsets) Store);exact Clear.
- cbn [negb] in Body;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (branch:=p) in Body end.
assert (Run:evaluate(Seq branch exception_done,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite reassociate_seq in Run.
destruct (call_then_return _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv' & z & A & L & Halt & Clean).
cbn [extra.OPT_MMAP eval] in A;rewrite Uerr in A;injection A as <-.
assert (H:FLOOKUP guest_table (strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set (entry:=st) in Halt end.
destruct (halt_exception_slots entry z ev spent (left+spill)%w err rv' Eu eq_refl) as (Zero & Charged & _ & Gz).
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact (proj2 Reg)].
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact (proj1 Reg)].
+ exact Halt.
+ lazymatch type of Clean with evaluate(_,?st)=_=>set (w:=st) in Clean end.
change (globals w=globals v) in Gz.
rewrite reassociate_seq in Clean.
destruct (return_after_store _ _ _ _ _ _ Clean) as (x & Put & Tail).
assert (Ew:FLOOKUP (globals w) (strlit "ev")=Some(ValWord ev)) by (rewrite Gz;exact Eu).
assert (Em:eval w (Var Global (strlit "evm_empty"))=Some(ValWord empty)) by (cbn [eval];rewrite Gz,G;exact Empty).
destruct (scalar_write_slots w x ev (n2w 0) _ _ (Var Global (strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 120 Ew) Em ltac:(frame_offsets) ltac:(frame_offsets) (conj Zero Charged) Put) as (Sx & Gx).
destruct (return_after_store _ _ _ _ _ _ Tail) as (y & Put2 & End).
assert (Ex:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Gx;exact Ew).
destruct (scalar_write_slots x y ev _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 128 Ex) eq_refl ltac:(frame_offsets) ltac:(frame_offsets) Sx Put2) as (Sy & Gy).
rewrite(done_keeps_spill y t ev rec ret ltac:(rewrite Gy,Gx,Gz,G;exact Rec) (Apart 192 ltac:(auto)) End).
rewrite(scalar_keeps_spill x y ev _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 128 Ex) eq_refl ltac:(frame_offsets) Put2).
rewrite(scalar_keeps_spill w x ev _ (Var Global(strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 120 Ew) Em ltac:(frame_offsets) Put).
change(gas_cell z ev 192=panSem.Word(n2w 0)).
rewrite(halt_keeps_spill entry z ev spent (left+spill)%w err rv' Eu eq_refl).
* exact Clear.
* apply(frame_slot_read _ ev);[exact Eu|change(memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
* apply(frame_slot_read _ ev);[exact Eu|change(memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
* exact Halt.
Qed.

Theorem handler_spendable_bound {F} (s t:state 64 F) ev rec empty err left spill spent ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
has_word s (strlit "err") err -> eval s (frame_slot 64)=Some(ValWord left) ->
eval s (frame_slot 192)=Some(ValWord spill) -> gas_cell s ev 184=panSem.Word spent ->
memaddrs s (ev+n2w 64)%w -> memaddrs s (ev+n2w 184)%w ->
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=w2n left+w2n spill.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run.
pose proof(frame_exception_result s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run) as Result.
pose proof(handler_clears_spill s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run) as Clear.
unfold exception_result in Result;destruct(bool_decide _) in Result;destruct Result as [Reg _];
unfold spendable,Qz2cd.cell_nat;rewrite Reg,Clear.
- change(w2n(left+spill)%w+0<=w2n left+w2n spill);rewrite N.add_0_r;apply word_add_no_gain.
- change(0<=w2n left+w2n spill);lia.
Qed.
End Qz2d5.

Module Qz2d6.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.


Import Qzdb Qz152 Qz192 Qz50 Qz3c Qzd7.
Local Opaque guest_table.


Definition state_charge_tail := match function_body guestFn_charge_state_gas with
| Dec _ _ _ (Dec _ _ _ q)=>q | _=>panLang.Skip end.
Definition spill_stores := match state_charge_tail with
| Seq _ (DecCall _ _ _ _ (Seq (If _ (Dec _ _ _ q) _) _))=>q | _=>panLang.Skip end.
Definition state_gas_fields {F} (s:state 64 F) ev reg bank debt :=
gas_cell s ev 64=panSem.Word reg /\ gas_cell s ev 72=panSem.Word bank /\ gas_cell s ev 192=panSem.Word debt.

Lemma state_spill_stores {F} (s t:state 64 F) ev gl rem debt ret :
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
has_word s (strlit "gl") gl -> has_word s (strlit "rem") rem ->
eval s (frame_slot 192)=Some(ValWord debt) ->
evaluate(spill_stores,s)=(Some(panSem.Return ret),t) ->
state_gas_fields t ev (gl-rem)%w (n2w 0) (debt+rem)%w.
Proof.
intros G Gas Rem D Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Reset & More).
destruct (return_after_store _ _ _ _ _ _ More) as (v & Pay & Rest).
destruct (return_after_store _ _ _ _ _ _ Rest) as (z & Owe & End).
pose proof(gas_address_eval s _ ev 72 G) as P.
assert(Z:eval s (Const(n2w 0))=Some(ValWord(n2w 0))) by reflexivity.
destruct(stored_word _ _ _ _ _ _ P Z Reset) as (_ & Zero & _).
destruct(store_keeps_bindings _ _ _ _ Reset) as (Lu & Gu).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact G).
assert(Du:eval u (frame_slot 192)=Some(ValWord debt)) by
(eapply other_slot_load;[exact G|exact P|exact D|exact Reset|frame_offsets|eauto]).
assert(X:eval u (Op Sub [Var Local(strlit "gl");Var Local(strlit "rem")])=Some(ValWord(gl-rem)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Lu,Gas,Rem;reflexivity).
pose proof(gas_address_eval u _ ev 64 Eu) as Q.
destruct(stored_word _ _ _ _ _ _ Q X Pay) as (_ & Paid & Keep).
destruct(store_keeps_bindings _ _ _ _ Pay) as (Lv & Gv).
assert(Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert(Dv:eval v (frame_slot 192)=Some(ValWord debt)) by
(eapply other_slot_load;[exact Eu|exact Q|exact Du|exact Pay|frame_offsets|eauto]).
assert(V:eval v (Var Local(strlit "rem"))=Some(ValWord rem)) by (cbn [eval];rewrite Lv,Lu;exact Rem).
pose proof(sum_of_loads v _ _ _ _ Dv V) as Sum.
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 192 Ev) Sum Owe) as (_ & Added & Keep').
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
unfold state_gas_fields,gas_cell;change(memory(empty_locals z)) with (memory z).
split;[rewrite Keep' by frame_offsets;exact Paid|split;[rewrite Keep',Keep by frame_offsets;exact Zero|exact Added]].
Qed.

Lemma add_sat_no_overflow {F} (s t:state 64 F) x y out :
has_word s (strlit "a") x -> has_word s (strlit "b") y -> w2n x+w2n y<dimword 64 ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) -> out=ValWord(x+y)%w.
Proof.
intros X Y Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & V & B & _).
cbn [eval extra.OPT_MMAP] in V;rewrite X,Y in V;injection V as <-;rewrite (proj1 WORD_ADD_0) in B.
set(st:=set_var (strlit "s") (ValWord(x+y)%w) s) in *.
assert(A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:has_word st (strlit "s") (x+y)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sum:w2n(x+y)%w=w2n x+w2n y) by (unfold word_add;rewrite w2n_n2w,N.mod_small by assumption;reflexivity).
assert(G:eval st (Cmp Lower (Var Local(strlit "s")) (Var Local(strlit "a")))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite S,A;cbn [ValWord word_cmp];rewrite word_lo_w2n,Sum;destruct (N.ltb_spec (w2n x+w2n y) (w2n x));[lia|reflexivity]. }
pose proof (guard_return _ _ _ _ _ _ _ G B) as R.
change(evaluate(panLang.Return (Var Local(strlit "s")),st)=(Some(panSem.Return out),u)) in R.
apply returned_expression in R;change(FLOOKUP(locals st)(strlit "s")=Some out) in R;rewrite S in R;congruence.
Qed.

Fixpoint always_leaves (p:prog 64):bool:=match p with
| panLang.Return _|Raise _ _=>true|Seq _ b|Dec _ _ _ b=>always_leaves b|_=>false end.
Lemma always_leaves_sound {F} p:always_leaves p=true -> forall (s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Q st t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- destruct(eval st e) as [v|];[|discriminate];destruct(bool_decide _);[|discriminate].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as -> _;eapply IHp;eauto.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st)) as [[r|] u];[discriminate|eapply IHp2;eauto].
- repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
- repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
Qed.

Lemma charge_guard {F} yes tail k a (s t:state 64 F) x y ret :
has_word s k x ->has_word s a y ->always_leaves yes=true ->
evaluate(Seq (If (Cmp NotLower (Var Local k) (Var Local a)) yes panLang.Skip) tail,s)=(Some(panSem.Return ret),t) ->
if w2n x <? w2n y then evaluate(tail,s)=(Some(panSem.Return ret),t)
else evaluate(yes,s)=(Some(panSem.Return ret),t).
Proof.
intros X Y Q E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E.
cbn [evaluate_body eval] in E;rewrite X,Y in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
destruct(w2n x <? w2n y);cbn iota in E.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;rewrite (evaluate_eqn panLang.Skip) in E;exact E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(evaluate(yes,s)) as [[r|] u] eqn:B;[exact E|exfalso;exact(always_leaves_sound _ Q _ _ B)].
Qed.
End Qz2d6.

Module Qz2d7.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.


Import Qzdb Qz152 Qz192 Qz50 Qz3c.
Local Opaque guest_table.

Definition refund_stores := match function_body guestFn_credit_state_gas_refund with
| Dec _ _ _ (DecCall _ _ _ _ q)=>q | _=>panLang.Skip end.
Definition local_word k : exp 64:=Var Local (strlit k).

Lemma refund_store_cells {F} (s t:state 64 F) ev reg bank spill amount part ret :
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
has_word s (strlit "amount") amount -> has_word s (strlit "spilled") spill ->
has_word s (strlit "from_gl") part -> eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord bank) ->
evaluate(refund_stores,s)=(Some(panSem.Return ret),t) ->
gas_cell t ev 64=panSem.Word(reg+part)%w /\
gas_cell t ev 192=panSem.Word(spill-part)%w /\
gas_cell t ev 72=panSem.Word(bank+(amount-part))%w /\
(forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 192)%w -> a<>(ev+n2w 72)%w -> memory t a=memory s a).
Proof.
intros G A S P R B Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Pay & Rest).
destruct (return_after_store _ _ _ _ _ _ Rest) as (v & Clear & Later).
destruct (return_after_store _ _ _ _ _ _ Later) as (z & Save & End).
assert (X:eval s (Op Add [frame_slot 64;local_word "from_gl"])=Some(ValWord(reg+part)%w))
by (apply sum_of_loads;[exact R|exact P]).
pose proof(gas_address_eval s _ ev 64 G) as Ptr.
destruct (stored_word _ _ _ _ _ _ Ptr X Pay) as (_ & Up & Keep).
destruct (store_keeps_bindings _ _ _ _ Pay) as (Lu & Gu).
assert (Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact G).
assert (Bu:eval u (frame_slot 72)=Some(ValWord bank)) by
(eapply other_slot_load;[exact G|exact Ptr|exact B|exact Pay|frame_offsets|eauto]).
assert (Y:eval u (Op Sub [local_word "spilled";local_word "from_gl"])=Some(ValWord(spill-part)%w))
by (cbn [local_word eval extra.OPT_MMAP];rewrite Lu,S,P;reflexivity).
pose proof(gas_address_eval u _ ev 192 Eu) as Pu.
destruct (stored_word _ _ _ _ _ _ Pu Y Clear) as (_ & Down & Keep').
destruct (store_keeps_bindings _ _ _ _ Clear) as (Lv & Gv).
assert (Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Bv:eval v (frame_slot 72)=Some(ValWord bank)) by
(eapply other_slot_load;[exact Eu|exact Pu|exact Bu|exact Clear|frame_offsets|eauto]).
assert (Diff:eval v (Op Sub [local_word "amount";local_word "from_gl"])=Some(ValWord(amount-part)%w))
by (cbn [local_word eval extra.OPT_MMAP];rewrite Lv,Lu,A,P;reflexivity).
pose proof(sum_of_loads v _ _ _ _ Bv Diff) as Z.
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 72 Ev) Z Save) as (_ & Added & Keep'').
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
unfold gas_cell;change (memory (empty_locals z)) with (memory z);split;[rewrite Keep'',Keep' by frame_offsets;exact Up|].
split;[rewrite Keep'' by frame_offsets;exact Down|split;[exact Added|]].
intros a D1 D2 D3;rewrite Keep'',Keep',Keep by assumption;reflexivity.
Qed.

Theorem refund_frame_credit {F} (s t:state 64 F) ev reg bank spill amount ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
has_word s (strlit "amount") amount -> (forall i,List.In i [64;72;192] -> memaddrs s (ev+n2w i)%w) ->
gas_cell s ev 64=panSem.Word reg -> gas_cell s ev 72=panSem.Word bank -> gas_cell s ev 192=panSem.Word spill ->
evaluate(function_body guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->
let part:=select_word true amount spill in
gas_cell t ev 64=panSem.Word(reg+part)%w /\ gas_cell t ev 192=panSem.Word(spill-part)%w /\
gas_cell t ev 72=panSem.Word(bank+(amount-part))%w /\
(forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 192)%w -> a<>(ev+n2w 72)%w -> memory t a=memory s a).
Proof.
intros C Ev Amount Dom Reg Bank Spill Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Bind & ->).
pose proof (frame_slot_read s ev 192 spill Ev (Dom _ ltac:(cbn;auto)) Spill) as S.
change (eval s (frame_slot 192)=Some v) in Read;rewrite S in Read;injection Read as <-.
set (entry:=set_var (strlit "spilled") (ValWord spill) s) in *.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & b & ls & sh & val & z & u & Args & Look & Call & Body & ->).
assert (A:has_word entry (strlit "amount") amount) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amount).
assert (Sp:has_word entry (strlit "spilled") spill) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,Sp in Args;injection Args as <-.
change (code entry) with (code s) in Look;rewrite C in Look.
pose proof(guest_select true _ _ _ _ _ (dec_clock entry) z _ Look Call) as ->.
change (strlit "min") with (select_name true) in Look;unfold lookup_code in Look;rewrite select_lookup in Look;
destruct (_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls (dec_clock entry)) z _ C Call) as Fr.
lazymatch type of Body with evaluate(_,?st)=_=>set (st0:=st) in Body end.
assert (Mem:memory st0=memory s) by exact(f_equal (@memory 64 F) Fr).
assert (Gl:globals st0=globals s) by exact(f_equal (@globals 64 F) Fr).
assert (D:memaddrs st0=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert (G:FLOOKUP(globals st0)(strlit "ev")=Some(ValWord ev)) by (rewrite Gl;exact Ev).
destruct (refund_store_cells st0 u ev reg bank spill amount (select_word true amount spill) ret G)
as (R & Down & B & Other).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sp.
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- apply(frame_slot_read _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold gas_cell;rewrite Mem;exact Reg].
- apply(frame_slot_read _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold gas_cell;rewrite Mem;exact Bank].
- exact Body.
- split;[exact R|split;[exact Down|split;[exact B|]]].
intros addr X Y Z;change (memory u addr=memory s addr);rewrite (Other _ X Y Z),Mem;reflexivity.
Qed.
End Qz2d7.

Module Qz2d8.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2c1 Qzdb Qz150 Qz2c9.
Import Qz2cd Qz1c0 Qz7f Qz3.
Import Qz2d4 Qz2d6 Qz2d7 Qz192 Qz5 Qz1.
Lemma measured_fields {F} (s:state 64 F) ev reg spill:gas_cell s ev 64=panSem.Word reg ->gas_cell s ev 192=panSem.Word spill ->
spendable s ev=w2n reg+w2n spill.
Proof. intros A B;unfold spendable,cell_nat;rewrite A,B;reflexivity. Qed.
Theorem refund_cannot_mint_credit {F} (s t:state 64 F) ev reg bank spill amount ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "amount")amount ->
(forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w) ->
state_gas_fields s ev reg bank spill ->
evaluate(function_body guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom (Reg & Bank & Spill) Run.
destruct(refund_frame_credit s t ev reg bank spill amount ret C Ev A Dom Reg Bank Spill Run) as (Up & Down & _).
rewrite(measured_fields s ev _ _ Reg Spill),(measured_fields t ev _ _ Up Down).
set(part:=select_word true amount spill) in *.
assert(L:w2n part<=w2n spill) by(unfold part;rewrite selected_nat;apply N.le_min_r).
pose proof(word_add_no_gain reg part);rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qz2d8.

Module Qz2d9.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz17 Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Definition exception_fn:=function_body guestFn_frame_exception.
Lemma exception_pointer_checks:
(call_global_check(strlit "ev")(preserves_key(strlit "ev") 2)exception_fn,
call_global_check(strlit "cur_cont")(preserves_key(strlit "cur_cont") 2)exception_fn)=(true,true).
Proof. vm_compute;reflexivity. Qed.
Lemma handler_stops_pc {F} (s t:state 64 F) ev rec rv:
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ runnable_bit t ev rec=0.
Proof.
intros C E R Run.
pose proof(full_globals_sound _ _ (preserves_key_sound (strlit "ev") 2) _ (f_equal fst exception_pointer_checks) s t _ C Run) as Et.
pose proof(full_globals_sound _ _ (preserves_key_sound (strlit "cur_cont") 2) _ (f_equal snd exception_pointer_checks) s t _ C Run) as Rt.
rewrite E in Et;rewrite R in Rt;split;[exact Et|split;[exact Rt|]].
pose proof(exception_marks_done s t rv Run) as D;unfold frame_stopped,gas_load in D;cbn [eval] in D.
rewrite(gas_address_eval t _ _ 32 Rt) in D;cbn [ValWord mem_load mem_load_f is_wf_shape] in D.
destruct(classical_dec _) in D;[|discriminate D];destruct(memory t(rec+n2w 32)%w) as [w] eqn:W;injection D as ->.
unfold runnable_bit,cell_nat,gas_cell;rewrite W;reflexivity.
Qed.
End Qz2d9.

Module Qz2da.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.

Import Qze5 Qz14e Qz152 Qzdb Qzda Qz46 Qza8.
Import Qz1c0.
Lemma refill_frame_writes {F} (s t:state 64 F) ev left spill ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
eval s (gas_load (strlit "ev") 192)=Some(ValWord spill) ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Left Spill Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (msg & last & _ & Body & ->).
set (entry:=set_var (strlit "msg") msg s) in *.
destruct (return_after_store _ _ _ _ _ _ Body) as (u & Add & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Copy & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Clear & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
assert (L:eval entry (gas_load (strlit "ev") 64)=Some(ValWord left)) by exact Left.
assert (S:eval entry (gas_load (strlit "ev") 192)=Some(ValWord spill)) by exact Spill.
destruct (stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 64 Ev) (sum_of_loads entry _ _ _ _ L S) Add) as (_ & Credit & OtherAdd).
destruct (store_keeps_bindings _ _ _ _ Add) as (_ & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (store_keeps_bindings _ _ _ _ Copy) as (_ & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 192 Evv) (eq_refl:eval v (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (_ & Gz).
assert (G:globals z=globals s) by (rewrite Gz,Gv,Gu;reflexivity).
pose proof (copy_slot_other _ _ _ _ _ (gas_address_eval u _ ev 72 Eu) Copy) as OtherCopy.
intros addr Sep;change(memory z addr=memory s addr).
rewrite Other by(apply Sep;cbn;auto).
rewrite(copy_slot_other _ _ _ _ _ (gas_address_eval u _ ev 72 Eu) Copy) by(apply Sep;cbn;auto).
rewrite OtherAdd by(apply Sep;cbn;auto);reflexivity.
Qed.
Lemma halt_frame_writes {F} (s t:state 64 F) ev spent left err ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "err") err ->
eval s (gas_load (strlit "ev") 184)=Some(ValWord spent) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall i,List.In i [64;160;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Err Spent Left Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Burn & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Clear & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Flag & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
pose proof (gas_address_eval s _ ev 184 Ev) as A.
destruct (stored_word _ _ _ _ _ _ A (sum_of_loads s _ _ _ _ Spent Left) Burn) as (_ & Charged & OtherBurn).
destruct (store_keeps_bindings _ _ _ _ Burn) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 64 Eu) (eq_refl:eval u (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (Lv & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Er:eval v (Var Local (strlit "err"))=Some(ValWord err)) by (cbn [eval];rewrite Lv,Lu;exact Err).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 160 Evv) Er Flag) as (_ & Error & Rest).
destruct (store_keeps_bindings _ _ _ _ Flag) as (_ & Gz).
intros addr Sep;change(memory z addr=memory s addr);rewrite Rest,Other,OtherBurn by(apply Sep;cbn;auto);reflexivity.
Qed.
Definition handler_outside (ev rec addr:word 64):=
(forall i,List.In i [64;72;120;128;160;184;192] ->addr<>(ev+n2w i)%w) /\ addr<>(rec+n2w 32)%w.
Lemma done_keeps_address {F} (s t:state 64 F) rec ret addr:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
addr<>(rec+n2w 32)%w ->evaluate(exception_done,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Cur D E;destruct(return_after_store _ _ _ _ _ _ E) as (u & W & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_);[injection End as _ <-|discriminate].
exact(proj2(proj2(stored_word _ _ _ _ _ _ (gas_address_eval s _ rec 32 Cur) (eq_refl:eval s (panLang.Const(n2w 1))=_) W)) addr D).
Qed.
Theorem handler_writes_only {F} (s t:state 64 F) ev rec empty err left spill spent ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
has_word s (strlit "err") err -> eval s (frame_slot 64)=Some(ValWord left) ->
eval s (frame_slot 192)=Some(ValWord spill) -> gas_cell s ev 184=panSem.Word spent ->
memaddrs s (ev+n2w 64)%w -> memaddrs s (ev+n2w 184)%w ->
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
forall addr,handler_outside ev rec addr ->memory t addr=memory s addr.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E addr (Outside & DoneAway).
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert (Fn:FLOOKUP guest_table (strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct (refill_exception_slots (set_locals (FEMPTY |++ []) (dec_clock s)) u ev left spill rv Ev Left Spill Refill) as (Credit & Clear & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set (v:=st) in Body end.
assert (D:memaddrs v=memaddrs s) by exact (proj1 (evaluate_invariants _ _ _ _ Refill)).
assert (Cu:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Refill) C).
change (globals v=globals s) in G;change (gas_cell v ev 184=gas_cell s ev 184) in Same.
assert(Initial:memory v addr=memory s addr).
{ exact(refill_frame_writes (set_locals (FEMPTY |++ []) (dec_clock s)) u ev left spill rv Ev Left Spill Refill addr ltac:(intros i H;apply Outside;cbn [List.In] in H |- *;tauto)). }
assert (Reg:exception_slots v ev (left+spill)%w spent) by (split;[exact Credit|rewrite Same;exact Spent]).
assert (Eu:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
assert (Uerr:has_word v (strlit "err") err) by exact Err.
assert (Apart:forall i,i=64 \/ i=184 \/ i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite (evaluate_eqn (Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body.
cbn [evaluate_body eval] in Body;rewrite Uerr in Body;cbn [ValWord word_cmp] in Body.
destruct (bool_decide (err=n2w 1)) eqn:Eq.
- cbn [negb] in Body;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (write:=p) in Body end.
destruct (evaluate(write,v)) as [[r|] z] eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact (Qze5.frame_statement_exit write eq_refl _ _ _ Store). }
destruct (scalar_write_slots v z ev (left+spill)%w spent _ (Var Local (strlit "err")) _ err (gas_address_eval _ _ _ 160 Eu) Uerr ltac:(frame_offsets) ltac:(frame_offsets) Reg Store) as (Slots & Gz).
rewrite(done_keeps_address z t rec ret addr ltac:(rewrite Gz,G;exact Rec) DoneAway Body).
rewrite(proj2(proj2(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 160 Eu) (Uerr:eval v (Var Local(strlit "err"))=Some(ValWord err)) Store)) addr ltac:(apply Outside;cbn;auto 10));exact Initial.
- cbn [negb] in Body;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (branch:=p) in Body end.
assert (Run:evaluate(Seq branch exception_done,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite reassociate_seq in Run.
destruct (call_then_return _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv' & z & A & L & Halt & Clean).
cbn [extra.OPT_MMAP eval] in A;rewrite Uerr in A;injection A as <-.
assert (H:FLOOKUP guest_table (strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set (entry:=st) in Halt end.
destruct (halt_exception_slots entry z ev spent (left+spill)%w err rv' Eu eq_refl) as (Zero & Charged & _ & Gz).
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact (proj2 Reg)].
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact (proj1 Reg)].
+ exact Halt.
+ lazymatch type of Clean with evaluate(_,?st)=_=>set (w:=st) in Clean end.
change (globals w=globals v) in Gz.
rewrite reassociate_seq in Clean.
destruct (return_after_store _ _ _ _ _ _ Clean) as (x & Put & Tail).
assert (Ew:FLOOKUP (globals w) (strlit "ev")=Some(ValWord ev)) by (rewrite Gz;exact Eu).
assert (Em:eval w (Var Global (strlit "evm_empty"))=Some(ValWord empty)) by (cbn [eval];rewrite Gz,G;exact Empty).
destruct (scalar_write_slots w x ev (n2w 0) _ _ (Var Global (strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 120 Ew) Em ltac:(frame_offsets) ltac:(frame_offsets) (conj Zero Charged) Put) as (Sx & Gx).
destruct (return_after_store _ _ _ _ _ _ Tail) as (y & Put2 & End).
assert (Ex:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Gx;exact Ew).
destruct (scalar_write_slots x y ev _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 128 Ex) eq_refl ltac:(frame_offsets) ltac:(frame_offsets) Sx Put2) as (Sy & Gy).
rewrite(done_keeps_address y t rec ret addr ltac:(rewrite Gy,Gx,Gz,G;exact Rec) DoneAway End).
rewrite(proj2(proj2(stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 128 Ex) (eq_refl:eval x (panLang.Const(n2w 0))=_) Put2)) addr ltac:(apply Outside;cbn;auto 10)).
rewrite(proj2(proj2(stored_word _ _ _ _ _ _ (gas_address_eval w _ ev 120 Ew) Em Put)) addr ltac:(apply Outside;cbn;auto 10)).
change(memory z addr=memory s addr).
rewrite(halt_frame_writes entry z ev spent (left+spill)%w err rv' Eu eq_refl).
* exact Initial.
* apply(frame_slot_read _ ev);[exact Eu|change(memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
* apply(frame_slot_read _ ev);[exact Eu|change(memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
* exact Halt.
* intros i I;apply Outside;cbn [List.In] in I |- *;tauto.
Qed.
End Qz2da.

Module Qz2db.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2c1 Qz2c9.
Import Qz2cd Qz2cb Qz150 Qzdb.
Import Qz2ce Qz2d4.
Definition link_offsets:list N:=[0;8;16;40].
Lemma transport_spill_links {F} (s t:state 64 F) ev rec fs P:
spill_chain s ev rec fs ->
(forall f,List.In f fs ->protected_offsets (snd f) link_offsets P) ->
(forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold gas_cell in *;rewrite Safe;[assumption|exact(Fields (ev,rec)(or_introl eq_refl) 16 ltac:(cbv [link_offsets List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f (or_intror I))|exact Safe]].
unfold frame_link,gas_cell in *;specialize(Fields (ev,rec) (or_introl eq_refl));cbn [snd] in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite (proj1 WORD_ADD_0) in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv [link_offsets List.In];tauto);assumption.
Qed.
Theorem stopped_chain_debit {F} (s t:state 64 F) ev rec tail:
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
spill_chain s ev rec ((ev,rec)::tail) ->
(forall i,List.In i link_offsets ->gas_cell t rec i=gas_cell s rec i) ->
chain_footprint tail (fun a=>memory t a=memory s a) ->
spendable t ev<=spendable s ev ->runnable_bit s ev rec=1 ->runnable_bit t ev rec=0 ->
exists m,gas_potential t m /\m<chain_weight s ((ev,rec)::tail).
Proof.
intros E C Ch Head Tail Sum On Off.
assert(Keep:spill_chain t ev rec ((ev,rec)::tail)).
{ apply(transport_spill_links s t ev rec _ (fun a=>memory t a=memory s a) Ch);[|auto].
intros f [<-|I] i J;[exact(Head i J)|].
apply(proj2(Tail f I));destruct J as [<-|[<-|[<-|[<-|[]]]]];cbv [record_offsets List.In];tauto. }
assert(T:chain_weight t tail=chain_weight s tail) by exact(total_footprint s t tail _ Tail (fun a H=>H)).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|].
change(frame_weight t (ev,rec)+chain_weight t tail<frame_weight s (ev,rec)+chain_weight s tail).
unfold frame_weight;cbn [fst snd];rewrite T,On,Off;unfold spendable in Sum;lia.
Qed.
End Qz2db.

Module Qz2dc.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz17 Qz2c1.
Definition active_spill_layout {F} (s:state 64 F):=forall ev rec tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
spill_chain s ev rec ((ev,rec)::tail) ->w2n ev+280<=dimword 64 /\ separated_chain ev rec tail /\runnable_bit s ev rec=1.
Lemma potential_head {F} (s:state 64 F) n:gas_potential s n ->exists ev rec tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
spill_chain s ev rec ((ev,rec)::tail) /\ n=chain_weight s ((ev,rec)::tail).
Proof.
intros (ev & rec & fs & E & R & C & ->);inversion C;subst;eexists _,_,_;repeat split;eassumption.
Qed.
Lemma basic_event_debit {F} (s t:state 64 F) b k n:code s=guest_table ->
(b=n2w 0 \/b=n2w 91) ->active_spill_layout s ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b k) ->exists m,gas_potential t m /\m<n.
Proof.
intros C Kind L P Step;destruct(potential_head s n P) as (ev & rec & tail & Ev & Cur & Ch & ->).
destruct(L ev rec tail Ev Cur Ch) as (Room & Sep & Ready);destruct Kind as [->| ->].
- destruct(stop_spill_debit s t ev rec tail k C Ev Cur Room Ch Sep Ready Step) as (m & Next & Paid);exists m;split;[exact Next|lia].
- destruct(jump_spill_debit s t ev rec tail k C Ev Cur Room Ch Sep Step) as (m & Next & Paid);exists m;split;[exact Next|lia].
Qed.
End Qz2dc.

Module Qz2dd.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz1c5 Qz251 Qz50 Qz90 Qzc Qz3c.
Import extra.
Import Qz251 Qz90 Qzc Qz10.
Import Qz2d1 Qz50 Qz1c6 Qz250 Qz1c1 Qz18a Qz1c4.
Lemma direct_dispatch_frame {F} (s t:state 64 F) op tag exn:
has_word s(strlit "op")(w2w op) ->raises_directly op=true ->
evaluate(dispatcher,s)=(Some(Exception tag exn),t) ->state_frame t=state_frame s.
Proof.
intros Op;unfold raises_directly;destruct(dispatch_route (w2w op) dispatcher) as [[n [leaf|]]|] eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;try discriminate;inversion Run;subst;reflexivity.
Qed.
Definition failed_frame_call {F} (s t:state 64 F) (byte:word 8):=
exists pc u z exn,let at_call:=frame_call_state(before_selection s)pc in
let entry:=dispatch_entry at_call (w2w byte) in
evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals at_call)z))=(None,u) /\state_frame t=state_frame u.
Theorem detailed_frame_row {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/ (exists b j,event_step s t (opcode_returned b j)) \/
(exists b j h,event_step s t (opcode_failed b j h) /\failed_frame_call s t b).
Proof.
intros C E W;destruct(frame_iteration_split s t k C E W) as [Done|(pc & u & b & n & Pc & Byte & Call & N & End & ->)];[left;exact Done|right].
set(at_call:=frame_call_state(before_selection s)pc) in *.
destruct(frame_call_execution at_call u _ n C Byte Call N) as (z & j & J & [(rv & Run & -> & ->)|(exn & h & Run & Handler & H & ->)]).
- left;exists b,j,pc,z,rv;auto.
- right;exists b,j,h;split.
+ exists pc,z,exn;split;[exact Pc|split;[exact Byte|split;[exact J|split;[exact Run|]]]].
assert(Cz:code z=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in * end.
split;[apply(frame_stopped_transfer u t End);exact(frame_error_call_stops caught u Cz Handler)|].
exact(Qz8f.guest_quote_sound statement_steps 3 _ _ frame_handler_quote caught h Cz H).
+ exists pc,u,z,exn;auto.
Qed.
End Qz2dd.

Module Qz2de.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz17 Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Definition handler_stack_layout ev rec tail:=chain_footprint tail (handler_outside ev rec).
Theorem handler_chain_debit {F} (s t:state 64 F) ev rec empty err reg spill spent ret tail:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->has_word s(strlit "err")err ->
gas_cell s ev 64=panSem.Word reg ->gas_cell s ev 192=panSem.Word spill ->gas_cell s ev 184=panSem.Word spent ->
(forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w) ->
spill_chain s ev rec ((ev,rec)::tail) ->handler_stack_layout ev rec tail ->runnable_bit s ev rec=1 ->
evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->
exists m,gas_potential t m /\m<chain_weight s ((ev,rec)::tail).
Proof.
intros C Ev Rec Empty Sep Room Err R S P Dom Ch Layout On Run.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
apply(stopped_chain_debit s t ev rec tail Et Ct Ch).
- intros i In;unfold gas_cell;apply Safe;split.
+ intros j J Eq;apply(f_equal w2n) in Eq;destruct In as [<-|[<-|[<-|[<-|[]]]]];destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !frame_address in Eq by lia;lia.
+ intros Eq;apply(f_equal w2n) in Eq;destruct In as [<-|[<-|[<-|[<-|[]]]]];rewrite !frame_address in Eq by lia;lia.
- intros f I;destruct(Layout f I) as [A B];split;intros j J;apply Safe;[exact(A j J)|exact(B j J)].
- rewrite(measured_fields s ev _ _ R S);exact(handler_spendable_bound s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run).
- exact On.
- exact Off.
Qed.
End Qz2de.

Module Qz2df.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz1c5 Qz251 Qz50 Qz90 Qzc Qz3c.
Import extra.
Import Qz251 Qz90 Qzc Qz10.
Import Qz2d1 Qz50 Qz1c6 Qz250 Qz1c1 Qz18a Qz1c4.
Import Qz63 Qz4d Qzb.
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
intros C Err Call;destruct(Qz10.source_work_total statement_steps frame_error_call s) as (h & H).
destruct(discard_returned_grade _ _ _ _ h Call H) as (vs & b & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn [frame_error_call extra.OPT_MMAP eval] in Args;rewrite Err in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:A;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(single_arg_word _ _ Shape) as [err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body || reflexivity.
Qed.
End Qz2df.
