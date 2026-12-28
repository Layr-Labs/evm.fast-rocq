From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0024 ProofBatch0004 ProofBatch0015 ProofBatch0018 ProofBatch0028 ProofBatch0035 ProofBatch0025 ProofBatch0005 ProofBatch0019 ProofBatch0007 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0003 ProofBatch0026 ProofBatch0006 ProofBatch0009 ProofBatch0031 ProofBatch0011 ProofBatch0001 ProofBatch0022 ProofBatch0030 ProofBatch0032 ProofBatch0033 ProofBatch0027 ProofBatch0012 ProofBatch0016 ProofBatch0020 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Logic.Classical_Pred_Type.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QcLT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import QlD Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Qah.
Import Qsp.
Import QiP.
Section Capture.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition local_snapshot (s:state 64 F):=exists st sh q v,
reached root start(DecCall mark_key sh(strlit "scratch_mark")[] q)st /\clock s<clock st /\
FLOOKUP(globals s)frame_ptr_key=FLOOKUP(globals st)frame_ptr_key /\
FLOOKUP(globals st)(strlit "scratch_ptr")=Some v /\FLOOKUP(locals s)mark_key=Some v.
Definition live_snapshot live s:=live=true ->local_snapshot s.
Lemma move_snapshot (s t:state 64 F):clock t<=clock s ->
FLOOKUP(globals t)frame_ptr_key=FLOOKUP(globals s)frame_ptr_key ->
FLOOKUP(locals t)mark_key=FLOOKUP(locals s)mark_key ->local_snapshot s ->local_snapshot t.
Proof.
intros C G L (st & sh & q & v & Site & Early & Frame & Scratch & V).
exists st,sh,q,v;rewrite G,L;split;[exact Site|split;[lia|auto]].
Qed.
Lemma inherit_local (s t:state 64 F) k v:distinct_mark k=true ->clock t<=clock s ->
FLOOKUP(globals t)frame_ptr_key=FLOOKUP(globals s)frame_ptr_key ->local_snapshot s ->
local_snapshot(set_var k v(set_locals(locals s)t)).
Proof.
intros Dif C G;apply(move_snapshot s);[exact C|exact G|].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|N];[|reflexivity].
unfold distinct_mark in Dif;subst;rewrite(proj2(bool_decide_spec _) eq_refl) in Dif;discriminate.
Qed.
Lemma live_after_run p (s t:state 64 F) live r:code s=guest_table ->live_snapshot live s ->
evaluate(p,s)=(r,t) ->resumes r ->live_snapshot(live &&keeps_live p)t.
Proof.
intros C Life Run Ok H;apply andb_true_iff in H as [Live Both];apply andb_true_iff in Both as [Local Frame].
exact(move_snapshot s t (evaluate_clock _ _ _ _ Run)(unchanged_frame_pointer _ _ _ _ C Frame Run)
(frame_slot_sound mark_key _ Local _ _ _ Run Ok)(Life Live)).
Qed.
Local Opaque guest_table evaluate.
Lemma resumed_pointer (s u:state 64 F) f args b ls rt res:code s=guest_table ->
QJ.entry_call s f args b ls rt ->leaves_frame_ptr f=true ->
evaluate(b,set_locals ls(dec_clock s))=(res,u) ->
FLOOKUP(globals u)frame_ptr_key=FLOOKUP(globals s)frame_ptr_key.
Proof.
intros C Enter Pure Run;pose proof(allowed_callee _ _ closed_frame_ptr _ _ _ _ _ _ C Enter Pure) as B.
exact(unchanged_frame_pointer b (set_locals ls(dec_clock s))u res C B Run).
Qed.
Lemma return_snapshot k sh f args q (s u:state 64 F) b ls rt val live:
code s=guest_table ->reached root start(DecCall k sh f args q)s ->live_snapshot live s ->
QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
live_snapshot(after_live live k f args)(set_var k val(set_locals(locals s)u)).
Proof.
intros C Site Life Enter Run Q;pose proof(evaluate_clock _ _ _ _ Run) as Spent;change(clock u<=clock s-1) in Spent.
unfold after_live in Q;apply orb_true_iff in Q as [Capture|Pass].
- unfold scratch_checkpoint in Capture;apply andb_true_iff in Capture as [Pair A];apply andb_true_iff in Pair as [Fn Key].
apply bool_decide_spec in Fn,Key;subst f k;destruct args;[|discriminate A].
pose proof(mark_global_read ScratchMark _ [] _ _ _ s u val eq_refl eq_refl C Enter Run) as Mark.
pose proof Enter as (vs & A0 & L0 & Tick).
exists s,sh,q,val;split;[exact Site|split;[change(clock u<clock s);lia|split]].
+ exact(resumed_pointer s u (strlit "scratch_mark") [] b ls rt _ C Enter eq_refl Run).
+ split;[exact Mark|cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- apply andb_true_iff in Pass as [Both Pure];apply andb_true_iff in Both as [On Dif].
exact(inherit_local s u k val Dif ltac:(lia)(resumed_pointer s u f args b ls rt _ C Enter Pure Run)(Life On)).
Qed.
End Capture.
End QcLT.

Module Qc9T.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import QlD Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Qah.
Import Qsp.
Import QiP.
Import QcLT.
Local Opaque guestAst.
Lemma live_callee_check {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
QJ.entry_call s f args b ls sh ->check_live(passes_local f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof guest_live_mark_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Section Path.
Context {F:Type} (root:prog 64) (start:state 64 F).
Let Life:=live_snapshot root start.
Lemma callee_snapshot (s:state 64 F) f args b ls sh live:code s=guest_table ->
QJ.entry_call s f args b ls sh ->checks_live_mark live f args=true ->Life live s ->
Life(passes_local f)(set_locals ls(dec_clock s)).
Proof.
intros C Enter Check Old Fwd;unfold checks_live_mark in Check;rewrite Fwd in Check;apply andb_true_iff in Check as [_ Q].
change((live && match args with [_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)%bool=true) in Q.
apply andb_true_iff in Q as [On Q];destruct args as [|x [|y [|z [|e [|a xs]]]]];try discriminate Q.
destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;rewrite Q in Enter.
unfold passes_local in Fwd;apply bool_decide_spec in Fwd;subst f.
destruct(select_fourth_mark s x y z (Var Local mark_key)b ls sh Enter C) as (v & Eval & M).
apply(move_snapshot root start s);[cbn [clock set_locals dec_clock set_clock];lia|reflexivity| |exact(Old On)].
change(FLOOKUP ls mark_key=FLOOKUP(locals s)mark_key);change(FLOOKUP(locals s)mark_key=Some v) in Eval;rewrite Eval;exact M.
all:try (destruct e; try destruct v; discriminate Q).
Qed.
Variable Checked:check_live false root=true.
Variable Code:code start=guest_table.
Theorem installed_snapshot p s:reached root start p s ->exists live,check_live live p=true /\ Life live s.
Proof.
intro Site;induction Site.
- exists false;split;[exact Checked|discriminate].
- destruct IHSite as (live & Q & Lives);pose proof(path_code _ _ Code _ _ Site) as C.
destruct H;cbn [check_live] in Q.
+ exists(live &&distinct_mark x);split;[exact Q|intro Hk;apply andb_true_iff in Hk as [On Dif];exact(inherit_local root start s s x val Dif (N.le_refl _) eq_refl (Lives On))].
+ exists live;apply andb_true_iff in Q;tauto.
+ exists(live &&keeps_live p);apply andb_true_iff in Q;split;[tauto|exact(live_after_run root start p s u live None C Lives H I)].
+ exists live;apply andb_true_iff in Q;destruct(negb _);tauto.
+ exists(passes_local f);split;[exact(live_callee_check s _ _ _ _ _ C H)|].
eapply(callee_snapshot s f args body ls rt live C H);[|exact Lives].
destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
+ exists(passes_local f);split;[exact(live_callee_check s _ _ _ _ _ C H)|apply andb_true_iff in Q as [QC _];exact(callee_snapshot s f args body ls rt live C H QC Lives)].
+ exists(live &&keeps_live p);split;[exact Q|intro On].
apply andb_true_iff in On as [On _];apply(move_snapshot root start s);[cbn [clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+ exists(live &&keeps_live p);split.
* cbn [check_live];rewrite <-Bool.andb_assoc,Bool.andb_diag;exact Q.
* apply(live_after_run root start p (dec_clock s) u live r C);[intro On|exact H2|destruct H3 as [->| ->];exact I].
apply(move_snapshot root start s);[cbn [clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+ exists(live &&distinct_mark key &&leaves_frame_ptr f);apply andb_true_iff in Q;split;[tauto|].
intro Pass;apply andb_true_iff in Pass as [Pair Pure];apply andb_true_iff in Pair as [On Dif].
pose proof(evaluate_clock _ _ _ _ H0) as Time;change(clock u<=clock s-1) in Time.
exact(inherit_local root start s u key exn Dif ltac:(lia)(resumed_pointer s u f args body ls rt _ C H Pure H0)(Lives On)).
+ exists(after_live live key f args);apply andb_true_iff in Q;split;[tauto|eapply(return_snapshot root start);eassumption].
Qed.
End Path.
End Qc9T.

Module QsD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import QlD Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Qah.
Import Qsp.
Import QiP.
Import QcLT.
Import Ql1 Qc9T Qan Qiz Qay Qio.
Local Opaque guest_table guestAst evaluate.
Lemma release_uses_live p live:check_live live p=true ->
calls_here p(strlit "scratch_release")[Var Local mark_key] ->live=true.
Proof.
destruct p;cbn [calls_here];try contradiction;intros Q [-> ->];cbn [check_live] in Q.
- assert(K:checks_live_mark live(strlit "scratch_release")[Var Local mark_key]=true).
{ destruct o as [[dst [[tag [key h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto. }
change((live && true)%bool=true) in K;apply andb_true_iff in K;tauto.
- apply andb_true_iff in Q as [K _];change((live && true)%bool=true) in K;apply andb_true_iff in K;tauto.
Qed.
Lemma released_checkpoint {F} root (start s:state 64 F) p b ls sh w:code start=guest_table ->check_live false root=true ->
reached root start p s ->calls_here p(strlit "scratch_release")[Var Local mark_key] ->
QJ.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->
exists st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[] tail)st /\clock s<clock st /\
FLOOKUP(globals s)frame_ptr_key=FLOOKUP(globals st)frame_ptr_key /\FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord w).
Proof.
intros C Root Site Call (vs & Args & Lookup & Clock) M.
destruct(installed_snapshot root start Root C p s Site) as (live & Q & Life).
destruct(Life(release_uses_live _ _ Q Call)) as (st & sh0 & tail & v & Capture & Early & Frame & Sp & V).
cbn [OPT_MMAP eval] in Args;rewrite V in Args;injection Args as <-.
rewrite(path_code _ _ C _ _ Site) in Lookup.
destruct(QbP.unary_entry_value _ _ _ _ _ _ _ _ (release_lookup ScratchMark) Lookup) as (m & Pair & Local & _).
change(FLOOKUP ls(strlit "m")=Some(ValWord w)) in M;rewrite M in Local;injection Local as <-.
injection Pair as ->;exists st,sh0,tail;auto.
Qed.
Theorem lexical_release_order {F} root (start s:state 64 F) p b ls sh w hp fp sp:
code start=guest_table ->check_live false root=true ->reached root start p s ->
calls_here p(strlit "scratch_release")[Var Local mark_key] ->
QJ.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->arena_pointers s hp fp sp ->
(forall st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[] tail)st ->
clock s<clock st ->guest_arenas st) ->safe_scratch_mark fp w.
Proof.
intros C Check Path Here Enter M (_ & Fp & _) Prior.
destruct(released_checkpoint root start s p b ls sh w C Check Path Here Enter M) as (st & shape & tail & Site & Early & Frame & Scratch).
destruct(Prior _ _ _ Site Early) as (h & f & top & (_ & F0 & S) & _ & _ & _ & Ord & End0 & _ & _ & Align).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr")) in Frame.
rewrite Fp,F0 in Frame;injection Frame as ->;rewrite Scratch in S;injection S as <-;exact(conj Ord(conj End0 Align)).
Qed.
End QsD.

Module Qu0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Local Opaque guestAst guest_table evaluate.
Import QrW QzA QDW Qaf.
Definition child_capture_site(p:prog 64):=match p with DecCall k sh f args _=>is_mark k sh f args sk(strlit "scratch_mark")|_=>false end.




Section Observers.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observe arena_family)(functions guestAst)=true.


End Observers.


Import QbS QY.
End Qu0.

Module QG5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Local Opaque guestAst guest_table evaluate.
Import QrW QzA QDW Qaf.
Import Qu0 QcX QiO QjM QrP Q0X QaB QY.
Definition launched_pair {F} (start limit:state 64 F) scratch frame:=
exists p launch args,reached QG.entry_call start p launch /\calls_here p(strlit "start_child")args /\
clock limit<=clock launch /\has_word launch sk scratch /\has_word launch fk frame.
Lemma launch_capture {F} (start limit:state 64 F) scratch frame:
panSem.code start=guest_table ->launched_pair start limit scratch frame ->
exists old,capture_point start old /\clock limit<clock old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord scratch) /\
FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord frame).
Proof.
intros C (p & launch & args & Path & Here & Time & Sm & Fr);destruct(reached_start_phase start _ _ C Path) as (mode & Q & Ob).
assert(Legal:admissible mode(strlit "start_child")args=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as [-> ->];cbn [QrW.checked] in Q.
- destruct o as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto. }
destruct(launch_arguments _ _ Legal) as (-> & _).
destruct Ob as (old & sp & fp & Cap & T & S & P & W & V);unfold has_word in Sm,Fr,W,V.
rewrite Sm in W;injection W as <-;rewrite Fr in V;injection V as <-;exists old;split;[exact Cap|split;[lia|auto]].
Qed.
End QG5.

Module Qw0.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qcm.
Lemma decl_return_globals {F} key sh e q (s t:state 64 F) v :
evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof. intro E;destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & X & B & ->);exists x,u;auto. Qed.
Theorem finish_message_parent {F} (s t:state 64 F) child rec parent previous kind msg ret :
code s=guest_table ->FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child (Parent & Prev & Kind & Msg) NotCreate E.
destruct (decl_return_globals _ _ _ _ _ _ _ E) as (r & z & R & Body & M0);change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_return_globals _ _ _ _ _ _ _ Body) as (c & z' & C & Body' & M1);change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_globals _ _ _ _ _ _ _ E) as (val & z & V & T & Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct (decl_return_globals _ _ _ _ _ _ _ Body') as (refund & rz & ReadRefund & RefundBody & RM).
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_globals _ _ _ _ _ _ _ Body') as (val & z & _ & T & Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body';cbn [evaluate_body] in Body'.
assert (Skip:eval entry (Cmp Equal (Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite K;cbn [ValWord word_cmp];unfold bool_decide;destruct (decide _);congruence || reflexivity. }
rewrite Skip in Body';change (negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body';cbn iota in Body';rewrite (evaluate_eqn panLang.Skip) in Body'.
apply (set_frame_global _ _ _ entry _ _ _ P) in Body'.
set (pstate:=set_global (strlit "ev") (ValWord parent) entry) in *.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body';cbn [evaluate_body] in Body'.

lazymatch type of Body' with context [eval ?a ?e]=>destruct (eval a e) as [v|] eqn:Read in Body' end;[|discriminate Body'].
pose proof (record_value pstate rec 8 previous v Re Prev Read) as ->.
destruct (is_valid_value _ _ _ _) in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(finish_dispatch_globals st last _ Code Body') as (Gev & Gcur);
assert(G:globals t=globals last) by congruence;rewrite G,Gev,Gcur end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qw0.

Module QxJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Qw0 Ql8 Qc6 Qbo QbK Qno.
Definition launched_record {F} (start s:state 64 F) rec:=
exists scratch frame,gas_cell s rec 48=panSem.Word scratch /\gas_cell s rec 56=panSem.Word frame /\launched_pair start s scratch frame.
Lemma move_launched_record {F} (start s t:state 64 F) rec:
launched_record start s rec ->clock t<=clock s ->
gas_cell t rec 48=gas_cell s rec 48 ->gas_cell t rec 56=gas_cell s rec 56 ->launched_record start t rec.
Proof.
intros (scratch & frame & A & B & p & launch & args & Site & Here & Time & Words) Before S M.
exists scratch,frame;split;[congruence|split;[congruence|exists p,launch,args;split;[exact Site|split;[exact Here|split;[lia|exact Words]]]]].
Qed.
End QxJ.

Module Qpj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Definition kind_test:exp 64:=Cmp Equal (gas_load(strlit "cur_cont")16)(panLang.Const(n2w 0)).
Definition kind_testb (e:exp 64):=match e with
|Cmp Equal (panLang.Load One(Op Add [Var Global k;panLang.Const i]))(panLang.Const z)=>bool_decide(k=strlit "cur_cont" /\i=n2w 16 /\z=n2w 0)
|_=>false end.
Lemma kind_testb_sound e:kind_testb e=true ->e=kind_test.
Proof. unfold kind_testb;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H as (-> & -> & ->);reflexivity. Qed.
Definition is_finish f:=bool_decide(f=strlit "finish_child").
Definition guard_call mode f:=negb(is_finish f)||mode.
Fixpoint guard_check mode(p:prog 64):=match p with
|Dec k sh e q=>(negb(rec_decl k sh e)||mode) &&guard_check mode q
|Seq a b=>guard_check false a &&guard_check false b
|If e a b=>guard_check false a &&guard_check(kind_testb e)b
|While _ q=>guard_check false q
|DecCall _ _ f _ q=>guard_call mode f &&guard_check false q
|panLang.Call h f _=>guard_call mode f && match h with Some(_,Some(_,(_,q)))=>guard_check false q|_=>true end
|_=>true end.
Definition checked_kind_fn(d:funname*(list(varname*shape)*(prog 64*shape))):=guard_check(is_finish(fst d))(fst(snd(snd d))).
Example kind_guard_program:forallb checked_kind_fn(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma kind_table_member rows f ps b rt:
FLOOKUP(FUPDATE_LIST FEMPTY rows) f=Some(ps,(b,rt)) ->
forallb checked_kind_fn rows=true ->guard_check(is_finish f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _)) Check _ Found).
Qed.
Local Opaque guestAst.
Local Transparent guest_table.
Lemma kind_callee_checked {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
QJ.entry_call s f args b ls sh ->guard_check(is_finish f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(kind_table_member (functions guestAst) f ps q rt D kind_guard_program).
Qed.
Local Opaque guest_table.
End Qpj.

Module QrR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qpj.
Definition child_mode {F} m (s:state 64 F):=m=true ->eval s kind_test=Some(ValWord(n2w 0)).
Lemma child_call_mode {F} mode f ls(s:state 64 F):guard_call mode f=true ->child_mode mode s ->child_mode(is_finish f)(set_locals ls(dec_clock s)).
Proof. unfold guard_call,child_mode;destruct(is_finish f),mode;cbn;congruence ||auto. Qed.
Lemma reached_child_mode {F} (start:state 64 F) p s:code start=guest_table ->reached QG.entry_call start p s ->
exists mode,guard_check mode p=true /\child_mode mode s.
Proof.
intros C Site;induction Site.
- exists false;split;[reflexivity|discriminate].
- destruct IHSite as (m & Q & Ob);pose proof(path_code _ _ C _ _ Site) as Cs;destruct H;cbn [guard_check] in Q.
+ exists m;apply andb_true_iff in Q;split;[tauto|exact Ob].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ apply andb_true_iff in Q as (A & B);destruct(negb(bool_decide(w=n2w 0))) eqn:Z.
* exists false;split;[exact A|discriminate].
* exists(kind_testb g);split;[exact B|intro Yes;apply kind_testb_sound in Yes;subst g;apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;assumption].
+ exists(is_finish f);split;[exact(kind_callee_checked _ _ _ _ _ _ Cs H)|apply(child_call_mode m);[apply andb_true_iff in Q;tauto|exact Ob]].
+ exists(is_finish f);split;[exact(kind_callee_checked _ _ _ _ _ _ Cs H)|apply(child_call_mode m);[apply andb_true_iff in Q;tauto|exact Ob]].
+ exists false;split;[exact Q|discriminate].
+ exists false;split;[reflexivity || exact Q|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
Qed.
Theorem reached_finish_kind_test {F}(start s:state 64 F):code start=guest_table ->reached QG.entry_call start finish_body s ->
eval s kind_test=Some(ValWord(n2w 0)).
Proof.
intros C R;destruct(reached_child_mode _ _ _ C R) as ([|] & Q & Obs);[exact(Obs eq_refl)|discriminate Q].
Qed.
Theorem reached_finish_kind {F}(start s:state 64 F) rec:code start=guest_table ->reached QG.entry_call start finish_body s ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
exists kind,gas_cell s rec 16=panSem.Word kind /\kind<>n2w 0.
Proof.
intros C At Cur;pose proof(reached_finish_kind_test _ _ C At) as G.
unfold kind_test in G;cbn [eval] in G.
destruct(eval s (gas_load(strlit "cur_cont")16)) as [[[kind]| | ]|] eqn:L;try discriminate G.
exists kind;split;[exact(read_cell_word _ _ _ _ (gas_address_eval s _ rec 16 Cur) L)|intros ->;discriminate G].
Qed.
End QrR.

Module Qkd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Qw0 Ql8 Qc6 Qbo QbK Qno.
Import QxJ QrR.
Inductive launch_chain {F} (start s:state 64 F) (root:word 64):word 64->list(word 64)->Prop:=
|launch_root:gas_cell s root 16=panSem.Word(n2w 0) ->launch_chain start s root root []
|launch_child rec prev kind tail:gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->launched_record start s rec ->launch_chain start s root prev tail ->launch_chain start s root rec (rec::tail).




Definition launch_cells root (stack:list(word 64))(P:word 64->Prop):=P(root+n2w 16)%w /\forall rec,List.In rec stack ->
forall off,List.In off [8;16;48;56] ->P(rec+n2w off)%w.
Lemma transport_launch_chain {F}(start s t:state 64 F) root rec stack:
launch_chain start s root rec stack ->clock t<=clock s ->
launch_cells root stack (fun a=>memory t a=memory s a) ->launch_chain start t root rec stack.
Proof.
intros Chain Time;induction Chain;intros (Root & Cells).
- constructor;unfold gas_cell in *;congruence.
- assert(Keep:forall i,List.In i [8;16;48;56] ->gas_cell t rec i=gas_cell s rec i) by(exact(Cells rec (or_introl eq_refl))).
eapply(launch_child _ _ _ rec prev kind);[rewrite Keep by(cbn;auto);assumption|rewrite Keep by(cbn;auto);assumption|assumption| |].
+ apply(move_launched_record _ s _ _ H2 Time);apply Keep;cbn;auto.
+ apply IHChain;split;[exact Root|intros r In;exact(Cells r (or_intror In))].
Qed.
End Qkd.

Module QjD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Qw0 Ql8 Qc6 Qbo QbK Qno.
Import QaU Qcu Qaq.
Fixpoint no_body_return (p:prog 64):bool:=match p with
|Seq a b|If _ a b=>no_body_return a &&no_body_return b
|Dec _ _ _ b=>no_body_return b
|panLang.Call(Some(None,Some(_,(_,h)))) _ _=>no_body_return h
|_=>falls_through p end.
Lemma no_body_return_sound {F} p:no_body_return p=true ->forall(s t:state 64 F) v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [no_body_return];try solve[intros H st fin rv R;exact(falls_through_sound _ H _ _ _ R)].
- intros H st fin rv R;destruct(returned_decl _ _ _ _ _ _ _ R) as (x & u & _ & B & _);exact(IH p H _ _ _ B).
- intros H st fin rv R;apply Bool.andb_true_iff in H as (A & B);rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(p1,st)) as [[o|] u] eqn:L;[injection R as -> _;exact(IH p1 A _ _ _ L)|exact(IH p2 B _ _ _ R)].
- intros H st fin rv R;apply Bool.andb_true_iff in H as (A & B);rewrite evaluate_eqn in R;cbn [evaluate_body] in R.
destruct(eval st e) as [[[w]| | ]|];try discriminate R;destruct(negb _);[exact(IH p1 A _ _ _ R)|exact(IH p2 B _ _ _ R)].
- destruct o as [[[dst|][[tag [key h]]|]]|];try solve[intros H st fin rv R;exact(falls_through_sound _ H _ _ _ R)].
intros H st fin rv R;rewrite evaluate_eqn in R;cbn [evaluate_body] in R.
destruct(extra.OPT_MMAP _ _) in R;[|discriminate R];destruct(lookup_code _ _ _) as [[pc [ls rt]]|] in R;[|discriminate R].
destruct(clock st=?0) in R;[discriminate R|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_)) as [[o|] z] in R;[destruct o|];try discriminate R;try solve[destruct(negb _) in R;discriminate R].
destruct(bool_decide _) in R;[|discriminate R];destruct(FLOOKUP _ _) in R;[|discriminate R];destruct(_ && _)%bool in R;[|discriminate R];exact(IH h H _ _ _ R).
Qed.
Definition creation_finish_prefix:=match drop_declarations 11 (function_body guestFn_finish_child) with Seq q _=>q|_=>panLang.Skip end.
Example creation_prefix_returns: no_body_return creation_finish_prefix=true.
Proof. vm_compute;reflexivity. Qed.
End QjD.

Module QLg.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qcm.
Import Qw0 QjD Ql5 QlD Qbo QbK Qno QJ Qau.
Theorem finish_saved_parent {F} (s t:state 64 F) child rec parent previous kind msg ret :
code s=guest_table ->FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> (forall en:state 64 F,memory en=memory s ->has_word en(strlit "rec")rec ->has_word en(strlit "kind")kind ->
table_writes_separate creation_finish_prefix en (rec+n2w 8)%w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child (Parent & Prev & Kind & Msg) ParentSlot E.
destruct (decl_return_globals _ _ _ _ _ _ _ E) as (r & z & R & Body & M0);change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_return_globals _ _ _ _ _ _ _ Body) as (c & z' & C & Body' & M1);change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_globals _ _ _ _ _ _ _ E) as (val & z & V & T & Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct (decl_return_globals _ _ _ _ _ _ _ Body') as (refund & rz & ReadRefund & RefundBody & RM).
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_globals _ _ _ _ _ _ _ Body') as (val & z & _ & T & Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with creation_finish_prefix in Body';
destruct(seq_return_after creation_finish_prefix rest entry _ _ (no_body_return_sound _ creation_prefix_returns) Body') as (mid & Pre & After) end.
clear Body';rename After into Body'.
assert(Rm:has_word mid(strlit "rec") rec) by(unfold has_word;rewrite(frame_slot_sound (strlit "rec") creation_finish_prefix eq_refl _ _ _ Pre I);exact Re).
assert(Pm:has_word mid(strlit "parent") parent) by(unfold has_word;rewrite(frame_slot_sound (strlit "parent") creation_finish_prefix eq_refl _ _ _ Pre I);exact P).
assert(Mid:gas_cell mid rec 8=panSem.Word previous).
{ unfold gas_cell;rewrite(run_memory_cell creation_finish_prefix entry (rec+n2w 8)%w Code (ParentSlot entry eq_refl Re K) (creation_finish_prefix,entry) (reached_root _ _) eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre) as Cm;change(code mid=code s) in Cm.
apply(set_frame_global _ _ _ mid _ _ _ Pm) in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid) in *.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body';cbn [evaluate_body] in Body'.

lazymatch type of Body' with context [eval ?a ?e]=>destruct (eval a e) as [v|] eqn:Read in Body' end;[|discriminate Body'].
pose proof (record_value pstate rec 8 previous v Rm Mid Read) as ->.
destruct (is_valid_value _ _ _ _) in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(finish_dispatch_globals st last _ (eq_trans Cm Code) Body') as (Gev & Gcur);
assert(G:globals t=globals last) by congruence;rewrite G,Gev,Gcur end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QLg.

Module QmZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ QrR.
Import Qkd QLg QjD Qw0.
Import QeV Qbc Qaa QbF Qbf QoN.
Definition live_launch_chain {F}(start s:state 64 F):=exists root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\launch_chain start s root rec stack.
End QmZ.

Module Qaaq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Definition finish_callers:=map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"main";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"].
Definition cannot_call_finish f:=negb(existsb(fun k=>bool_decide(f=k))finish_callers).
Example finish_callers_closed:forallb(excluded_entry finish_header cannot_call_finish)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example step_excludes_finish:excludes_site finish_header cannot_call_finish frame_step_select=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_step_no_finish {F}(s t:state 64 F):code s=guest_table ->~reached frame_step_select s finish_body t.
Proof. intros C R;discriminate(excluded_reach finish_header cannot_call_finish finish_callers_closed frame_step_select s finish_body t C step_excludes_finish R). Qed.
End Qaaq.

Module QGy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Import QaN QL2 Qaaq Qac QaT QaF QeW Qag.
Definition finish_condition:=match frame_finish_select with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Definition finish_when_done:=match frame_finish_select with If _ p _=>p|_=>panLang.Skip end.
Lemma disabled_finish {F}(s u:state 64 F):has_word s(strlit "done")(n2w 0) ->~reached frame_finish_select s finish_body u.
Proof.
intros D R;change(reached(If finish_condition finish_when_done panLang.Skip)s finish_body u) in R.
destruct(reach_first _ _ _ _ R) as [(Bad & _)|(q & t & Edge & More)];[discriminate Bad|];inversion Edge;subst.
assert(Off:eval t finish_condition=Some(ValWord(n2w 0))) by(cbn [finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite D;reflexivity).
match goal with H:eval t finish_condition=Some(ValWord ?w) |- _=>rewrite Off in H;injection H as <- end.
change(reached panLang.Skip t finish_body u) in More;destruct(reach_first _ _ _ _ More) as [(Bad & _)|(a & v & Step & _)];[discriminate Bad|inversion Step].
Qed.
Lemma selection_before_finish {F}(s mid u:state 64 F):code s=guest_table ->evaluate(frame_step_select,before_selection s)=(None,mid) ->
reached frame_finish_select mid finish_body u ->state_frame mid=state_frame s.
Proof.
intros C Select At;destruct(source_work_total statement_steps frame_step_select (before_selection s)) as (j & J).
destruct(frame_step_selection _ _ _ Select J) as [(_ & Same & _)|(pc & z & n & _ & Call & N & -> & _)].
- exact Same.
- exfalso;eapply disabled_finish;[|exact At].
assert(D:has_word z(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection s)pc) z n C Call N);unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold leave_local,has_word;cbn [set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QGy.

Module QjH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Import QaN QL2 Qaaq Qac QaT QaF QeW Qag.
Import QGy.
Import Qur Qpj.
Definition excludes_finish:=excludes_site finish_header cannot_call_finish.
Lemma excluded_finish_reach {F} p (s t:state 64 F):code s=guest_table ->excludes_finish p=true ->~reached p s finish_body t.
Proof. intros C Q R;discriminate(excluded_reach _ _ finish_callers_closed p s finish_body t C Q R). Qed.
Definition finish_after_header:=match finish_body with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example finish_suffix_excludes:excludes_finish finish_after_header=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_no_reentry {F}(s t:state 64 F):code s=guest_table ->reached finish_body s finish_body t ->t=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R) as [(_ & ->)|(q & u & E & Tail)];[reflexivity|].
change(child_run(Dec(strlit "rec")One(Var Global(strlit "cur_cont"))finish_after_header)s q u) in E;inversion E;subst;exfalso;lazymatch type of Tail with reached _ ?st _ _=>exact(excluded_finish_reach finish_after_header st t C finish_suffix_excludes Tail) end.
Qed.
Definition child_catch:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]:prog 64.
Definition child_invoke:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err2",child_catch))))(strlit "finish_child")[].
Definition child_arm:=Dec(strlit "err2")One(panLang.Const(n2w 0))child_invoke.
Definition choose_child:=If kind_test root_finish child_arm.
Example choose_child_shape:finish_when_done=Seq panLang.Skip(Seq(panLang.Call(Some(None,None))(strlit "frame_epilogue")[])choose_child).
Proof. reflexivity. Qed.
Lemma invoke_child_data {F}(s t:state 64 F):code s=guest_table ->reached child_invoke s finish_body t ->memory_globals t=memory_globals s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R) as [(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold child_invoke in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as (vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C finish_decl L) as -> end.
lazymatch type of Tail with reached finish_body ?entry _ _=>pose proof(finish_no_reentry entry t C Tail) as -> end;reflexivity.
- exfalso;lazymatch type of Tail with reached _ ?st _ _=>refine(excluded_finish_reach child_catch st t _ eq_refl Tail) end.
lazymatch goal with H:evaluate(_,_)=(Some(Exception _ _),?st) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H) C) end.
Qed.
Lemma choose_child_data {F}(s t:state 64 F):code s=guest_table ->reached choose_child s finish_body t ->memory_globals t=memory_globals s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R) as [(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|];unfold choose_child in Edge;inversion Edge;subst.
match goal with H:eval _ kind_test=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0))) in Tail end.
- exfalso;exact(excluded_finish_reach root_finish _ _ C eq_refl Tail).
- destruct(reach_first _ _ _ _ Tail) as [(Bad & _)|(q & v & E & More)];[discriminate Bad|];unfold child_arm in E;inversion E;subst.
lazymatch type of More with reached child_invoke ?st _ _=>exact(invoke_child_data st t C More) end.
Qed.
End QjH.

Module QgU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Import QaN QL2 Qaaq Qac QaT QaF QeW Qag.
Import QGy.
Import QbK Qno QjH Qkd QaO Qcm Qah Qur Qau.
Definition epilogue_call:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].




Lemma cleanup_reaches_epilogue {F}(s u:state 64 F):code s=guest_table ->reached frame_finish_select s finish_body u ->
exists t,evaluate(epilogue_call,s)=(None,t) /\reached choose_child t finish_body u.
Proof.
intros C R;change(reached(If finish_condition finish_when_done panLang.Skip)s finish_body u) in R.
destruct(reach_first _ _ _ _ R) as [(Bad & _)|(q & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with H:eval _ finish_condition=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0))) in Tail end.
2:exfalso;exact(excluded_finish_reach panLang.Skip _ _ C eq_refl Tail).
rewrite choose_child_shape in Tail.
destruct(reach_first _ _ _ _ Tail) as [(Bad & _)|(q & mid & E & More)];[discriminate Bad|];inversion E;subst.
- exfalso;exact(excluded_finish_reach panLang.Skip _ _ C eq_refl More).
- match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
destruct(reach_first _ _ _ _ More) as [(Bad & _)|(b & v & E2 & Rest)];[discriminate Bad|];inversion E2;subst.
+ exfalso;exact(excluded_finish_reach epilogue_call _ _ C eq_refl Rest).
+ eexists;split;eassumption.
Qed.
End QgU.

Module QDw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Import QaN QL2 Qaaq Qac QaT QaF QeW Qag.
Import QGy.
Import QbK Qno QjH Qkd QaO Qcm Qah Qur Qau.
Import Qpj QaZ QbQ Qba QgU QaB QBT.
Lemma root_finish_clears_go {F}(s t:state 64 F):evaluate(root_finish,s)=(None,t) ->has_word t(strlit "go")(n2w 0).
Proof.
intros E;destruct(seq_done _ _ _ _ E) as(x & _ & More);destruct(seq_done _ _ _ _ More) as(y & _ & Assign).
destruct(assignment_state _ _ _ _ Assign) as(v & [= <-] & ->);apply bind_same.
Qed.
Lemma continuing_choose_child {F}(s t:state 64 F):evaluate(choose_child,s)=(None,t) ->
~has_word t(strlit "go")(n2w 0) ->
exists u,evaluate(child_invoke,set_var(strlit "err2")(ValWord(n2w 0))s)=(None,u) /\t=leave_local s u(strlit "err2").
Proof.
intros E Again;unfold choose_child in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s kind_test) as [[[w]| | ]|] in E;try discriminate E;destruct(negb _) in E;[exfalso;apply Again;exact(root_finish_clears_go _ _ E)|].
destruct(normal_decl _ _ _ _ _ _ E) as(x & u & [= <-] & Call & End);exists u;auto.
Qed.
Theorem continuing_cleanup {F}(s t:state 64 F):has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
~has_word t(strlit "go")(n2w 0) ->
exists mid u,evaluate(epilogue_call,s)=(None,mid) /\evaluate(child_invoke,set_var(strlit "err2")(ValWord(n2w 0))mid)=(None,u) /\t=leave_local mid u(strlit "err2").
Proof.
intros Done E Again;change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(On:eval s finish_condition=Some(ValWord(n2w 1))) by(cbn [finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E;rewrite choose_child_shape in E.
destruct(seq_done _ _ _ _ E) as(z & Skip & Work);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Work) as(mid & Epi & B);destruct(continuing_choose_child _ _ B Again) as(u & Call & Eq);exists mid,u;auto.
Qed.
End QDw.

Module QiR.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.

Import QaT QHI Qcu.
Import QeN Qac QbQ.
Import QcY QL2 QaZ.
Import Qbf QmZ.
Definition leave_dispatch {F}(s u:state 64 F) pc:=leave_local s
(leave_local (before_selection s)(leave_local (set_var(strlit "pc")pc(before_selection s))u(strlit "err"))(strlit "pc"))(strlit "done").
Theorem normal_iteration_output {F}(s t:state 64 F):code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->
((exists mid fin,evaluate(frame_step_select,before_selection s)=(None,mid) /\has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\
evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,eval s (gas_load(strlit "ev")0)=Some pc /\evaluate(frame_dispatch_call,frame_call_state(before_selection s)pc)=(None,u) /\
t=leave_dispatch s u pc)).
Proof.
intros C E;destruct(source_work_total statement_steps frame_iteration s) as (k & W).
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin;auto 8.
- right;destruct (frame_fetch_byte _ _ Call) as (byte & Byte).
assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context [match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct (finish_skipped last fin h Dl Finish H) as (-> & ->).
exists pc,u;split;[exact Pc|split;[exact Call|reflexivity]].
Qed.
End QiR.

Module QBs.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.

Import QaT QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import Qbf QmZ.
Import QiR QJ Qaa QbQ Qba.
Lemma step_branch_path {F} root (start s t:state 64 F) g q:
reached root start(If g mark_frame_done q)s ->evaluate(If g mark_frame_done q,s)=(None,t) ->
t=set_var(strlit "done")(ValWord(n2w 1))s \/reached root start q s /\evaluate(q,s)=(None,t).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s g) as [[[w]| | ]|] eqn:G;try discriminate Run.
pose proof(branch_run (F:=F) g mark_frame_done q s w G) as B;destruct(negb _) in B,Run.
- destruct(assignment_state _ _ _ _ Run) as (x & [= <-] & ->);left;reflexivity.
- right;split;[eapply reached_child;eassumption|exact Run].
Qed.
Lemma step_decl_path {F} root (start s t:state 64 F) k sh e q:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(None,t) ->
exists x u,eval s e=Some x /\reached root start q(set_var k x s) /\evaluate(q,set_var k x s)=(None,u) /\t=leave_local s u k.
Proof.
intros At E;pose proof E as R;destruct(normal_decl _ _ _ _ _ _ E) as (x & u & X & Body & ->).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite X in R;destruct(bool_decide _) eqn:Sh in R;[apply bool_decide_spec in Sh|discriminate R].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem selector_launch_path {F} root (start s t:state 64 F):
reached root start frame_step_select s ->evaluate(frame_step_select,s)=(None,t) ->
(has_word t(strlit "done")(n2w 1) /\state_frame t=state_frame s) \/
exists pc u,eval s(gas_load(strlit "ev")0)=Some pc /\reached root start frame_dispatch_call(frame_call_state s pc) /\
evaluate(frame_dispatch_call,frame_call_state s pc)=(None,u) /\t=leave_local s (leave_local (set_var(strlit "pc")pc s)u(strlit "err"))(strlit "pc").
Proof.
intros At Run;destruct(step_branch_path _ _ _ _ _ _ At Run) as [->|(A & T)];[left;split;[apply bind_same|reflexivity]|].
destruct(step_branch_path _ _ _ _ _ _ A T) as [->|(B & V)];[left;split;[apply bind_same|reflexivity]|].
destruct(step_decl_path _ _ _ _ _ _ _ _ B V) as(pc & z & Pc & D & Q & ->).
destruct(step_branch_path _ _ _ _ _ _ D Q) as [->|(H & Next)].
{ left;split;[|reflexivity];unfold has_word,leave_local;cbn [set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(step_decl_path _ _ _ _ _ _ _ _ H Next) as(x & u & [= <-] & Reach & Call & ->).
right;exists pc,u;auto.
Qed.
End QBs.

Module QG8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Import QaN QL2 Qaaq Qac QaT QaF QeW Qag.
Import QGy.
Import QbK Qno QjH Qkd QaO Qcm Qah Qur Qau.
Import Qpj QaZ QbQ Qba QgU QaB QBT.
Import QDw QBs.
Lemma normal_branch_reach {F} root (start s t:state 64 F) g p q:reached root start(If g p q)s ->evaluate(If g p q,s)=(None,t) ->
(reached root start p s /\evaluate(p,s)=(None,t)) \/(reached root start q s /\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| | ]|] eqn:G;try discriminate E.
pose proof(branch_run g p q s w G) as Step;destruct(negb _) in Step,E;[left|right];split;try exact E;eapply reached_child;eassumption.
Qed.
Theorem reached_continuing_cleanup {F} root (start s t:state 64 F):reached root start frame_finish_select s ->
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->~has_word t(strlit "go")(n2w 0) ->
exists mid u,let call:=set_var(strlit "err2")(ValWord(n2w 0))mid in evaluate(epilogue_call,s)=(None,mid) /\
reached root start child_invoke call /\evaluate(child_invoke,call)=(None,u) /\t=leave_local mid u(strlit "err2").
Proof.
intros At Done E Again.
assert(On:eval s finish_condition=Some(ValWord(n2w 1))) by(cbn [finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
pose proof(branch_run finish_condition finish_when_done panLang.Skip s _ On) as Arm.
change(child_run frame_finish_select s finish_when_done s) in Arm.
assert(W:reached root start finish_when_done s) by(eapply reached_child;eassumption).
change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite On in E;change(evaluate(finish_when_done,s)=(None,t)) in E.
rewrite choose_child_shape in W,E;destruct(seq_done _ _ _ _ E) as (z & Skip & Work);pose proof Skip as S;rewrite evaluate_eqn in S;injection S as <-.
assert(N:reached root start(Seq epilogue_call choose_child)s) by(eapply reached_child;[exact W|eapply seq_right_run;exact Skip]).
destruct(seq_done _ _ _ _ Work) as(mid & Epi & Do).
assert(K:reached root start choose_child mid) by(eapply reached_child;[exact N|eapply seq_right_run;exact Epi]).
destruct(normal_branch_reach _ _ _ _ _ _ _ K Do) as [(_ & R)|(Visit & Body)];[exfalso;apply Again;exact(root_finish_clears_go _ _ R)|].
destruct(step_decl_path _ _ _ _ _ _ _ _ Visit Body) as(x & u & [= <-] & Hit & Invoke & End).
exists mid,u;auto.
Qed.
End QG8.

Module Qmq.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.

Import QaT QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import Qbf QmZ.
Import QiR QJ Qaa QbQ Qba.
Import QBs.
Theorem iteration_launch_results {F} root (start s t:state 64 F):
code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
(exists mid fin,reached root start frame_finish_select mid /\evaluate(frame_step_select,before_selection s)=(None,mid) /\
has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,let call:=frame_call_state(before_selection s)pc in reached root start frame_dispatch_call call /\
evaluate(frame_dispatch_call,call)=(None,u) /\t=leave_dispatch s u pc).
Proof.
intros C At E;destruct(step_decl_path _ _ _ _ _ _ _ _ At E) as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B) as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s)) by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left) as [(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(source_work_total statement_steps frame_dispatch_call(frame_call_state(before_selection s)pc)) as(n & N).
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection s)pc) u n C Call N);
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st) in * end.
assert(Dl:has_word last(strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(source_work_total statement_steps frame_finish_select last) as(j & J);destruct(finish_skipped _ _ _ Dl Right J) as (-> & _).
exists pc,u;auto.
Qed.
End Qmq.

Module Qa4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6 Qbo QbK Qno.
Import QxJ QrR.
Import Qkd QLg QjD Qw0.
Import QeV Qbc Qaa QbF Qbf QoN.
Import QmZ QgU.
Import QcY QG8 Qmq QiR QjH QaT Qag Qac QaB.

Definition finish_or_error(r:option(result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
End Qa4.

Module Q3d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QmZ QgU.
Import QcY QG8 Qmq QiR QjH QaT Qag Qac QaB.

Import Qa4.
Import Qbf QbO Qcm Qah Qbo Qno QbK Qkd.
Definition activation_opcode (op:N):=existsb (N.eqb op)[240;241;242;244;245;250].
Definition throws_directly(p:prog 64):=match p with Raise _ _=>true|_=>false end.
Definition launch_route_ok n:=let op:=N.of_nat n in match dispatch_route(n2w op)dispatcher with
|Some(_,Some p)=>activation_opcode op || (keeps_key(strlit "cur_cont")leaves_active p &&checked_writes p)
|_=>false end.
Example reflected_launch_routes:forallb launch_route_ok opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma dispatch_launch_leaf {F}(s:state 64 F) op:op<256 ->has_word s(strlit "op")(n2w op) ->
exists n p,dispatch_route(n2w op)dispatcher=Some(n,Some p) /\evaluate(dispatcher,s)=evaluate(p,s) /\
(activation_opcode op=true \/keeps_key(strlit "cur_cont")leaves_active p=true /\checked_writes p=true).
Proof.
intros Bound Local;assert(In:List.In(N.to_nat op)opcode_bytes) by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _)) reflected_launch_routes _ In) as Q;unfold launch_route_ok in Q;rewrite N2Nat.id in Q.
destruct(dispatch_route(n2w op)dispatcher) as [[n [p|]]|] eqn:Route;try discriminate Q.
destruct(dispatch_route_sound _ _ _ Route s Local) as (_ & Eq & _).
exists n,p;split;[reflexivity|split;[exact Eq|]];apply orb_true_iff in Q;destruct Q as [A|B];[left;exact A|right;apply andb_true_iff;exact B].
Qed.


Definition ordinary_launch_footprint {F}(start s:state 64 F) p:=forall root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
launch_chain start s root rec stack ->launch_cells root stack(table_writes_separate p s).
End Q3d.

Module QaaH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.


Example dispatch_declaration:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)).
Proof. vm_compute;reflexivity. Qed.
End QaaH.

Module QFu.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbO QJ QU.
Open Scope N_scope.
Theorem reached_dispatch_route {F} op p n leaf root (start s:state 64 F):
dispatch_route op p=Some(n,Some leaf) ->has_word s(strlit "op")op ->
reached root start p s ->reached root start leaf s.
Proof.
revert n;induction p;intros n R Word At;cbn [dispatch_route] in R;try discriminate R.
- destruct(call_return p1 p2);[injection R as _ <-;exact At|].
destruct(dispatch_route op p1) as [[k [q|]]|] eqn:A;try discriminate R.
+ injection R as _ <-;eapply IHp1;[reflexivity|exact Word|eapply reached_child;[exact At|constructor]].
+ destruct(dispatch_route op p2) as [[j [q|]]|] eqn:B;try discriminate R.
injection R as _ <-;eapply IHp2;[reflexivity|exact Word|].
eapply reached_child;[exact At|apply seq_right_run;exact(proj1(dispatch_route_sound _ _ _ A s Word))].
- destruct(dispatch_guard op e) as [b|] eqn:G;[|discriminate R].
pose proof(dispatch_guard_sound _ _ _ _ Word G) as V.
pose proof(branch_run e p1 p2 s _ V) as Branch.
destruct b;cbn in Branch;match type of R with context [dispatch_route op ?body] =>
destruct(dispatch_route op body) as [[j [q|]]|] eqn:A;try discriminate R;
injection R as _ <-;first [eapply IHp1;[reflexivity|exact Word|]|eapply IHp2;[reflexivity|exact Word|]];
eapply reached_child;[exact At|exact Branch] end.
- injection R as _ <-;exact At.
- injection R as _ <-;exact At.
Qed.
End QFu.

Module QbC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Definition launch_flow r:=match r with None=>True|_=>finish_or_error r end.
End QbC.

Module QyL.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Definition invocation_launch {F}(start:state 64 F) site f args:=forall s p ls rt r t,
reached QG.entry_call start site s ->live_launch_chain start s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
finish_or_error r ->live_launch_chain start t.


Definition local_destination(dst:option(varkind*varname)):=match dst with Some(Global,_)=>false|_=>true end.
End QyL.

Module Qbt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag Qa4 QbC QyL.
Open Scope N_scope.
Local Opaque evaluate.
Section preservation.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable invariant:state 64 F->Prop.
Hypothesis same:forall s t,memory_globals t=memory_globals s ->invariant s ->invariant t.
Definition preserves_phrase (p:prog 64):=forall s r t,reached root start p s ->
invariant s ->evaluate(p,s)=(r,t) ->launch_flow r ->invariant t.
Lemma preserves_seq a b:preserves_phrase a ->preserves_phrase b ->preserves_phrase (Seq a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Left:reached root start a s) by(eapply reached_child;[exact At|constructor]).
destruct(evaluate(a,s)) as [[x|] u] eqn:L in E.
- injection E as <- <-;exact(A _ _ _ Left Live L Flow).
- exact(B _ _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ L)) (A _ _ _ Left Live L I) E Flow).
Qed.
Lemma preserves_if e a b:preserves_phrase a ->preserves_phrase b ->preserves_phrase (If e a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| | ]|] eqn:V in E;try solve[injection E as <- <-;contradiction].
pose proof(branch_run e a b s w V) as Path;destruct(negb _) in E,Path;
first[exact(A _ _ _ (reached_child _ _ _ _ _ _ At Path) Live E Flow)|exact(B _ _ _ (reached_child _ _ _ _ _ _ At Path) Live E Flow)].
Qed.
Lemma preserves_decl x sh e p:preserves_phrase p ->preserves_phrase (Dec x sh e p).
Proof.
intros P s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:V in E;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Shape in E;[apply bool_decide_spec in Shape|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st) in E end;destruct(evaluate(p,en)) as [o u] eqn:Run in E;injection E as <- <-.
assert(Child:reached root start p en) by(eapply reached_child;[exact At|eapply dec_run;eassumption]).
pose proof(P _ _ _ Child (same s en eq_refl Live) Run Flow) as L.
match goal with |-invariant ?z=>exact(same u z eq_refl L) end.
Qed.
Definition preserves_invocation site f args:=forall s p ls rt r t,
reached root start site s ->invariant s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
finish_or_error r ->invariant t.
Lemma preserves_bound_call x sh f args p:
preserves_invocation (DecCall x sh f args p) f args ->preserves_phrase p ->preserves_phrase (DecCall x sh f args p).
Proof.
intros Fn Tail s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction];apply andb_true_iff in Sh as (S & T);apply bool_decide_spec in S,T.
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st) in E end;destruct(evaluate(p,en)) as [o z] eqn:P in E;injection E as <- <-.
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before.
assert(AtP:reached root start p en) by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(Tail _ _ _ AtP (same u en eq_refl Before) P Flow) as Last.
match goal with |-invariant ?res=>exact(same z res eq_refl Last) end.
- injection E as <- <-;match goal with |-invariant ?z=>exact(same u z eq_refl (Fn _ _ _ _ _ _ At Live Enter B Flow)) end.
Qed.
Lemma preserves_plain_call dst f args:local_destination dst=true ->
preserves_invocation (panLang.Call(Some(dst,None))f args)f args ->preserves_phrase (panLang.Call(Some(dst,None))f args).
Proof.
intros Local Fn s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before.
destruct dst as [[[|] key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;
match goal with |-invariant ?z=>exact(same u z eq_refl Before) end.
- injection E as <- <-;match goal with |-invariant ?z=>exact(same u z eq_refl (Fn _ _ _ _ _ _ At Live Enter B Flow)) end.
Qed.

End preservation.
End Qbt.

Module QPx.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QhH.
Theorem charge_placed_chain {F} (s t:state 64 F) ev rec tail amount ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n amount=chain_weight s ((ev,rec)::tail).
Proof.
intros M (Ev & Cur & Ch) Place Amt Run;destruct(placed_basic _ _ _ Place) as (Room & Sep).
destruct(charge_gas_frame s t ev ret Ev Run) as (G & Writes).
assert(Outside:forall a,outside_live_frame ev a ->memory t a=memory s a).
{ intros a H;apply Writes;apply(separated_live_slot ev a _ H Room);lia. }
assert(Eff:inside_frame_effect s t ev) by(split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|exact Outside]]).
destruct(active_chain_effect s t ev rec tail Ch Sep Eff) as (Next & Same).
destruct(gas_cell s ev 64) as [before] eqn:R.
assert(Dom:memaddrs s(ev+n2w 64)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(charge_gas_debit s t ev before amount ret Ev Amt (frame_slot_read _ ev 64 before Ev Dom R) Run) as (after & New & Debit).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact Next]]|].
change(frame_weight t (ev,rec)+chain_weight t tail+w2n amount=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Same;unfold frame_weight,runnable_bit,cell_nat;cbn [fst snd];unfold gas_cell in *.
rewrite(Outside _ (proj1 Sep 32 ltac:(cbv [record_offsets List.In];tauto))),New,R.
assert(Keep:forall i,i<280 ->i<>64 ->i<>184 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i Bound N64 N184;apply Writes;intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite(Keep 104 ltac:(lia) ltac:(lia) ltac:(lia)),(Keep 192 ltac:(lia) ltac:(lia) ltac:(lia));lia.
Qed.
Import Qag Qce.
Lemma store_no_exception {F} a e (s t:state 64 F) tag err:
evaluate(Store a e,s)<>(Some(Exception tag err),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x
| |-context[if ?b then _ else _]=>destruct b end;discriminate.
Qed.
Lemma charge_exception_unchanged {F} (s t:state 64 F) tag err:
code s=guest_table -> evaluate(function_body guestFn_charge_gas,s)=(Some(Exception tag err),t) ->
memory_globals t=memory_globals s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [function_body guestFn_charge_gas body evaluate_body] in E.
destruct(eval s _) as [v|] eqn:V in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st) in E;destruct(evaluate(p,entry)) as [o u] eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry)) as [[res|] v1] eqn:Guard in Run;
[injection Run as -> <-;exact(read_only_sound _ no_reads_sound guard eq_refl entry v1 _ C Guard)|] end.
exfalso;do 2 (rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>let v2:=fresh "next" in destruct(evaluate(Store a e,st)) as [[res|] v2] eqn:Put in Run;
[injection Run as -> <-;exact(store_no_exception a e st _ _ _ Put)|clear Put] end).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
Qed.
End QPx.

Module Qary.
Import asm.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QZ.
Import QhH.
Import QPx QaC QaI Qag Qaq QhC QbM.
Lemma mapped_scalar_store {F} a e (s:state 64 F) p w:
eval s a=Some(ValWord p) ->eval s e=Some(ValWord w) ->memaddrs s p ->exists t,evaluate(Store a e,s)=(None,t).
Proof.
intros Addr V D;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Addr,V;cbn [ValWord flatten mem_stores];unfold mem_store.
destruct(classical_dec _) as [In|Out];[eexists;reflexivity|contradiction].
Qed.
Theorem placed_charge_outcome {F} (s t:state 64 F) ev amount r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(r,t) ->(exists v,r=Some(panSem.Return v)) \/ (exists tag err,r=Some(Exception tag err)) \/ memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Amt E;assert(D:forall i,List.In i [64;184] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access _ _ _ M Frame);destruct I as [<-|[<-|[]]];vm_compute;congruence. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (D _ (or_introl eq_refl)) R) as Read.
rewrite evaluate_eqn in E;cbn [function_body guestFn_charge_gas body evaluate_body] in E;change(eval s (gas_load(strlit "ev")64)=Some(ValWord reg)) in Read;unfold gas_load,gas_addr in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord reg))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in E;rewrite(evaluate_eqn(Seq x y)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
assert(Bal:has_word entry(strlit "gl") reg) by reflexivity.
assert(Cost:has_word entry(strlit "amount") amount) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amt).
rewrite Bal,Cost in E;cbn [ValWord] in E.
destruct(word_cmp Lower reg amount).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite(evaluate_eqn(Raise _ _)) in E;cbn [evaluate_body eval] in E.
destruct(FLOOKUP _ _) in E;[destruct(_ && _)%bool in E|];injection E as <- <-;eauto.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Diff:eval entry(Op Sub [Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(reg-amount)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
destruct(mapped_scalar_store _ _ entry _ _ (gas_address_eval entry _ ev 64 Ev) Diff (D _ (or_introl eq_refl))) as (u & Put).
unfold gas_addr in Put;rewrite Put in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(store_keeps_bindings _ _ _ _ Put) as (Loc & Glob).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Glob;exact Ev).
assert(Au:has_word u(strlit "amount")amount) by(unfold has_word;rewrite Loc;exact Cost).
assert(Du:memaddrs u(ev+n2w 184)%w) by(rewrite(proj1(evaluate_invariants _ _ _ _ Put));apply D;cbn;auto).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 64 Ev) Diff Put) as (_ & _ & Other).
assert(Pu:gas_cell u ev 184=panSem.Word spent) by(unfold gas_cell;rewrite Other by frame_offsets;exact P).
pose proof(sum_of_loads u _ _ _ _ (frame_slot_read u ev 184 spent Eu Du Pu) (Au:eval u(Var Local(strlit "amount"))=Some(ValWord amount))) as Sum.
destruct(mapped_scalar_store _ _ u _ _ (gas_address_eval u _ ev 184 Eu) Sum Du) as (v & Add).
unfold QhI.frame_slot,gas_load,gas_addr in Add;rewrite Add in E;cbn iota in E;rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;lazymatch type of E with context[if ?b then _ else _]=>assert(B:b=true) by reflexivity;rewrite B in E end;injection E as <- _;eauto.
Qed.
Import QpW.
Theorem every_placed_charge {F} (s t:state 64 F) ev rec tail amount r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(r,t) ->
current_chain t ev rec tail /\
chain_weight t ((ev,rec)::tail)+(match r with Some(panSem.Return _)=>w2n amount|_=>0 end)=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Amt Run.
destruct(placed_charge_outcome s t ev amount r M (proj1 Place) (proj1 Ch) Amt Run) as [(v & ->)|[(tag & err & ->)|Same]].
- exact(charge_placed_chain s t ev rec tail amount v M Ch Place Amt Run).
- pose proof(charge_exception_unchanged _ _ _ _ (proj1 M) Run) as Same.
destruct(same_memory_chain _ _ _ _ _ Same Ch) as (Ct & Eq);split;[exact Ct|lia].
- destruct r as [res|];[destruct res|];try solve[destruct(same_memory_chain _ _ _ _ _ Same Ch) as (Ct & Eq);split;[exact Ct|lia]].
exact(charge_placed_chain s t ev rec tail amount _ M Ch Place Amt Run).
Qed.
End Qary.

Module Qae7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Definition stable_phrase(p:prog 64):=keeps_key(strlit "cur_cont")leaves_active p &&checked_writes p.
Definition stable_site {F}(start:state 64 F)(p:prog 64):=forall s,reached QG.entry_call start p s ->live_launch_chain start s ->
throws_directly p=false ->ordinary_launch_footprint start s p.


Definition stable_call_site {F}(start:state 64 F) site f args:=forall s p ls rt,reached QG.entry_call start site s ->
live_launch_chain start s ->QJ.entry_call s f args p ls rt ->throws_directly p=false ->ordinary_launch_footprint start(set_locals ls(dec_clock s))p.
End Qae7.

Module Qae8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Inductive launch_plan:=Unsupported | Both (left right:launch_plan) | ProtectPhrase (p:prog 64)
| ProtectCallee (site:prog 64)(f:mlstring)(args:list(exp 64)) | EnterCallee (site:prog 64)(f:mlstring)(args:list(exp 64)).
Definition plan_invocation site f args:=if leaves_active f then ProtectCallee site f args else EnterCallee site f args.
Fixpoint analyze_launch(p:prog 64):launch_plan:=
if stable_phrase p then ProtectPhrase p else match p with
| Seq a b|If _ a b=>Both(analyze_launch a)(analyze_launch b)
| Dec _ _ _ b=>analyze_launch b
| DecCall _ _ f args b=>Both(plan_invocation p f args)(analyze_launch b)
| panLang.Call(Some(dst,None))f args=>if local_destination dst then plan_invocation p f args else Unsupported
| _=>Unsupported end.
Fixpoint launch_requirements {F}(start:state 64 F)(plan:launch_plan):Prop:=match plan with
| Unsupported=>False|Both l r=>launch_requirements start l /\launch_requirements start r
| ProtectPhrase p=>stable_site start p|ProtectCallee site f args=>stable_call_site start site f args
| EnterCallee site f args=>calls_here site f args ->invocation_launch start site f args end.




Fixpoint permitted_launch (allows:mlstring->bool)(plan:launch_plan):bool:=match plan with
| Unsupported=>false|Both l r=>permitted_launch allows l &&permitted_launch allows r
| ProtectPhrase _|ProtectCallee _ _ _=>true|EnterCallee _ f _=>allows f end.
End Qae8.

Module Qafm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Fixpoint spatial_launch_sites {F}(start:state 64 F)(p:launch_plan):Prop:=match p with
|Both l r=>spatial_launch_sites start l /\spatial_launch_sites start r
|ProtectPhrase q=>stable_site start q|ProtectCallee site f args=>stable_call_site start site f args
| _=>True end.
End Qafm.

Module QPg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.
Definition activation_name op:=match op:N with
|240=>strlit "op_create"|241=>strlit "op_call"|242=>strlit "op_callcode"
|244=>strlit "op_delegatecall"|245=>strlit "op_create2"|_=>strlit "op_staticcall" end.
Definition handler_leaf (f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
End QPg.

Module Qjf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Definition generic_decls:=[guestFn_generic_call;guestFn_generic_create].
Definition handler_decls:=[guestFn_op_create;guestFn_op_call;guestFn_op_callcode;guestFn_op_delegatecall;guestFn_op_create2;guestFn_op_staticcall].


Definition fn_params(d:decl 64):=match d with Function fd=>params fd|_=>[] end.


Definition opcode_decl(op:N):decl 64:=match op with
|240=>guestFn_op_create|241=>guestFn_op_call|242=>guestFn_op_callcode|244=>guestFn_op_delegatecall|245=>guestFn_op_create2|_=>guestFn_op_staticcall end.
Lemma opcode_installed op:activation_opcode op=true ->List.In(opcode_decl op)handler_decls /\
FLOOKUP guest_table(activation_name op)=Some([],(function_body(opcode_decl op),One)).
Proof.
unfold activation_opcode;rewrite existsb_exists;intros(x & In & Eq);apply N.eqb_eq in Eq;subst op.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
all:split;[unfold opcode_decl,handler_decls;cbn [List.In];tauto|vm_compute;reflexivity].
Qed.
Local Opaque guest_table guestAst opcode_decl generic_decls handler_decls.
End Qjf.

Module QBU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QPx QnW.
Definition evm_quiet {F}(p:prog 64):=forall(s t:state 64 F) v,code s=guest_table ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")v),t).
Definition quiet_environment {F}(allow:mlstring->bool):=forall f vs p ls rt,allow f=true ->
lookup_code (a:=64) guest_table f vs=Some(p,(ls,rt)) ->@evm_quiet F p.
Fixpoint check_quiet (allow:mlstring->bool)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>check_quiet allow a &&check_quiet allow b|Dec _ _ _ k=>check_quiet allow k
| DecCall _ _ f _ k=>allow f &&check_quiet allow k
| panLang.Call(Some(_,Some(tag,(_,h)))) _ _=>bool_decide(tag=strlit "EvmErr") &&check_quiet allow h
| panLang.Call(Some(_,None)) f _=>allow f
| panLang.Store _ _|Assign _ _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Local Opaque evaluate guest_table.
Theorem check_quiet_sound {F} allow (env: @quiet_environment F allow) p:check_quiet allow p=true ->@evm_quiet F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [check_quiet];intro Q;try discriminate Q;intros st t val Cs E.
all:try solve[lazymatch type of E with evaluate(?q,_)=_=>exact(QnW.no_throw_checked q eq_refl st t _ val E) end|exact(store_no_exception _ _ st t _ val E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [v|];[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;match type of B with evaluate(_,?en)=_=>exact(IH p Q en _ _ Cs B) end.
- apply andb_true_iff in Q as(A & B);destruct(evaluate(p1,st)) as [[x|] u] eqn:R;[injection E as -> _;exact(IH p1 A _ _ _ Cs R)|exact(IH p2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) E)].
- apply andb_true_iff in Q as(A & B);destruct(eval st e) as [[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IH p1 A _ _ _ Cs E)|exact(IH p2 B _ _ _ Cs E)].
- destruct o as [[dst h]|];[|discriminate Q];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E].
rewrite Cs in E;destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[x|] u] eqn:R;[destruct x as [| | | |ret|tag exn|evt]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct dst as [[vk k]|];[destruct(is_valid_value _ _ _ _) in E|];discriminate E.
+ destruct h as [[label [key handler]]|].
* apply andb_true_iff in Q as(Tag & H);apply bool_decide_spec in Tag;subst label.
destruct(bool_decide _) eqn:Match in E;[|injection E as Eq _ _;subst tag;discriminate Match].
destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
match type of E with evaluate(_,?en)=_=>exact(IH handler H en _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) E) end.
* injection E as -> -> _;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ Q L en _ _ Cs R) end.
- apply andb_true_iff in Q as(A & K);destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite Cs in E.
destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[x|] u] eqn:R;[destruct x as [| | | |ret|tag exn|evt]|];try discriminate E.
+ destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(p,_)) as [r z] eqn:B;injection E as -> _;match type of B with evaluate(_,?en)=_=>exact(IH p K en _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) B) end.
+ injection E as -> -> _;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ A L en _ _ Cs R) end.
Qed.
End QBU.

Module QafT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QPx QnW.
Import QBU.
Definition current_key:=strlit "cur_cont".
End QafT.

Module QbK5.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY.
Lemma merge_call_cut {F} tail (s t:state 64 F) child ret :
code s=guest_table -> has_word s (strlit "child") child ->
evaluate(Seq child_merge_call tail,s)=(Some(panSem.Return ret),t) ->
exists (start last u:state 64 F) value,
evaluate(function_body guestFn_incorporate_child_on_error,start)=(Some(panSem.Return value),last) /\
globals start=globals s /\ memory start=memory s /\ has_word start (strlit "child") child /\
globals u=globals last /\ memory u=memory last /\ locals u=locals s /\
evaluate(tail,u)=(Some(panSem.Return ret),t) /\evaluate(child_merge_call,s)=(None,u).
Proof.
intros Code Child E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn child_merge_call) in E.
cbn [child_merge_call evaluate_body extra.OPT_MMAP eval] in E;rewrite Child in E.
assert (Fn:FLOOKUP guest_table (strlit "incorporate_child_on_error")=
Some ([(strlit "child",One)],(function_body guestFn_incorporate_child_on_error,One))) by (vm_compute;reflexivity).
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite Code,Fn in E.
destruct (_ && _)%bool eqn:Shape in E;[|discriminate E].
destruct (clock s=?0) eqn:Tick in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate (function_body guestFn_incorporate_child_on_error,_)) as [[r|] last] eqn:Body;try discriminate E.
destruct r;try discriminate E;destruct (negb _) eqn:Valid in E;[discriminate E|].
lazymatch type of Body with evaluate(_,?st)=_=>exists st,last,(set_locals (locals s) last),v end.
split;[exact Body|];repeat split;try exact E;try reflexivity.
rewrite evaluate_eqn;cbn [child_merge_call evaluate_body extra.OPT_MMAP eval];rewrite Child;cbn [option.OPTION_BIND Basics.compose];unfold lookup_code;rewrite Code,Fn,Shape,Tick,fix_clock_evaluate,Body,Valid;reflexivity.
Qed.
End QbK5.

Module QcLU.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QJ QhI.
Lemma repay_stores_cut {F} tail (s t:state 64 F) ev reg reservoir spill rep ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
has_word s repay_key rep -> eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord reservoir) -> eval s (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_stores tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\
memory u (ev+n2w 64)%w=panSem.Word(reg+rep)%w /\
memory u (ev+n2w 72)%w=panSem.Word(reservoir-rep)%w /\
memory u (ev+n2w 192)%w=panSem.Word(spill-rep)%w /\reached(repay_stores tail)s tail u /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev Rep R B S Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Credit & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Debit & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Clear & End).
assert (K:eval s repay_value=Some(ValWord rep)) by exact Rep.
pose proof (sum_of_loads s _ _ _ _ R K) as A.
pose proof (gas_address_eval s _ ev 64 Ev) as P.
destruct (stored_word _ _ _ _ _ _ P A Credit) as (_ & C & First).
destruct (store_keeps_bindings _ _ _ _ Credit) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
assert (Ku:eval u repay_value=Some(ValWord rep)) by (change (FLOOKUP (locals u) repay_key=Some(ValWord rep));rewrite Lu;exact Rep).
assert (Bu:eval u (frame_slot 72)=Some(ValWord reservoir)) by
(eapply other_slot_load;[exact Ev|exact P|exact B|exact Credit|frame_offsets|eauto]).
assert (Su:eval u (frame_slot 192)=Some(ValWord spill)) by
(eapply other_slot_load;[exact Ev|exact P|exact S|exact Credit|frame_offsets|eauto]).
assert (D:eval u (Op Sub [frame_slot 72;repay_value])=Some(ValWord(reservoir-rep)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Bu,Ku;reflexivity).
pose proof (gas_address_eval u _ ev 72 Eu) as Q.
destruct (stored_word _ _ _ _ _ _ Q D Debit) as (_ & B' & Other).
destruct (store_keeps_bindings _ _ _ _ Debit) as (Lv & Gv).
assert (Ev':FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Kv:eval v repay_value=Some(ValWord rep)) by (change (FLOOKUP (locals v) repay_key=Some(ValWord rep));rewrite Lv;exact Ku).
assert (Sv:eval v (frame_slot 192)=Some(ValWord spill)) by
(eapply other_slot_load;[exact Eu|exact Q|exact Su|exact Debit|frame_offsets|eauto]).
assert (D':eval v (Op Sub [frame_slot 192;repay_value])=Some(ValWord(spill-rep)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Sv,Kv;reflexivity).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 192 Ev') D' Clear) as (_ & S' & Other').
exists z;split;[exact End|];split;[rewrite Other',Other by frame_offsets;exact C|].
split;[rewrite Other' by frame_offsets;exact B'|split;[exact S'|]].
split;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Credit)]|exact(seq_right_run _ _ _ _ Debit)]|exact(seq_right_run _ _ _ _ Clear)]|].
intros a Out;rewrite Other',Other,First;[reflexivity|apply Out;cbn;auto|apply Out;cbn;auto|apply Out;cbn;auto].
Qed.
End QcLU.

Module QbK6.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI QhV.
Import QcLU QJ Qaa.
Theorem repayment_execution_cut {F} tail (s t:state 64 F) ev reg reservoir spill ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord reservoir) -> eval s (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_region tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) regular' reservoir' spill',
evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t /\ code u=code t /\
memory u (ev+n2w 64)%w=panSem.Word regular' /\
memory u (ev+n2w 72)%w=panSem.Word reservoir' /\
memory u (ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min (w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir /\
w2n regular'+w2n spill'<=w2n reg+w2n spill /\reached(repay_region tail)s tail u /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (x & last & Init & Body & ->).
change (eval s (frame_slot 72)=Some x) in Init;rewrite B in Init;injection Init as <-.
set (entry:=set_var repay_key (ValWord reservoir) s) in *.
assert (Rep:has_word entry repay_key reservoir) by
(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Cond:eval entry (Cmp Lower (frame_slot 192) repay_value)=
Some(ValWord(if w2n spill <? w2n reservoir then n2w 1 else n2w 0))).
{ assert (Sp:eval entry (frame_slot 192)=Some(ValWord spill)) by exact S.
cbn [eval];rewrite Sp;change (eval entry repay_value) with (FLOOKUP (locals entry) repay_key);rewrite Rep.
cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If (Cmp Lower (frame_slot 192) repay_value) (Assign Local repay_key (frame_slot 192)) panLang.Skip).
assert(At:reached(repay_region tail)s (Seq test (repay_stores tail)) entry) by(eapply reached_child;[apply reached_root|apply dec_run with (val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite Cond in Body.
match goal with |- ?conclusion=>assert (Post:forall (st:state 64 F) v,
FLOOKUP (globals st) (strlit "ev")=Some(ValWord ev) ->
has_word st repay_key v -> w2n v=N.min (w2n reservoir) (w2n spill) ->
eval st (frame_slot 64)=Some(ValWord reg) -> eval st (frame_slot 72)=Some(ValWord reservoir) ->
eval st (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_stores tail,st)=(Some(panSem.Return ret),last) -> evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion) end.
{ intros st v G K Min R' B' S' E Test Same.
destruct (repay_stores_cut _ _ _ _ _ _ _ _ _ G K R' B' S' E) as (u & Tail & C & D & Z & Cut & Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(repay_region tail)s tail u) by(eapply reached_trans;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a) by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(word_add_no_gain reg v).
all:try rewrite !word_sub_w2n by (apply WORD_LS;lia);lia. }
destruct (w2n spill <? w2n reservoir) eqn:L in Body.
- apply N.ltb_lt in L;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite (evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Sp:eval entry (frame_slot 192)=Some(ValWord spill)) by exact S;rewrite Sp in Body.
destruct (is_valid_value _ _ _ _) eqn:Valid in Body;[|discriminate Body].
eapply (Post (set_var repay_key (ValWord spill) entry) spill);try eassumption;try lia.
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold test;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _) L).
change(evaluate(Assign Local repay_key (frame_slot 192),entry)=(None,set_var repay_key (ValWord spill) entry));rewrite evaluate_eqn;cbn [evaluate_body];rewrite Sp,Valid;reflexivity.
+ reflexivity.
- apply N.ltb_ge in L;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;eapply (Post entry reservoir);try eassumption;try lia.
+ unfold test;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Cond;rewrite (proj2(N.ltb_ge _ _) L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ reflexivity.
Qed.
End QbK6.

Module QFe.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY.

Import Qc7 QbD QhV QaC.
Import QbK5 QbK6 QJ Qaa.
Definition outside_refund (parent a:word 64):=forall i,List.In i [64;72;184;192] ->a<>(parent+n2w i)%w.
Theorem success_merge_cut {F} (s t:state 64 F) parent child ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
has_word s(strlit "child")child ->separate_child parent child ->
(forall i,List.In i merge_offsets ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i [64;72;192] ->memaddrs s(parent+n2w i)%w) ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),evaluate(after_repayment,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=guest_table /\
spendable u parent<=spendable s parent+spendable s child /\
reached(function_body guestFn_incorporate_child_on_success)s after_repayment u /\
(forall a,outside_refund parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Code) as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dt.
rewrite success_merge_site in Run;destruct(merge_call_cut _ _ _ _ _ Code Child Run) as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent)) by(rewrite Gen;exact Ev).
destruct(child_return_cells _ _ _ _ _ G Kid Sep Merge) as(Gl & Merged & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent)) by(rewrite Gmid,Gl;exact G).
assert(KidMid:has_word mid(strlit "child")child) by(unfold has_word;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto)) as(pr & cr & P & Ch & Reg);destruct(Merged 72 ltac:(cbn;auto)) as(pb & cb & _ & _ & Bank).
destruct(return_after_store _ _ _ _ _ _ Tail) as(w & Add & Repay).
destruct(merge_slot_effect _ _ _ _ 192 Parent KidMid Add) as(ps & cs & PS & CS & Debt & Other).
destruct(store_keeps_bindings _ _ _ _ Add) as(_ & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent)) by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s) by(rewrite <-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(repayment_execution_cut after_repayment w t parent (pr+cr)%w (pb+cb)%w (ps+cs)%w ret Ew)
as(u & last & rr & rb & rs & R & Mem & Cu & Rr & _ & Rs & _ & _ & Credit & Reach & Prefix).
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold gas_cell in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[congruence|]]].
split;[|split].
+ unfold spendable,cell_nat,gas_cell;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(word_add_no_gain pr cr);pose proof(word_add_no_gain ps cs);lia.
+ rewrite success_merge_site;eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+ intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
* apply Dist;cbn;auto.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End QFe.

Module QIO.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qcm.
Import Qw0 QjD Ql5 QlD Qbo QbK Qno QJ Qau.
Import QcX Qnz.
Import Qac.
Lemma decl_result_reached_frame {F} root (start:state 64 F) key sh e q (s t:state 64 F) r:
r<>Error ->reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\state_frame t=state_frame u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma seq_assignment_result {F} where_ key e q (s t:state 64 F) r:
r<>Error -> evaluate(Seq(Assign where_ key e)q,s)=(Some r,t) ->
exists u,evaluate(Assign where_ key e,s)=(None,u) /\ evaluate(q,u)=(Some r,t).
Proof.
intros OK E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign where_ key e,s))as[[v|]u]eqn:A in E;[|eauto].
injection E as -> <-;rewrite evaluate_eqn in A;cbn[evaluate_body]in A;
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];congruence.
Qed.
Definition switch_parent {F}(s:state 64 F)(parent previous:word 64):=set_global(strlit "cur_cont")(ValWord previous)(set_global(strlit "ev")(ValWord parent)s).
Theorem message_parent_switch {F} (s t:state 64 F) child rec parent previous kind msg result :
result<>Error ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
exists (u last:state 64 F),reached finish_body s finish_dispatch u /\FLOOKUP (globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous) /\
has_word u (strlit "child") child /\ has_word u (strlit "kind") kind /\
has_word u (strlit "msg") msg /\ state_frame u=state_frame(switch_parent s parent previous) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame t /\
code u=code s /\ memaddrs u=memaddrs s /\
(forall flag,gas_cell s rec 64=panSem.Word flag -> has_word u (strlit "new_account_charged") flag).
Proof.
intros OK Rec Child (Parent & Prev & Kind & Msg) NotCreate E.
pose proof(reached_root finish_body s) as Path.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ ok site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path OK. restore_binding rec Body' 16 Kind Path OK. restore_binding rec Body' 40 Msg Path OK.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
assert (Skip:eval entry (Cmp Equal (Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite K;cbn [ValWord word_cmp];unfold bool_decide;destruct (decide _);congruence || reflexivity. }
assert(Pre:evaluate(creation_finish_prefix,entry)=(None,entry)).
{ unfold creation_finish_prefix;cbn[drop_declarations function_body guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with creation_finish_prefix in Body';
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run creation_finish_prefix rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_assignment_result _ _ _ rest entry _ _ OK After) as (u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit (seq_right_run _ _ _ _ SetEv)) as V1 end.
rewrite evaluate_eqn in SetEv;cbn [evaluate_body eval] in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _) in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(seq_assignment_result _ _ _ rest ps _ _ OK Next) as (d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1 (seq_right_run _ _ _ _ SetRec)) as V2 end.
rewrite evaluate_eqn in SetRec;cbn [evaluate_body] in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e) as [v|] eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(record_value _ rec 8 previous v Re Prev Read) as ->.
destruct(is_valid_value _ _ _ _) in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold has_word;cbn [set_kvar set_global set_globals locals];unfold entry;cbn [set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite (Refund flag W);reflexivity.
Qed.
End QIO.

Module QV4.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qcm.
Import Qw0 QjD Ql5 QlD Qbo QbK Qno QJ Qau.
Import QcX Qnz.
Import QIO Qac.
Lemma decl_return_reached_mem {F} root (start:state 64 F) key sh e q (s t:state 64 F) v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\memory t=memory u.
Proof.
intros At E;destruct(decl_return_memory _ _ _ _ _ _ _ E) as(x & u & X & B & End).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite X in E;destruct(bool_decide _) eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
End QV4.

Module Qux.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qc7.
Import Qnz QbCv QbK.

Import Qrh QJ Qaa Qbo.




Lemma false_branch_reached {F} root(start s:state 64 F) g p q:
reached root start(If g p q)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start q s.
Proof. intros Site Test;exact(reached_child _ _ _ _ _ _ Site (branch_run g p q s _ Test)). Qed.
Lemma success_call_entered {F} root(start s t:state 64 F) child r:code s=guest_table ->has_word s(strlit "child")child ->
reached root start incorporate_success_call s ->evaluate(incorporate_success_call,s)=(r,t) ->completed r ->
reached root start(function_body guestFn_incorporate_child_on_success)(success_entry s child).
Proof.
intros C Ch At Run Done.
assert(Tick:clock s<>0).
{ intro Z;rewrite evaluate_eqn in Run;cbn [incorporate_success_call evaluate_body] in Run.
destruct(extra.OPT_MMAP _ _) in Run;[destruct(lookup_code _ _ _) as [[pc [ls rt]]|] in Run|];
try(rewrite Z in Run);injection Run as <- <-;destruct Done as [H|[v H]];discriminate H. }
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One))) by(vm_compute;reflexivity).
eapply reached_child;[exact At|eapply(called_run _ _ _ _ _ _ One);exists [ValWord child];split;[cbn [extra.OPT_MMAP eval];rewrite Ch;reflexivity|split;[unfold lookup_code;rewrite C,Fn;destruct(_ && _)%bool eqn:Ok;[reflexivity|exfalso;rewrite evaluate_eqn in Run;cbn [incorporate_success_call evaluate_body extra.OPT_MMAP eval] in Run;rewrite Ch in Run;cbn [option.OPTION_BIND Basics.compose] in Run;unfold lookup_code in Run;rewrite C,Fn,Ok in Run;injection Run as <- <-;destruct Done as[Bad|[v Bad]];discriminate Bad]|exact Tick]]].
Qed.
End Qux.

Module QEY.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qc7.
Import Qnz QbCv QbK.

Import Qrh QJ Qaa Qbo.
Import Qcm Qah Qb5 QjJ Qbz.
Definition dispatch_before_release:=match finish_dispatch with Seq p _=>p|_=>panLang.Skip end.
Example dispatch_before_release_check:keeps_key(strlit "ev")leaves_active dispatch_before_release=true.
Proof. vm_compute;reflexivity. Qed.
End QEY.

Module QAJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.

Import Q7R QA2 Q8A Qwd.
Import QpW.
Definition unary_statement (f:mlstring)(arg:exp 64):prog 64:=panLang.Call(Some(None,None)) f [arg].
Definition unary_entry {F}(s:state 64 F) param (w:word 64):=set_locals(FEMPTY |+ (param,ValWord w))(dec_clock s).
Lemma unary_return {F}(s t:state 64 F)f name arg w body:
FLOOKUP(code s) f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(None,t) ->
exists ret last,evaluate(body,unary_entry s name w)=(Some(panSem.Return ret),last) /\t=set_locals(locals s)last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn [unary_statement evaluate_body extra.OPT_MMAP] in E;rewrite A in E;cbn [option.OPTION_BIND Basics.compose] in E.
unfold lookup_code in E;rewrite Fn in E;destruct (_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] last] eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as <-];exists v,last;split;reflexivity.
Qed.
End QAJ.

Module QnI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.

Import Q7R QA2 Q8A Qwd.
Import QpW.
Import QAJ Ql8.
Definition refund_if_charged : prog 64:=
If (Cmp NotEqual (Var Local(strlit "new_account_charged"))(panLang.Const(n2w 0)))
(unary_statement(strlit "credit_state_gas_refund")(panLang.Const(n2w 183600))) panLang.Skip.
Definition failed_message_arm:=match finish_dispatch with
|Seq (If _ _ (Seq (If _ yes _) _)) _=>yes|_=>panLang.Skip end.
Definition failed_message_result:=match failed_message_arm with
|Seq _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition rollback_child_call:=unary_statement(strlit "rollback_child_access")(Var Local(strlit "child")).
Example failed_message_code:failed_message_arm=Seq rollback_child_call (Seq child_merge_call (Seq refund_if_charged failed_message_result)).
Proof. reflexivity. Qed.
End QnI.

Module QRr.
Import Qbo QJ Qah QnW QPx.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nonthrowing_loop_code (p:prog 64) : bool :=
match p with
|Seq a b|If _ a b=>nonthrowing_loop_code a && nonthrowing_loop_code b
|Dec _ _ _ b|While _ b=>nonthrowing_loop_code b
|Store _ _|StoreByte _ _=>true
|_=>no_throw_leaf p end.
Lemma nonthrowing_loop_sound {F} (x:prog 64*state 64 F):
nonthrowing_loop_code(fst x)=true ->forall tag err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd].
intros Q tag err t E.
assert(Desc:forall q u,child_run p st q u ->nonthrowing_loop_code q=true ->forall v,evaluate(q,u)<>(Some(Exception tag err),v)).
{ intros q u Step H;exact(IH (q,u) (child_decreases _ _ _ _ Step) H tag err). }
clear IH;destruct p;try solve[exact(no_throw_checked _ Q _ _ _ _ E)|exact(store_no_exception _ _ _ _ _ _ E)|discriminate Q].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [val|] eqn:V;[|discriminate];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as -> _;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) Q _ B).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate.
- apply Bool.andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[res|] u] eqn:L.
+ injection E as -> <-;exact(Desc _ _ (seq_left_run _ _ _) A _ L).
+ exact(Desc _ _ (seq_right_run _ _ _ _ L) B _ E).
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate.
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);[exact(Desc _ _ Step A _ E)|exact(Desc _ _ Step B _ E)].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate;destruct(negb _) eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by(intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [[res|] u] eqn:R;[destruct res|];try discriminate.
all:try solve[injection E as -> -> <-;exact(Desc _ _ (while_body_run _ _ _ _ G Nz C) Q _ R)].
all:exact(Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto)) Q _ E).
Qed.
Theorem memcpy_never_throws {F} (s t:state 64 F) tag err:
evaluate(function_body guestFn_memcpy,s)<>(Some(Exception tag err),t).
Proof. exact(nonthrowing_loop_sound (function_body guestFn_memcpy,s) eq_refl tag err t). Qed.
End QRr.

Module Qnb.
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
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition avoids_evm_error {F}(p:prog 64):=forall (s t:state 64 F) x,code s=guest_table ->
evaluate(p,s)<>(Some(Exception(strlit "EvmErr")x),t).
Lemma avoids_seq {F} p q:@avoids_evm_error F p ->@avoids_evm_error F q ->@avoids_evm_error F(Seq p q).
Proof.
intros P Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:B;[injection E as -> ->;exact(P _ _ _ C B)|exact(Q _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E)].
Qed.
Lemma avoids_dec {F} k sh e p:@avoids_evm_error F p ->@avoids_evm_error F(Dec k sh e p).
Proof. intros P s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_)) as[r u] eqn:B;injection E as -> _;exact(P (set_var k v s) _ _ C B). Qed.
Lemma avoids_branch {F} g p q:@avoids_evm_error F p ->@avoids_evm_error F q ->@avoids_evm_error F(If g p q).
Proof. intros P Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) in E;[exact(P _ _ _ C E)|exact(Q _ _ _ C E)]. Qed.
Lemma avoids_loop {F} g p:@avoids_evm_error F p ->@avoids_evm_error F(While g p).
Proof.
intros P s;remember (clock s) as fuel eqn:Z;revert s Z;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) in E;[|discriminate E].
destruct(clock s=?0) eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:B;[destruct r|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(P (dec_clock s) _ _ C B)].
all:pose proof(evaluate_clock _ _ _ _ B) as Bound;change(clock u<=clock s-1) in Bound;exact(IH (clock u) ltac:(lia) u eq_refl t x (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E).
Qed.
End Qnb.

Module Qqr.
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
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qnb.
Definition callee_avoids {F}(name:mlstring):=forall (args:list(panSem.v 64)) p ls rt,
lookup_code guest_table name args=Some(p,(ls,rt)) ->@avoids_evm_error F p.
Lemma avoids_bound {F} name k sh args tail:@callee_avoids F name ->@avoids_evm_error F tail ->
@avoids_evm_error F (DecCall k sh name args tail).
Proof.
intros Fn P s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
destruct(evaluate(tail,_)) as[o u] eqn:R in E;injection E as -> _.
exact(P (set_var k v(set_locals(locals s)z)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) R).
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
Lemma avoids_plain_call {F} name args dst:@callee_avoids F name ->@avoids_evm_error F (panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
Lemma avoids_tail_call {F} name args:@callee_avoids F name ->@avoids_evm_error F (panLang.Call None name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
all:try solve[destruct(negb _) in E;discriminate E].
injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
End Qqr.

Module Q2Y.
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
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qnb.
Lemma avoids_foreign_raise {F} tag e:tag<>strlit "EvmErr" ->@avoids_evm_error F(Raise tag e).
Proof. intros N s t v C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _),(eval s e);try discriminate E;destruct(_ && _)%bool in E;congruence. Qed.
Lemma avoids_shared_store {F} op a v:@avoids_evm_error F(ShMemStore op a v).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context [if ?b then _ else _]=>destruct b;try discriminate E end;
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
Lemma avoids_external_call {F} f a b c d:@avoids_evm_error F(panLang.ExtCall f a b c d).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;case_evals E.
repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Q2Y.

Module QjC.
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
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qnb Qqr Q2Y.
Fixpoint evm_error_free (allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>evm_error_free allow a && evm_error_free allow b
|Dec _ _ _ q|While _ q=>evm_error_free allow q
|panLang.Call None f _|panLang.Call (Some(_,None)) f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma evm_error_free_sound {F} allow: (forall f,allow f=true ->@callee_avoids F f) ->
forall p,evm_error_free allow p=true ->@avoids_evm_error F p.
Proof.
intros Env p;induction p;intro B;cbn [evm_error_free] in B.
all:try solve[intros s t err C;exact(nonthrowing_loop_sound (_,s) B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply avoids_dec;auto|apply avoids_loop;auto|apply avoids_shared_store|apply avoids_external_call].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_branch;auto].
all:try solve[apply avoids_foreign_raise;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_bound;auto].
destruct o as[[dst [[tag[key h]]|]]|];[discriminate B|apply avoids_plain_call;auto|apply avoids_tail_call;auto].
Qed.
Fixpoint evm_safe_callee (fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP guest_table name with
|Some(_, (p,_))=>evm_error_free(evm_safe_callee k)p|None=>false end end.
Lemma evm_safe_callee_sound {F} fuel name:evm_safe_callee fuel name=true ->@callee_avoids F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn [evm_safe_callee] in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP guest_table name) as[[ps[b sh]]|] eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(evm_error_free_sound _ (fun f=>IH f) b H).
Qed.
End QjC.

Module Qt9.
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
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qnb Qqr QjC Qrh Qnz Ql8 QnI QY.
Definition message_set_retdata:=match cleanup_result with Seq p _=>p|_=>panLang.Skip end.
Definition checked_cleanup_helpers:list(prog 64):=[rollback_child_call;child_merge_call;refund_if_charged;incorporate_success_call;message_set_retdata;cleanup_copy;cleanup_release].
Example cleanup_helpers_checked:forallb(evm_error_free(evm_safe_callee 16)) checked_cleanup_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cleanup_helpers_avoid_evm {F} p:List.In p checked_cleanup_helpers ->@avoids_evm_error F p.
Proof. intro In;apply(evm_error_free_sound _ (@evm_safe_callee_sound F 16));exact(proj1(forallb_forall _ _) cleanup_helpers_checked _ In). Qed.
End Qt9.

Module QN5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.

Import Q7R QA2 Q8A Qwd.
Import QpW.
Import QAJ Ql8.
Import QnI.
Lemma sequence_normal_parts {F}(p q:prog 64)(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s)) as [[r|] u] eqn:E;[discriminate|eauto].
Qed.
End QN5.

Module QsO.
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
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qnb Qqr QjC Qrh Qnz Ql8 QnI QY.
Import Qt9 QN5.
Definition returned_message_arm:=Seq incorporate_success_call cleanup_result.
Definition message_result_push (r:prog 64):=match r with Seq _ p=>p|_=>panLang.Skip end.
Example failed_result_shape:failed_message_result=Seq message_set_retdata(message_result_push failed_message_result).
Proof. reflexivity. Qed.
Example returned_result_shape:cleanup_result=Seq message_set_retdata(message_result_push cleanup_result).
Proof. reflexivity. Qed.


Ltac checked_cleanup_statement:=apply cleanup_helpers_avoid_evm;cbv [checked_cleanup_helpers List.In];tauto.
End QsO.

Module QNj.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qc7.
Import Qnz QbCv QbK.

Import Qrh Qux QJ.
Import QEY Qaa.
Import QnI Qcu.

Import QsO.
Definition create_dispatch_guard:=Cmp Equal(Var Local(strlit "kind"))(Const(n2w 2)):exp 64.
Definition create_dispatch:=match dispatch_before_release with If _ yes _=>yes|_=>panLang.Skip end.
Definition create_choice:=match create_dispatch with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition successful_create_result:=match create_choice with If _ _ no=>no|_=>panLang.Skip end.
Example create_choice_shape:create_dispatch=Dec(strlit "empty")One (Var Global(strlit "evm_empty"))create_choice /\
create_choice=If(Cmp NotEqual(child_gas_load 160)(Const(n2w 0))) failed_message_arm successful_create_result.
Proof. split;reflexivity. Qed.
End QNj.

Module QJf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaj QN QT QJ Qaf ProtectedGlobal QbK QgX Qrh QaW Qbo.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Import Qb5.
Fixpoint bound_frame_writes (allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with
| Store a e=>slot_write offsets a e
| Seq a b|If _ a b=>bound_frame_writes allow offsets a && bound_frame_writes allow offsets b
| Dec _ _ _ b=>bound_frame_writes allow offsets b
| DecCall _ _ f _ q=>allow f && bound_frame_writes allow offsets q
| Call(Some(None,None)) f _=>allow f
| Assign Global k _=>bool_decide(k<>strlit "ev")
| Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma bound_writes_keep_pointer allow offsets p:bound_frame_writes allow offsets p=true ->
globals_check (strlit "ev") allow p=true.
Proof.
induction p;cbn [bound_frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try (apply IHp,Q).
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
- apply Bool.andb_true_iff in Q as [A B];apply Bool.andb_true_iff;split;[exact A|apply IHp,B].
Qed.

Definition bound_slot_calls allow offsets:=forall f (vs:list(panSem.v 64)) b ls rt,
allow f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->bound_frame_writes allow offsets b=true.
Lemma reached_bound_slots {F} root (start:state 64 F) ev allow offsets:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->bound_slot_calls allow offsets ->bound_frame_writes allow offsets root=true ->
forall p s,reached root start p s ->
bound_frame_writes allow offsets p=true /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as [P Ev]].
pose proof(path_code _ _ Code _ _ Path) as C.
destruct H;cbn [bound_frame_writes] in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as [A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _ (bound_writes_keep_pointer _ _ _ A) _ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as [[[dst|] [h|]]|];try discriminate P.
destruct H as (vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- apply Bool.andb_true_iff in P as [A _];destruct H as(vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ A L)|exact Ev].
- destruct dst;discriminate P.
- apply Bool.andb_true_iff in P as[A Q];split;[exact Q|].
destruct H as(vs & _ & L & _);rewrite C in L.
exact(eq_trans(G f A vs body ls rt L (set_locals ls(dec_clock s)) u _ C H0) Ev).
Qed.

Theorem bound_slots_separate {F} root (start:state 64 F) ev allow offsets addr:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->bound_slot_calls allow offsets ->bound_frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->table_writes_separate root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(reached_bound_slots _ _ _ _ _ C Ev G Calls Check _ _ R) as [Ok Es].
destruct(checked_slot_word _ _ _ _ _ _ _ Ok Es A V) as (i & w & H & -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(reached_bound_slots _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.

Definition bound_slot_routine allow offsets key:=match FLOOKUP guest_table key with
|Some(_, (b,_))=>bound_frame_writes allow offsets b|None=>false end.
Lemma bound_slot_calls_checked names offsets:
forallb (bound_slot_routine (member_name names) offsets) names=true ->
bound_slot_calls (member_name names) offsets.
Proof.
intros Q f vs b ls rt H L;apply member_name_in in H;apply forallb_forall with (x:=f) in Q;[|exact H].
unfold bound_slot_routine in Q;destruct(FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact Q|discriminate L].
Qed.
End QJf.

Module QUw.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.


Import QY Qc7 Q0x Qac QaB Qdf.
Local Opaque guest_table.


Import Q8A QhV.
Lemma add_sat_bound {F} (s t:state 64 F) x y out:
has_word s(strlit "a")x ->has_word s(strlit "b")y ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists tot,out=ValWord tot /\ w2n tot<=w2n x+w2n y.
Proof.
intros X Y Run;destruct(N.lt_ge_cases (w2n x+w2n y)(dimword 64)) as [Fit|Wrap].
- exists (x+y)%w;split;[exact(add_sat_no_overflow s t x y out X Y Fit Run)|apply QhV.word_add_no_gain].
- destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & V & B & _).
cbn [eval extra.OPT_MMAP] in V;rewrite X,Y in V;injection V as <-;rewrite (proj1 WORD_ADD_0) in B.
set(st:=set_var (strlit "s") (ValWord(x+y)%w) s) in *.
assert(A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:has_word st (strlit "s") (x+y)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in B.
cbn [evaluate_body eval] in B;rewrite S,A in B;cbn [ValWord word_cmp] in B.

all: repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end.
all: try rewrite (evaluate_eqn panLang.Skip) in B;try rewrite (evaluate_eqn(panLang.Return _)) in B;cbn [evaluate_body eval] in B;try rewrite S in B.
all: repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate.
all: injection B as <- _;eexists;split;[reflexivity|pose proof(w2n_lt(x+y)%w);pose proof(w2n_lt(n2w 18446744073709551615:word 64));lia].
Qed.
Theorem state_charge_all_words {F} (s t:state 64 F) ev reg bank debt amount ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) -> has_word s (strlit "amount") amount ->
(forall i,List.In i [64;72;192] ->memaddrs s (ev+n2w i)%w) ->
state_gas_fields s ev reg bank debt ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
exists reg' bank' debt',state_gas_fields t ev reg' bank' debt' /\
w2n reg'+w2n bank'+w2n amount=w2n reg+w2n bank /\
w2n bank'=w2n bank-w2n amount /\ debt'=(debt+n2w (w2n amount-w2n bank))%w.
Proof.
intros C G A Dom [R [B D]] Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (bv & z & Bank & Body & ->).
change(eval s (frame_slot 72)=Some bv) in Bank;rewrite(frame_slot_read s ev 72 bank G (Dom 72 ltac:(cbn;auto)) B) in Bank;injection Bank as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (rv & u & Reg & Branch & ->).
change(eval s (frame_slot 64)=Some rv) in Reg;rewrite(frame_slot_read s ev 64 reg G (Dom 64 ltac:(cbn;auto)) R) in Reg;injection Reg as <-.
lazymatch type of Branch with evaluate(_,?st)=_=>set(entry:=st) in Branch end.
assert (Args:has_word entry (strlit "sgl") bank /\ has_word entry (strlit "gl") reg /\ has_word entry (strlit "amount") amount).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as (Be & Ge & Ae).
lazymatch type of Branch with evaluate(Seq (If _ ?yes _) _,_)=_=>pose proof(charge_guard yes _ _ _ _ _ _ _ _ Be Ae eq_refl Branch) as Test end.
destruct(N.ltb_spec (w2n bank) (w2n amount)) as [Low|Enough].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Test) as (vs & pc & ls & rt & v & mid & last & V & L & Call & Later & ->).
cbn [extra.OPT_MMAP eval] in V;rewrite Be,Ge in V;injection V as <-.
assert(Fn:FLOOKUP guest_table (strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code entry) with (code s) in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (callee:=st) in Call end.
destruct(add_sat_bound callee mid bank reg v eq_refl eq_refl Call) as (tot & -> & Bound).
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Fail;discriminate Fail)
(function_body guestFn_add_sat) eq_refl callee mid _ C Call) as Fr.
lazymatch type of Later with evaluate(_,?st)=_=>set(pre:=st) in Later end.
assert (PA:has_word pre (strlit "amount") amount /\ has_word pre (strlit "tot") tot).
{ unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct PA as [Ap T].
lazymatch type of Later with evaluate(Seq (If _ ?yes _) _,_)=_=>pose proof(charge_guard yes _ _ _ _ _ _ _ _ T Ap eq_refl Later) as Guard end.
destruct(N.ltb_spec (w2n tot) (w2n amount)) as [Poor|Can].
{ exfalso;rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (Raise _ _)) in Guard;
cbn [evaluate_body eval] in Guard;destruct(FLOOKUP (eshapes pre) (strlit "EvmErr")) in Guard;[destruct(_ && _)%bool in Guard|];discriminate Guard. }
destruct(returned_decl _ _ _ _ _ _ _ Guard) as (rem & final & Val & Stores & ->).
assert(Bp:has_word pre (strlit "sgl") bank) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Be).
cbn [eval extra.OPT_MMAP] in Val;rewrite Ap,Bp in Val;injection Val as <-.
lazymatch type of Stores with evaluate(_,?st)=_=>set(w:=st) in Stores end.
assert(Gw:globals w=globals s) by exact(f_equal (@globals 64 F) Fr).
assert(Mw:memory w=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dw:memaddrs w=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Active:FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev)) by (rewrite Gw;exact G).
assert(Rg:has_word w (strlit "gl") reg) by (unfold w,pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Ge).
assert(Rem:has_word w (strlit "rem") (amount-bank)%w) by (unfold w,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Debt:eval w (frame_slot 192)=Some(ValWord debt)) by
(apply(frame_slot_read _ _ _ _ Active);[rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Mw;exact D]).
pose proof(state_spill_stores w final _ _ _ _ _ Active Rg Rem Debt Stores) as Fields.
exists (reg-(amount-bank))%w,(n2w 0),(debt+(amount-bank))%w;split;[exact Fields|].
assert(Diff:w2n(amount-bank)%w=w2n amount-w2n bank) by (rewrite word_sub_w2n by (apply WORD_LS;lia);reflexivity).
split;[rewrite word_sub_w2n by (apply WORD_LS;lia);change (w2n(n2w 0:word 64)) with 0;lia|].
split;[change(0=w2n bank-w2n amount);lia|rewrite <-Diff,n2w_w2n;reflexivity].
- destruct(return_after_store _ _ _ _ _ _ Test) as (v & Save & End).
assert(X:eval entry (Op Sub [Var Local(strlit "sgl");Var Local(strlit "amount")])=Some(ValWord(bank-amount)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Be,Ae;reflexivity).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 72 G) X Save) as (_ & New & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
exists reg,(bank-amount)%w,debt;split.
+ change(state_gas_fields v ev reg (bank-amount)%w debt);unfold state_gas_fields,gas_cell.
split;[rewrite Other by frame_offsets;exact R|split;[exact New|rewrite Other by frame_offsets;exact D]].
+ rewrite word_sub_w2n by (apply WORD_LS;lia);replace (w2n amount-w2n bank) with 0 by lia;rewrite(proj1 WORD_ADD_0);repeat split;try reflexivity;lia.
Qed.

Import QA2.
Theorem saturated_charge_credit {F} (s t:state 64 F) ev reg bank spill amount ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "amount")amount ->
(forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w) ->
state_gas_fields s ev reg bank spill ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom Fields Run.
destruct(state_charge_all_words s t ev reg bank spill amount ret C Ev A Dom Fields Run) as (r & b & d & (Reg & _ & Debt) & Sum & Bank & ->).
destruct Fields as (R & _ & S);rewrite(measured_fields s ev _ _ R S),(measured_fields t ev _ _ Reg Debt).
pose proof(word_add_no_gain spill (n2w(w2n amount-w2n bank))) as Cap.
rewrite w2n_n2w,N.mod_small in Cap by(pose proof(w2n_lt amount);lia);lia.
Qed.
End QUw.

Module Q6K.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf ProtectedGlobal QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.
Definition state_charge_slots:list N:=[64;72;192].
Definition state_charge_leaves:=[strlit "add_sat"].
Example state_charge_writes_checked:
List.forallb(bound_slot_routine(member_name state_charge_leaves)state_charge_slots)state_charge_leaves=true /\
List.forallb(preserves_key(strlit "ev")4)state_charge_leaves=true /\
bound_frame_writes(member_name state_charge_leaves)state_charge_slots(function_body guestFn_charge_state_gas)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem placed_state_charge {F}(s t:state 64 F) ev rec tail amount ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M (Ev & Cur & Ch) Geo A Run;pose proof(frame_gas_slot_access s ev M (proj1 Geo)) as Dom.
destruct(gas_cell s ev 64) as[reg] eqn:Reg;destruct(gas_cell s ev 72) as[bank] eqn:Bank;destruct(gas_cell s ev 192) as[spill] eqn:Spill.
pose proof(saturated_charge_credit s t ev reg bank spill amount ret (proj1 M) Ev A Dom (conj Reg(conj Bank Spill)) Run) as Bound.
destruct state_charge_writes_checked as(Calls & Globals & Slots).
assert(Outside:forall addr,(forall i,List.In i state_charge_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Far;pose proof(bound_slots_separate _ s ev _ _ addr (proj1 M) Ev (slot_globals_checked _ _ Globals)(bound_slot_calls_checked _ _ Calls) Slots Far) as Safe.
exact(run_memory_cell _ _ _ (proj1 M) Safe (_,s) (reached_root _ _) eq_refl _ _ Run). }
destruct(placed_basic _ _ _ Geo) as(Room & Head & Older).
assert(Keep:forall a,outside_live_frame ev a ->memory t a=memory s a).
{ intros a H;apply Outside;intros i [<-|[<-|[<-|[]]]];apply separated_live_slot;try assumption;lia. }
assert(Flag:cell_nat t ev 104=cell_nat s ev 104).
{ unfold cell_nat,gas_cell;rewrite Outside;[reflexivity|intros i [<-|[<-|[<-|[]]]] Eq;apply(f_equal w2n) in Eq;rewrite !frame_address in Eq by lia;lia]. }
assert(Bits:runnable_bit t ev rec=runnable_bit s ev rec).
{ unfold runnable_bit;rewrite Flag;unfold cell_nat,gas_cell;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split.
- split;[rewrite(run_keeps_key _ _ (proj1 active_writer_table) (function_body guestFn_charge_state_gas,s) (proj1 M) eq_refl _ _ Run);exact Ev|split].
+ rewrite(run_keeps_key _ _ (proj2 active_writer_table) (function_body guestFn_charge_state_gas,s) (proj1 M) eq_refl _ _ Run);exact Cur.
+ apply(transport_spill_chain s t ev rec _ (outside_live_frame ev) Ch);[intros f [<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(frame_weight t (ev,rec)+chain_weight t tail<=frame_weight s (ev,rec)+chain_weight s tail).
rewrite(total_footprint s t tail _ Older Keep);unfold frame_weight;cbn [fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Q6K.

Module QxC.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qcm.
Import Qw0 QjD Ql5 QlD Qbo QbK Qno QJ Qau.
Import QcX Qnz.
Import QV4.
Import QNj Qux QaB.
Definition failed_create_restore:=discard "state_restore" [Var Local(strlit "csnap")].
Definition creation_select_snapshot:=match creation_finish_prefix with If _ yes _=>yes|_=>panLang.Skip end.
Definition creation_select_error:=match creation_select_snapshot with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition creation_deposit_handler:=match creation_select_error with If _ yes _=>yes|_=>panLang.Skip end.
Example failed_prefix_shape:creation_finish_prefix=If create_dispatch_guard creation_select_snapshot panLang.Skip /\
creation_select_snapshot=Dec(strlit "csnap")One(read_record 96)creation_select_error /\
creation_select_error=If(Cmp Equal(child_gas_load 160)(Const(n2w 0))) creation_deposit_handler failed_create_restore.
Proof. repeat split;reflexivity. Qed.
End QxC.

Module QbK7.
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
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qnb.
Import Qqr QjC QjD QxC.
Import Qag Qac Qce Q8A Q3F.
Definition error_preserves_frame {F}(p:prog 64):=forall(s t:state 64 F) exn,
code s=guest_table ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t) ->memory_globals t=memory_globals s.
Lemma readonly_error_frame {F} p:read_only (fun _=>false)p=true ->@error_preserves_frame F p.
Proof. intros Check s t x C E;exact(read_only_sound _ no_reads_sound _ Check s t _ C E). Qed.
Lemma declared_error_frame {F} key sh e p:@error_preserves_frame F p ->@error_preserves_frame F (Dec key sh e p).
Proof.
intros S s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|];[|discriminate E].
destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_)) as[r u] eqn:Body;injection E as -> <-.
exact(S (set_var key v s) u x C Body).
Qed.
Lemma guarded_error_frame {F} g yes q:always_leaves yes=true ->@avoids_evm_error F yes ->@error_preserves_frame F q ->
@error_preserves_frame F (Seq (If g yes panLang.Skip)q).
Proof.
intros Leaves Safe Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E.
cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) eqn:Guard.
- destruct(evaluate(yes,s)) as[[r|]u] eqn:Y;[injection E as -> ->;exact(False_rect _ (Safe _ _ _ C Y))|exact(False_rect _ (always_leaves_sound _ Leaves _ _ Y))].
- rewrite(evaluate_eqn panLang.Skip) in E;exact(Q s t x C E).
Qed.
Lemma bound_readonly_error_frame {F} key sh f es q:
(forall (vs:list(panSem.v 64)) b ls rt,lookup_code guest_table f vs=Some(b,(ls,rt)) ->read_only (fun _=>false)b=true) ->
@error_preserves_frame F q ->@error_preserves_frame F (DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as[o u] eqn:Q in E;injection E as -> <-.
pose proof(Safe (set_var key v(set_locals(locals s)z)) u x (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Q) as End.
exact(eq_trans End (read_only_sound _ no_reads_sound _ (Pure _ _ _ _ L) (set_locals ls(dec_clock s)) z _ C B)).
- injection E as -> -> <-;exact(read_only_sound _ no_reads_sound _ (Pure _ _ _ _ L) (set_locals ls(dec_clock s)) z _ C B).
Qed.
Theorem state_charge_exception_unchanged {F}:@error_preserves_frame F (function_body guestFn_charge_state_gas).
Proof.
apply declared_error_frame,declared_error_frame,guarded_error_frame;[reflexivity|apply(evm_error_free_sound _ (@evm_safe_callee_sound F 1));reflexivity|].
apply bound_readonly_error_frame.
- intros vs b ls rt L;unfold lookup_code in L.
assert(Fn:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
- apply guarded_error_frame;[reflexivity|apply(evm_error_free_sound _ (@evm_safe_callee_sound F 1));reflexivity|apply readonly_error_frame;reflexivity].
Qed.
End QbK7.

Module Qadl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf ProtectedGlobal QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.
Import Q6K QPx QbK7 QAJ Qary.
Definition gas_fee_name state_fee:=if state_fee:bool then strlit "charge_state_gas" else strlit "charge_gas".
Definition gas_fee_body state_fee:=function_body(if state_fee:bool then guestFn_charge_state_gas else guestFn_charge_gas).
Example gas_fee_lookup state_fee:FLOOKUP guest_table(gas_fee_name state_fee)=Some([(strlit "amount",One)],(gas_fee_body state_fee,One)).
Proof. destruct state_fee;vm_compute;reflexivity. Qed.
Definition paid_regular state_fee (amount:word 64)(normal:bool):N:=if (negb state_fee && normal)%bool then w2n amount else 0.
Theorem gas_fee_call_chain {F}(s t:state 64 F) state_fee arg amount ev rec tail r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->eval s arg=Some(ValWord amount) ->
evaluate(unary_statement(gas_fee_name state_fee)arg,s)=(r,t) ->(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+paid_regular state_fee amount (match r with None=>true|_=>false end)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place A E End;unfold unary_statement in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;rewrite A in E.
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite(proj1 M),gas_fee_lookup in E.
destruct(_ && _)%bool in E;[|injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
destruct(clock s=?0) in E;[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad|];rewrite fix_clock_evaluate in E.
set(en:=unary_entry s (strlit "amount")amount).
lazymatch type of E with context[evaluate(gas_fee_body _,?st)]=>change st with en in E end.
destruct(same_memory_chain s en ev rec tail eq_refl Ch) as(Ce & We).
assert(Amt:has_word en(strlit "amount")amount) by(unfold en,unary_entry,has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate(gas_fee_body state_fee,en)) as[[o|] v] eqn:Call;[destruct o as[| | | |out|tag exn|evt]|];try solve[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
- destruct(negb _) in E;[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad|injection E as <- <-].
assert(Done:current_chain v ev rec tail /\chain_weight v ((ev,rec)::tail)+paid_regular state_fee amount true<=chain_weight en ((ev,rec)::tail)).
{ destruct state_fee.
- destruct(placed_state_charge en v ev rec tail amount out M Ce Place Amt Call) as(Cv & Weight);split;[exact Cv|change (chain_weight v ((ev,rec)::tail)+0<=chain_weight en ((ev,rec)::tail));lia].
- destruct(charge_placed_chain en v ev rec tail amount out M Ce Place Amt Call) as(Cv & Weight);split;[exact Cv|change(chain_weight v ((ev,rec)::tail)+w2n amount<=chain_weight en ((ev,rec)::tail));lia]. }
destruct Done as(Cv & Less);destruct(same_memory_chain v (set_locals(locals s)v) ev rec tail eq_refl Cv) as(Ct & Wt);split;[exact Ct|rewrite Wt,<-We;exact Less].
- injection E as <- <-;destruct End as[Bad|[x B]];[discriminate Bad|injection B as -> ->].
assert(Same:memory_globals v=memory_globals en).
{ destruct state_fee;[exact(state_charge_exception_unchanged en v _ (proj1 M) Call)|exact(charge_exception_unchanged en v _ _ (proj1 M) Call)]. }
destruct(same_memory_chain en (empty_locals v) ev rec tail Same Ce) as(Ct & Wt);split;[exact Ct|destruct state_fee;change(chain_weight (empty_locals v) ((ev,rec)::tail)+0<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End Qadl.

Module QaFL.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Definition root_funding_words(ev rec:word 64):list(word 64):=[(rec+n2w 16)%w;(ev+n2w 64)%w;(ev+n2w 192)%w].
Lemma root_credit_words {F}(s t:state 64 F) ev rec cap:root_credit s ev rec cap ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->
(forall a,List.In a(root_funding_words ev rec) ->memory t a=memory s a) ->root_credit t ev rec cap.
Proof.
intros Credit Ge Gc Mem.
destruct Credit as((Ev & Cur & Ch) & Gas).
assert(K:gas_cell s rec 16=panSem.Word(n2w 0)) by(inversion Ch as[ec rc H|ec rc pa pr kind msg fs NZ L Older];subst;[exact H|inversion Older]).
split.
- split;[rewrite Ge;exact Ev|split;[rewrite Gc;exact Cur|]].
apply spill_root;unfold gas_cell;rewrite Mem;[exact K|left;reflexivity].
- unfold spendable,cell_nat,gas_cell;rewrite !Mem;[exact Gas|right;right;left;reflexivity|right;left;reflexivity].
Qed.
Lemma protected_root_credit {F} root(start:state 64 F) site f args ev rec cap:
code start=guest_table ->leaves_active f=true ->
(forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->
forall a,List.In a(root_funding_words ev rec) ->table_writes_separate p (set_locals ls(dec_clock s)) a) ->
preserves_invocation root start (fun s=>root_credit s ev rec cap) site f args.
Proof.
intros Code Allowed Layout s p ls rt r t At Credit Enter Run End.
pose proof(path_code _ _ Code _ _ At) as Cs;set(en:=set_locals ls(dec_clock s)) in *.
assert(Mem:forall a,List.In a(root_funding_words ev rec) ->memory t a=memory s a).
{ intros a I;exact(run_memory_cell p en a Cs (Layout s p ls rt At Enter a I) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter) r t Run). }
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(run_keeps_key _ _ Table (p,en) Cs (allowed_callee _ _ Table _ _ _ _ _ _ Cs Enter Allowed) r t Run). }
exact(root_credit_words s t ev rec cap Credit (G _ (proj1 active_writer_table)) (G _ (proj2 active_writer_table)) Mem).
Qed.
End QaFL.

Module Qc9U.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import Qdf Qau.
Local Opaque evaluate.
Import QbQ QaB Qgr Qa8 QaGh.
Import Qb1K QhC Qhi.
Import QJV.
Import QZ QaC Qaj QaI Qat Qag Qce.
Import Qcu QbKS QbyH Qaap QQ Qaq.
Import Parameters.
Theorem completed_jump_scan {F}(s t:state 64 F) pc len r:
mapped s ->has_word s(strlit "pc")pc ->has_word s(strlit "n")len ->
evaluate(jd_loop,s)=(r,t) ->
(r=None ->w2n len<=w2n pc+33*jd_rank s) /\(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc t r;remember(clock s) as k eqn:K;revert s K.
induction k as[k IH] using(well_founded_induction N.lt_wf_0).
intros s -> pc t r M P N Run.
change(evaluate(While jd_test jd_body,s)=(r,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s jd_test) as[[[flag]| | ]|] eqn:G;try solve[injection Run as <- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0)) eqn:Z;cbn [negb] in Run.
{ injection Run as <- <-;split;[intros _|discriminate].
apply bool_decide_spec in Z;subst flag;cbn [jd_test eval] in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0):panSem.v 64)=Some(ValWord(n2w 0))) in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0) eqn:Zero;[injection Run as <- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(jd_body,dec_clock s)) as[[exit|] u] eqn:Step.
{ pose proof(falls_through_sound jd_body eq_refl _ _ _ Step) as Fall;destruct exit;try contradiction;injection Run as <- <-;split;discriminate. }
destruct(jd_pc_delta (dec_clock s) u pc P Step) as(d & Width & Next).
pose proof(counter_effect_sound (strlit "n") jd_body 0 eq_refl (dec_clock s) len N) as Nu;rewrite Step,(proj1 WORD_ADD_0) in Nu.
assert(Lt:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ Step) as C;cbn [clock dec_clock set_clock] in C;lia).
destruct(IH _ Lt u eq_refl (pc+d)%w t r (mapped_preserved _ _ _ _ Step M) Next Nu Run) as(Done & NoReturn).
split;[intro Success|exact NoReturn];specialize(Done Success).
pose proof(jd_advance (dec_clock s) u M Step) as Drop;change(jd_rank(dec_clock s)) with (jd_rank s) in Drop.
unfold word_add in Done;rewrite w2n_n2w in Done;pose proof(N.Div0.mod_le (w2n pc+w2n d)(dimword 64));lia.
Qed.
Import Qbd8 QaU Qat Qdk.
Theorem returned_jumpdest_length {F}(s t:state 64 F) len ret:
mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len<=33*(heapEnd-sourceBase).
Proof.
intros M Len E;rewrite compute_jumpdests_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & rv & u & last & Args & Look & Alloc & Body & End).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Alloc M).
assert(Le:has_word entry(strlit "n")len) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(call_then_return _ _ _ _ _ _ Body) as(vs2 & p & local & sh & val & z & A & L & Clear & Scan).
destruct(returned_decl _ _ _ _ _ _ _ Scan) as(init & v & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(P:has_word st0(strlit "pc")(n2w 0) /\has_word st0(strlit "n")len) by(unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(M0:mapped st0) by exact(mapped_preserved _ _ _ _ Clear Me).
change(evaluate(Seq jd_loop bitmap_finish,st0)=(Some(panSem.Return ret),v)) in Loop.
rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(jd_loop,st0)) as[r mid] eqn:ScanLoop.
destruct(completed_jump_scan st0 mid (n2w 0) len r M0 (proj1 P)(proj2 P) ScanLoop) as(Bound & NoReturn).
destruct r as[out|];[injection Loop as -> ->;exfalso;apply(NoReturn ret);reflexivity|].
specialize(Bound eq_refl);change(w2n len<=33*jd_rank st0) in Bound.
eapply N.le_trans;[exact Bound|apply N.mul_le_mono_l].
unfold jd_rank;destruct(eval st0 jd_addr) as[[[addr]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Corollary returned_jumpdest_length_fits {F}(s t:state 64 F) len ret:
mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len+63<dimword 64.
Proof.
intros M L E;pose proof(returned_jumpdest_length s t len ret M L E) as Bound.
let bound:=eval vm_compute in (33*(heapEnd-sourceBase)) in change (w2n len<=bound) in Bound.
change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qc9U.

Module Qjl.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import QzT QqQ.
Import Qaap QbyH Qbd8.
Import Qc9U QQ QSV QQM Qhe Qkk Qk3 QbD.
Lemma returned_bitmap_header_length {F}(s t:state 64 F) msg len ret:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 120=panSem.Word len ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Sr Len E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
exact(returned_jumpdest_length_fits entry z len rv Map eq_refl Call).
Qed.
Theorem returned_frame_new_length {F}(s t:state 64 F) msg fp sp len ret:
mapped s ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len E.
destruct(gas_cell s msg 40) as[gas] eqn:G;destruct(gas_cell s msg 48) as[bank] eqn:B.
destruct (frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & _ & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert (Lu:gas_cell u msg 120=panSem.Word len).
{ unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len. }
exact(returned_bitmap_header_length u last msg len ret (MapU Map) Mu Lu Run).
Qed.
Theorem returned_frame_open_length {F}(s t:state 64 F) ev msg fp sp len ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Ev Msg Fp Sp Order Sep Room Len E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
exact(returned_frame_new_length entry u msg fp sp len val Map eq_refl Fp Sp Order Sep Room Len New).
Qed.
End Qjl.

Module QEU.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QhH QPx Qary QaC Qadl QaFL Qbp Qfc.
Import list.
Import QgN QgT Qcl QaI QaC Qa1.
Lemma snapshot_root_credit {F}(s t:state 64 F) ev rec w cap:
root_credit s ev rec cap ->separated_records ev rec [] ->has_word s(strlit "snapshot")w ->
evaluate(snapshot_store,s)=(None,t) ->root_credit t ev rec cap.
Proof.
intros Fund Geo W Run;pose proof(proj1(proj2(proj1 Fund))) as Cur.
destruct(store_keeps_bindings _ _ _ _ Run) as(_ & G).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ rec 24 Cur) (W:eval s (Var Local(strlit "snapshot"))=_) Run) as(_ & _ & AA).
apply(root_credit_words s t ev rec cap Fund);[rewrite G;reflexivity|rewrite G;reflexivity|].
pose proof(proj1(placed_basic _ _ _ Geo)) as Room;pose proof(proj1(proj2 Geo)) as Gap.
intros a [<-|[<-|[<-|[]]]];apply AA;intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_address in Eq by lia;lia.
Qed.
End QEU.

Module Qm5.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QhH QPx Qary QaC Qadl QaFL Qbp Qfc.
Import list.
Import Parameters.
Import Qjl Qnf QSN Qay Qc2 QG QbS QeO Qaq.
Import Qbm QgN QEU QaR Qd2 QaF QaN Qaa.
Import QkT.
Definition message_operand {F}(s:state 64 F) msg:=guest_arenas s /\w2n msg+176<=scratchStart /\cell_nat s msg 40<=200000000.
Lemma message_operand_frame {F}(s t:state 64 F) msg:memory_globals t=memory_globals s ->message_operand s msg ->message_operand t msg.
Proof.
intros Eq ((hp & fp & sp & Ptr & Ord) & Range & Gas);unfold memory_globals in Eq;injection Eq as Mem Globals.
split;[exists hp,fp,sp;split;[unfold arena_pointers;rewrite Globals;exact Ptr|exact Ord]|split;[exact Range|unfold cell_nat,gas_cell in *;rewrite Mem;exact Gas]].
Qed.
End Qm5.

Module Qlc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Definition allocated_operand {F}(s:state 64 F) msg:=exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n msg+176<=w2n hp /\cell_nat s msg 40<=200000000.
Lemma allocated_message_operand {F}(s:state 64 F) msg:allocated_operand s msg ->message_operand s msg.
Proof. intros(hp & fp & sp & Ptr & Ord & End & Cap);split;[exists hp,fp,sp;auto|split;[unfold ordered_arenas in Ord;lia|exact Cap]]. Qed.
Definition out_path:=[seq_second;binding_tail;seq_second;declaration_tail].
Definition output_clear:=dynamic_clear(loc "out")(Const(n2w 96)).
Definition frame_local:=Dec(strlit "frame") One (Const(n2w 0)) route_site.
Definition after_output:=Seq output_clear frame_local.
Definition obtain_output:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)] after_output.
Lemma route_prefix_shape:route_body=Seq panLang.Skip obtain_output.
Proof. reflexivity. Qed.
Lemma follows_app {F} ds rest p(s:state 64 F) q t:
follows_route(ds++rest)p s q t ->exists b u,follows_route ds p s b u /\follows_route rest b u q t.
Proof.
revert p s;induction ds as[|d tail IH];intros p s H.
- exists p,s;split;[split;reflexivity|exact H].
- destruct H as(b & u & D & E & R);destruct(IH _ _ R) as(c & v & L & S);exists c,v;split;[exists b,u;auto|exact S].
Qed.
Local Opaque route_site evaluate guest_table guestAst.
Lemma output_prefix_funded {F} (s t:state 64 F) q msg:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_operand s msg ->
follows_route out_path route_body s q t ->q=route_site /\has_word t(strlit "msg")msg /\allocated_operand t msg.
Proof.
intros C Msg (hp & fp & sp & P & O & End & Gas) H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[reflexivity|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+ exists(heap_next hp(n2w 96)),fp,sp;split;[unfold arena_pointers;cbn [set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[lia|]]].
unfold cell_nat,gas_cell in Gas|-*;cbn [set_var set_locals memory];rewrite Clean.
* cbn [set_var set_locals memory] in *;rewrite Mem;exact Gas.
* left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma ordinary_selector_state {F}(s t:state 64 F):
follows_route[seq_first;conditional_no]route_site s (plain_route(strlit "process_message")) t ->t=s.
Proof.
intros H;rewrite(proj2 wrapper_route) in H.
destruct H as(p & u & [= <-] & First & q & last & [= <-] & Branch & _ & <-).
inversion First;subst;inversion Branch;subst;reflexivity.
Qed.
Lemma output_prefix_slot {F} (entry u:state 64 F) p:code entry=guest_table ->
follows_route out_path route_body entry p u ->FLOOKUP(locals u)(strlit "msg")=FLOOKUP(locals entry)(strlit "msg") /\p=route_site.
Proof.
intros C Prefix;rewrite route_prefix_shape in Prefix.
destruct Prefix as(o & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & tail & [= <-] & Decl & Q & T);subst p u.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- unfold after_output in Clear;inversion Clear;subst;unfold frame_local in Decl;inversion Decl;subst.
match goal with E:evaluate(output_clear,_)=(None,_) |- _=>pose proof(QaM.framed_sound (strlit "msg") output_clear eq_refl _ _ _ E Logic.I) as Keep end.
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qlc.

Module Qh5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Definition allocated_region {F}(s:state 64 F)(msg:word 64):=exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n msg+176<=w2n hp.
Lemma region_globals {F}(s t:state 64 F) msg:globals t=globals s ->allocated_region s msg ->allocated_region t msg.
Proof. intros G(hp & fp & sp & Ptr & Ord & Range);exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|auto]. Qed.
Lemma region_funded {F}(s:state 64 F) msg:allocated_region s msg ->cell_nat s msg 40<=200000000 ->allocated_operand s msg.
Proof. intros(hp & fp & sp & Ptr & Ord & Range) Gas;exists hp,fp,sp;auto. Qed.
Theorem constructed_region {F}(s t:state 64 F) ret:code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists msg,ret=ValWord msg /\allocated_region t msg.
Proof.
intros C(hp & fp & sp & Ptr & Ord) E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) u hp fp sp _ C Ptr Ord L B) as(-> & Room & New & Order & Mem).
change(w2n hp+176<=w2n(heap_next hp(n2w 176))) in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m") hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
destruct(clear_branch_call entry z hp _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) L2 ltac:(unfold ordered_arenas in Ord;tauto) ltac:(pose proof(w2n_lt(heap_next hp(n2w 176)));lia) Clear) as(G & _).
pose proof(returned_expression _ _ _ _ End) as V;change(has_word entry(strlit "m")hp) in M;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists hp;split;[reflexivity|].
exists(heap_next hp(n2w 176)),fp,sp;split;[unfold arena_pointers;change(arena_pointers z (heap_next hp(n2w 176)) fp sp);unfold arena_pointers;rewrite G;exact New|auto].
Qed.
End Qh5.

Module QcLV.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaF QbA QaN Qg3.
Open Scope N_scope.

Section Analysis.
Variable charge : prog 64 -> N.
Variable allowance : mlstring -> N.
Definition event_cost (p:prog 64) := match p with
| Call _ _ _ | DecCall _ _ _ _ _ | Store _ _=>charge p | _=>0 end.
 
Fixpoint event_quote (p:prog 64) : option N :=
match p with
| Seq x y=>sum_grades (event_quote x) (event_quote y)
| If _ x y=>both_cost N.max (event_quote x) (event_quote y)
| Dec _ _ _ b=>event_quote b
| While _ b=>match event_quote b with Some 0=>Some 0 | _=>None end
| Call (Some(_,Some(_,(_,h)))) f _ | DecCall _ _ f _ h =>
prefix_grade (event_cost p + allowance f) (event_quote h)
| Call _ f _=>Some(event_cost p + allowance f)
| _=>Some (event_cost p) end.
Definition budget_ok (f:mlstring) (p:prog 64) :=
match event_quote p with Some n=>n<=?allowance f | None=>false end.
Definition table_ok (tab:fmap mlstring (list (mlstring*shape)*(prog 64*shape))) := forall f args p sh,
FLOOKUP tab f=Some(args,(p,sh)) -> budget_ok f p=true.
Lemma checked_updates rows tab :
forallb (fun row=>budget_ok (fst row) (fst (snd (snd row)))) rows=true ->
table_ok tab -> table_ok (FUPDATE_LIST tab rows).
Proof.
revert tab;induction rows as [|[f [args [p sh]]] rows IH];intros tab Q T;[exact T|].
apply Bool.andb_true_iff in Q as [B Q]. apply IH;[exact Q|].
intros fn ps body ret L;rewrite FLOOKUP_UPDATE in L;destruct (decide _) as [->|].
- injection L as <- <- <-;exact B.
- eapply T;exact L.
Qed.
Hypothesis guest_checked : table_ok guest_table.
Section Soundness.
Context {F:Type}.


Local Opaque guest_table evaluate.







End Soundness.
End Analysis.
End QcLV.

Module Qc9V.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaF QbA QaN Qg3.
Open Scope N_scope.

Import QcLV.

Definition system_entry := strlit "process_unchecked_system_transaction".
Definition entry_event (p:prog 64) : N :=
match p with
| Call _ f _ | DecCall _ _ f _ _ => if decide (f=system_entry) then 1 else 0
| _ => 0 end.
Definition body_allowance (f:mlstring) : N :=
if decide (f=strlit "process_checked_system_transaction") then 1 else
if decide (f=strlit "process_general_purpose_requests") then 4 else
if existsb (fun n=>bool_decide(f=n))
[strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";
strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";
strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]
then 6 else 0.

Definition system_table_checked : table_ok entry_event body_allowance guest_table.
Proof. apply checked_updates;[vm_compute;reflexivity|intros f ps p sh L;discriminate L]. Qed.
End Qc9V.

Module QdY.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qc9V QcLV QaN QT QN Qb83.
Open Scope N_scope.

Definition system_amount (bank:bool) : N := if bank then 97920*16 else 30000000.
Definition funding_rhs (bank:bool) : exp 64 := if bank then
Panop Mul [Const (n2w 97920);Const (n2w 16)] else Const (n2w 30000000).
Definition funding_store (bank:bool) : prog 64 :=
Store (Op Add [Var Local (strlit "m");Const (n2w (if bank then 48 else 40))]) (funding_rhs bank).












Lemma funding_value {F} bank (s:state 64 F) :
eval s (funding_rhs bank)=Some(ValWord (n2w (system_amount bank))).
Proof. destruct bank;reflexivity. Qed.
End QdY.

Module QcI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaj Qaf QU.
Import QgN QaV QeW Qbp Qcy QaL Qag.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QdY.
Fixpoint spine_route (mark:prog 64->bool)(p:prog 64):list lexical_edge:=
if mark p then [] else match p with
|Seq _ b=>seq_second::spine_route mark b|Dec _ _ _ b=>declaration_tail::spine_route mark b
|DecCall _ _ _ _ b=>binding_tail::spine_route mark b|_=>[] end.
Definition system_route_mark(p:prog 64):=match p with DecCall _ _ f _ (Seq panLang.Skip(Seq(Call _ g _) _))=>
bool_decide(f=strlit "process_message_call")&&bool_decide(g=strlit "incorporate_tx_into_block")|_=>false end.
Definition transaction_route_mark(p:prog 64):=match p with DecCall _ _ f _ (Dec k _ _ _)=>
bool_decide(f=strlit "process_message_call")&&bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition system_constructor:=match find_binding(strlit "m")(function_body guestFn_process_unchecked_system_transaction) with Some p=>p|None=>panLang.Skip end.
Definition transaction_constructor:=match find_binding(strlit "m")launch_tail with Some p=>p|None=>panLang.Skip end.
Definition system_to_message:=spine_route system_route_mark system_constructor.
Definition transaction_to_message:=spine_route transaction_route_mark transaction_constructor.
Example system_constructor_route:unique_route system_to_message system_route_mark system_constructor system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_constructor_route:unique_route transaction_to_message transaction_route_mark transaction_constructor invoke_message.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QcI.

Module QoU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Definition system_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
(paid=true ->gas_cell s msg 40=panSem.Word(n2w 30000000)).
Definition system_phase {F} paid ds p:=forall(s last:state 64 F) msg,system_fact paid s msg ->
follows_route ds p s system_route last ->system_fact true last msg.
Definition system_effect {F} paid next p:=forall(s t:state 64 F) msg,system_fact paid s msg ->evaluate(p,s)=(None,t) ->system_fact next t msg.
Lemma system_sequence {F} paid next a b ds:a<>b ->@system_effect F paid next a ->
@system_phase F next ds b ->@system_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma message_written {F} paid next s t msg off rhs:
system_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 40=panSem.Word(n2w 30000000)) ->system_fact next t msg.
Proof.
intros(Map & M & Region & _) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|exact Keep]]].
Qed.
Lemma unpriced_store {F} off rhs:@system_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply message_written;[exact H|exact W|discriminate]. Qed.
Lemma funding_write {F}:@system_effect F false true(funding_store false).
Proof.
intros s t msg H W;eapply message_written;[exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (funding_value false s) W))).
Qed.
Lemma later_message_store {F} off e:40<off<176 ->@system_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply message_written;[exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & Gas).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma system_skip {F}:@system_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma paid_end {F}:@system_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma system_table {F} key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
@system_phase F true ds b ->@system_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Paid) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 40)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.
End QoU.

Module Qn9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Lemma system_fields_shape:system_constructor=DecCall(strlit "m")One(strlit "msg_new")[]system_fields /\system_to_message=binding_tail::system_field_steps.
Proof. split;reflexivity. Qed.
Lemma installed_system_fields {F}:@system_phase F false system_field_steps system_fields.
Proof.
repeat first [exact paid_end|
eapply system_sequence;[discriminate|first[apply funding_write|apply unpriced_store|apply later_message_store;split;reflexivity|apply system_skip]|]|
apply system_table;[discriminate|discriminate|]].
Qed.
Local Opaque system_fields system_field_steps system_route guest_table.
End Qn9.

Module Qauf.
Import Base Classical.
Import words.
Import string.
Import finite_map.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qag QQ.
Open Scope N_scope.
Section SingleEffect.
Variable allow:mlstring->bool.
Variable writer:mlstring.
Fixpoint single_effect (p:prog 64):bool:=match p with
| Seq a b=>(read_only allow a && single_effect b)||(single_effect a && read_only allow b)
| If _ a b=>single_effect a && single_effect b
| Dec _ _ _ b=>single_effect b
| DecCall _ _ f _ b=>allow f && single_effect b
| Call (Some(None,None)) f _=>allow f || bool_decide(f=writer)
| _=>read_only allow p end.
Context {F:Type} (env:@read_env F allow).




Local Opaque guest_table evaluate read_only.


End SingleEffect.
End Qauf.

Module Qa1m.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN Qag Qce Qa45 QgV QQ QT.

Lemma index_read_only {F}:@preserves_data F (function_body guestFn_precompile_index).
Proof.
apply (@read_only_sound F (grant (strlit "is_zero_bytes") no_reads)).
- apply grant_sound;[apply no_reads_sound|].
apply (read_only_entry no_reads _ _ _ _ zero_lookup_args no_reads_sound);reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma index_declaration:FLOOKUP guest_table (strlit "precompile_index")=
Some([(strlit "addr",One)],(function_body guestFn_precompile_index,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Qa1m.

Module Qbvk.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import Qhb Qc7.
Import Qex QaM9 QbM Qa1m.
Lemma frame_values_preserved {F} (s t:state 64 F):
memory_globals t=memory_globals s ->frame_values s ->frame_values t.
Proof.
intros Fm (ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap);unfold memory_globals in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold gas_cell in *;rewrite Mem,Gl;auto 8.
Qed.
End Qbvk.

Module Qc9W.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import QJ QQ Qag Qce QN.
Open Scope N_scope.

 
Fixpoint needs_call_data (p:prog 64):bool:=match p with
| panLang.Skip|panLang.Return _=>false
| Seq a b=>needs_call_data a || needs_call_data b
| _=>true end.




Section Context.
Context {F:Type} (P:state 64 F->Prop)
(keep:forall s t,memory_globals t=memory_globals s -> P s -> P t)
(allow:mlstring->bool) (env:@read_env F allow).





End Context.
End Qc9W.

Module QO0.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbvk Qc9W Qa1m Qex QaoV QJ Qgw Q0W QT QN QaM9 QQ Qfz QdD QPa Qag Qce QaFj QaF.
Open Scope N_scope.

Local Opaque guest_table.
Definition index_allow:=grant(strlit "precompile_index")no_reads.
Lemma declaration_preserves_call {F} f ps b sh:
FLOOKUP guest_table f=Some(ps,(b,sh)) -> @preserves_data F b -> @preserves_call F f.
Proof.
intros D B vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_ && _)%bool;[injection L as <- _ _;exact B|discriminate L].
Qed.
Lemma index_allow_sound {F}:@read_env F index_allow.
Proof.
apply grant_sound;[exact no_reads_sound|].
exact(declaration_preserves_call _ _ _ _ index_declaration index_read_only).
Qed.








Import Qq2.



Local Opaque constructor_prices guest_table prologue_dispatch.
End QO0.

Module QaAB.
Import asm.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QZ.
Import QhH.
Import QPx QaI Qaq QhC QbM.
Import QpW QaC Qag Qat.
Lemma unmetered_slot {F} (s t:state 64 F) ev rec tail offset:
current_chain s ev rec tail ->separated_records ev rec tail ->offset<280 ->~List.In offset gas_offsets ->
globals t=globals s ->(forall a,a<>(ev+n2w offset)%w ->memory t a=memory s a) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros (Ev & Cur & Chain) Place Bound Unused G Write;destruct(placed_basic _ _ _ Place) as (Room & Head & Stack).
assert(Outer:forall a,outside_live_frame ev a ->a<>(ev+n2w offset)%w) by(intros a Far;exact(separated_live_slot _ _ _ Far Room Bound)).
assert(Cells:chain_footprint ((ev,rec)::tail) (fun a=>a<>(ev+n2w offset)%w)).
{ intros f [<-|In].
- split.
+ intros i I Eq;apply(f_equal w2n) in Eq;assert(i<280) by(cbn [gas_offsets List.In] in I;intuition lia).
cbn [fst] in Eq;rewrite !frame_slot_offset in Eq by lia;apply Unused;replace offset with i by lia;exact I.
+ intros i I;apply Outer;exact(Head i I).
- exact(footprint_implies tail _ _ Outer Stack f In). }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
exact(transport_spill_chain _ _ _ _ _ _ Chain (fun f I=>proj2(Cells f I)) Write).
- exact(total_footprint _ _ _ _ Cells Write).
Qed.
Lemma scalar_slot_store {F} (s t:state 64 F) ev rec tail offset e r:
current_chain s ev rec tail ->separated_records ev rec tail ->offset<280 ->~List.In offset gas_offsets ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
evaluate(Store(gas_addr(strlit "ev")offset)e,s)=(r,t) ->
locals t=locals s /\current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros Ch Place Bound Unused Scalar E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(gas_address_eval s _ ev offset (proj1 Ch)) in E.
destruct(eval s e) as [v|] eqn:V in E;[|injection E as _ <-;auto].
destruct(Scalar v V) as (w & ->);cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
destruct(classical_dec _) in E;injection E as _ <-;[|auto].
split;[reflexivity|];lazymatch goal with |-current_chain ?u _ _ _ /\ _=>apply(unmetered_slot s u ev rec tail offset Ch Place Bound Unused eq_refl) end.
intros a Apart;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End QaAB.

Module QaA2.
Import asm.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QZ.
Import QhH.
Import QPx QaI Qaq QhC QbM.
Import QaC Qag Qat.
Import QaAB Qci QgX Qce Qee QpW Qary.
Definition chain_cap {F} ev rec tail cap (s:state 64 F):=current_chain s ev rec tail /\chain_weight s ((ev,rec)::tail)<=cap.
Definition typed_keys {F} keys (s:state 64 F):=forall k,List.In k keys ->exists w,has_word s k w.
Lemma typed_binding {F} key keys (s t:state 64 F) w:
typed_keys keys s ->typed_keys (key::keys) (set_var key (ValWord w)(set_locals(locals s)t)).
Proof.
intros K x In;destruct(decide(x=key)) as [->|Dif].
- exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct In as [Eq|In];[congruence|];destruct(K x In) as (v & W);exists v;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Definition word_value keys (e:exp 64):bool:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))keys
|panLang.Const _|panLang.Load One _|Op _ _=>true|_=>false end.
Lemma word_value_sound {F} keys (s:state 64 F) e:
typed_keys keys s ->word_value keys e=true ->forall v,eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros K Check v Read;destruct e;cbn [word_value] in Check;try discriminate Check.
- injection Read as <-;eauto.
- destruct v0;try discriminate Check;apply existsb_exists in Check as (x & In & Eq);apply bool_decide_spec in Eq;subst.
destruct(K _ In) as (w & W);cbn [eval] in Read;rewrite W in Read;injection Read as <-;eauto.
- destruct s0;try discriminate Check;exact(scalar_load_word _ _ _ Read).
- exact(op_returns_word _ _ _ _ Read).
Qed.

Section Cap.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64))(cap:N).
Let ok:=@chain_cap F ev rec tail cap.
Lemma cap_transport (s t:state 64 F):memory_globals t=memory_globals s ->ok s ->ok t.
Proof. intros Eq [Ch B];destruct(same_memory_chain s t _ _ _ Eq Ch) as (Ct & W);split;[exact Ct|lia]. Qed.
Hypothesis Place:separated_records ev rec tail.
Definition cap_calls (allow:mlstring->bool):=forall f vs b ls sh (s t:state 64 F) r,allow f=true ->
lookup_code guest_table f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Lemma cap_read_call {f} : @preserves_call F f ->forall vs b ls sh (s t:state 64 F) r,
lookup_code guest_table f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros Pure vs b ls sh s t r L M [Ch B] Run.
pose proof(Pure vs b ls sh L (set_locals ls(dec_clock s)) t r (proj1 M) Run) as Same.
destruct(same_memory_chain s t _ _ _ Same Ch) as (Ct & W);split;[exact Ct|lia].
Qed.
Lemma cap_charge_call vs b ls sh (s t:state 64 F) r:
lookup_code guest_table(strlit "charge_gas")vs=Some(b,(ls,sh)) ->mapped s ->ok s ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros L M [Ch B] Run;unfold lookup_code in L.
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:A in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ T];apply bool_decide_spec in T.
assert(One:exists v,vs=[v]) by(inversion T as [|x y xs ys Eq Tl];subst;inversion Tl;subst;eauto).
destruct One as [v ->];destruct(single_arg_word _ _ T) as (amount & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Ch' & Same);destruct(every_placed_charge st t ev rec tail amount r M Ch' Place eq_refl Run) as (Ct & W);
change(chain_weight st ((ev,rec)::tail)) with (chain_weight s ((ev,rec)::tail)) in W end.
split;[exact Ct|lia].
Qed.
End Cap.
End QaA2.

Module QaBO.
Import asm.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QZ.
Import QhH.
Import QPx QaI Qaq QhC QbM.
Import QaC Qag Qat.
Import QaAB Qci QgX Qce Qee QpW Qary.
Import QaA2 Qb5.
Definition write_field keys offsets (a e:exp 64):=match frame_offset a with Some w=>existsb(fun i=>w2n w=?i)offsets && word_value keys e|None=>false end.
Definition cap_prefix calls keys offsets (p:prog 64):=match p with
|Store a e=>write_field keys offsets a e
|Call(Some(None,None)) f _=>calls f
|_=>false end.
Fixpoint cap_check calls keys offsets (p:prog 64):bool:=match p with
|Dec k One _ b=>cap_check calls (k::keys) offsets b
|DecCall k One f _ b=>calls f && cap_check calls (k::keys) offsets b
|Seq a b=>cap_prefix calls keys offsets a && cap_check calls keys offsets b
|If _ a b=>cap_check calls keys offsets a && cap_check calls keys offsets b
|panLang.Return _|panLang.Skip|Raise _ _=>true
| _=>cap_prefix calls keys offsets p end.
Lemma field_address a off:frame_offset a=Some off ->a=gas_addr(strlit "ev")(w2n off).
Proof.
unfold frame_offset;intros Addr;repeat first [discriminate Addr|match type of Addr with context [if bool_decide ?P then _ else _] =>
destruct(bool_decide P) eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr] end|
match type of Addr with context [match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;unfold gas_addr;rewrite n2w_w2n;reflexivity.
Qed.
Section Check.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64)) (cap:N).
Let ok:=@chain_cap F ev rec tail cap.
Variable calls:mlstring->bool.
Variable offsets:list N.
Hypothesis Place:separated_records ev rec tail.
Hypothesis Off:forall i,List.In i offsets ->i<280 /\~List.In i gas_offsets.
Hypothesis Env:@cap_calls F ev rec tail cap calls.
Ltac move_cap st H:=eapply (cap_transport ev rec tail cap st _);[reflexivity|exact H].
Lemma checked_prefix keys p:cap_prefix calls keys offsets p=true ->forall(s t:state 64 F) r,
mapped s ->typed_keys keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t /\(r=None ->locals t=locals s).
Proof.
destruct p;cbn [cap_prefix];try discriminate.
- intros Q start fin r M K Ch E;unfold write_field in Q;lazymatch type of Q with context[frame_offset ?addr]=>destruct(frame_offset addr) as [off|] eqn:Addr in Q;[pose proof(field_address _ _ Addr) as Eq;subst addr|discriminate Q] end;apply Bool.andb_true_iff in Q as [A S];apply existsb_exists in A as (i & In & Same);apply N.eqb_eq in Same;subst i;set(i:=w2n off) in *.
destruct(Off i In) as (B & Unused);destruct Ch as (Chain & Limit).
destruct(scalar_slot_store start fin ev rec tail i _ r Chain Place B Unused (word_value_sound keys start _ K S) E) as (Loc & Ct & Eq);split;[split;[exact Ct|lia]|auto].
- destruct o as [[[dst|] [handler|]]|];try discriminate.
intros Q start fin r M K Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;split;[move_cap start Ch|discriminate]].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;split;[move_cap start Ch|discriminate]].
destruct(clock start=?0);[injection E as <- <-;split;[move_cap start Ch|discriminate]|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [out u] eqn:B;pose proof(Env _ _ _ _ _ _ _ _ Q L M Ch B) as Cu.
destruct out as [res|];[destruct res|];try solve[injection E as <- <-;split;[move_cap u Cu|discriminate]].
destruct(negb _) in E;injection E as <- <-;split;try (move_cap u Cu);auto;discriminate.
Qed.
Theorem cap_check_sound p:forall keys,cap_check calls keys offsets p=true ->forall(s t:state 64 F) r,
mapped s ->typed_keys keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t.
Proof.
induction p;intros keys Q start fin r M K Ch E;try solve[exact(proj1(checked_prefix keys _ Q start fin r M K Ch E))].
all:try solve[lazymatch type of E with evaluate(?pc,_)=_=>pose proof(read_only_sound _ no_reads_sound pc eq_refl start fin r (proj1 M) E) as Same;exact(cap_transport ev rec tail cap start fin Same Ch) end].
- destruct s;cbn [cap_check cap_prefix] in Q;try discriminate;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval start e) as [v|];[|injection E as _ <-;exact Ch];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as _ <-;exact Ch].
destruct v as [[w]| | ];try discriminate S.
destruct(evaluate(p,_)) as [out u] eqn:B;injection E as <- <-.
lazymatch type of B with evaluate(_,?st)=_=>assert(Cs:ok st) by(move_cap start Ch);
pose proof(IHp _ Q st u out M (typed_binding _ _ start start w K) Cs B) as Cu;move_cap u Cu end.
- cbn [cap_check] in Q;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start)) as [out u] eqn:B;destruct(checked_prefix _ _ A start u out M K Ch B) as (Cu & Loc).
destruct out;[injection E as _ <-;exact Cu|];refine(IHp2 keys D u fin r (mapped_preserved _ _ _ _ B M) _ Cu E).
intros k In;destruct(K k In) as (w & W);exists w;unfold has_word;rewrite Loc;auto.
- cbn [cap_check] in Q;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval start e) as [[[w]| | ]|];try solve[injection E as _ <-;exact Ch].
destruct(negb _);[exact(IHp1 keys A _ _ _ M K Ch E)|exact(IHp2 keys D _ _ _ M K Ch E)].
- destruct s;cbn [cap_check cap_prefix] in Q;try discriminate;apply Bool.andb_true_iff in Q as [A D].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as _ <-;exact Ch].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as _ <-;exact Ch].
destruct(clock start=?0);[injection E as _ <-;move_cap start Ch|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [out u] eqn:B;pose proof(Env _ _ _ _ _ _ _ _ A L M Ch B) as Cu.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;move_cap u Cu].
destruct(_ && _)%bool eqn:S;[apply Bool.andb_true_iff in S as [S _];apply bool_decide_spec in S|injection E as _ <-;move_cap u Cu].
destruct v as [[w]| | ];try discriminate S.
destruct(evaluate(p,_)) as [o y] eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?st)=_=>assert(Cs:ok st) by(move_cap u Cu);
pose proof(IHp _ D st y o (mapped_preserved _ _ _ _ B M) (typed_binding _ _ start u w K) Cs Y) as Cy;move_cap y Cy end.
Qed.
End Check.
End QaBO.

Module Q1A.
Import asm.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QZ.
Import QhH.
Import QPx QaI Qaq QhC QbM.
Import QaC Qag Qat.
Import QaAB Qci QgX Qce Qee QpW Qary.
Import QaA2.
Definition arithmetic_reads:=grant (strlit "words_of")(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)).
Lemma arithmetic_read_env {F}:@read_env F arithmetic_reads.
Proof.
assert(A:@preserves_call F(strlit "add_sat")).
{ apply(read_only_entry no_reads _ [(strlit "a",One);(strlit "b",One)] (function_body guestFn_add_sat) One);[vm_compute;reflexivity|exact no_reads_sound|reflexivity]. }
assert(E1:@read_env F(grant(strlit "add_sat")no_reads)) by(apply grant_sound;[exact no_reads_sound|exact A]).
assert(B:@preserves_call F(strlit "ceil32")).
{ apply(read_only_entry (grant(strlit "add_sat")no_reads) _ [(strlit "v",One)] (function_body guestFn_ceil32) One);[vm_compute;reflexivity|exact E1|reflexivity]. }
assert(E2:@read_env F(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads))) by(apply grant_sound;assumption).
unfold arithmetic_reads;apply grant_sound;[exact E2|].
apply(read_only_entry (grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)) _ [(strlit "n",One)] (function_body guestFn_words_of) One);[vm_compute;reflexivity|exact E2|reflexivity].
Qed.
Definition metered_arithmetic:=grant(strlit "charge_gas")arithmetic_reads.
Lemma metered_arithmetic_sound {F} ev rec tail cap:separated_records ev rec tail ->
@cap_calls F ev rec tail cap metered_arithmetic.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold metered_arithmetic,grant in A.
destruct(decide _) as [<-|Other].
- exact(cap_charge_call ev rec tail cap Place vs b ls sh s t r L M Ch Run).
- exact(cap_read_call ev rec tail cap (arithmetic_read_env f A) vs b ls sh s t r L M Ch Run).
Qed.
End Q1A.

Module QaBP.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl Qbz QbD.
Import Qauf QO0 QPa Qee.
Import QaoV Qce.
Fixpoint precompile_target p (plan:pre_plan p) idx:option mlstring:=match plan with
|Last _=>None|Arm i f _ rest=>if word_cmp Equal idx i then Some f else precompile_target _ rest idx end.
Fixpoint pure_fallback p (plan:pre_plan p):bool:=match plan with Last q=>read_only no_reads q|Arm _ _ _ rest=>pure_fallback _ rest end.
End QaBP.

Module QbGk.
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
Import Qlj QdQ QU QN Qu4 QuA Qbpg QdD Qg3 QcE QaF QT QQ Qhv Qq2 QaN.
Open Scope N_scope.

Import asm.
Import QsG Qbvb Qbph QaM QaZW QbQ.
Import Qbvc Qji Qab Qfz Qw3 Qajj Qtv.
Definition outer_step (p:prog 64):=match p with Seq (Assign Local _ _) (Dec k _ _ _)=>bool_decide(k=strlit "ujn")|_=>false end.
Fixpoint outer_visit (p:prog 64) : option (prog 64) := match p with
|While _ b=>if outer_step b then Some p else outer_visit b
|Seq a b|If _ a b=>match outer_visit a with Some v=>Some v|None=>outer_visit b end
|Dec _ _ _ b|DecCall _ _ _ _ b=>outer_visit b|_=>None end.
Definition outer_loop:=match outer_visit (function_body guestFn_divmnu) with Some p=>p|_=>panLang.Skip end.
Definition outer_decls:=match outer_loop with While _ (Seq _ d)=>d|_=>panLang.Skip end.
Example outer_shape : outer_loop=While (positive_guard (strlit "j")) (Seq (subtract_one(strlit "j")) outer_decls).
Proof. reflexivity. Qed.


Definition outer_body_price n:=1+(statement_steps(subtract_one(strlit "j"))+declaration_work outer_decls n).
Lemma outer_body_sound {F} n : corrected_region_price=Some n ->
@fine_budget F statement_steps (Seq (subtract_one(strlit "j")) outer_decls) (outer_body_price n).
Proof.
intros Price s r t k M E ok W.
refine (seq_after_work s _ _ (statement_steps(subtract_one(strlit "j"))) _ _ _ r t k E ok W).
- intros out fin v;apply (normal_quote_sound _ division_fine_seed_sound (subtract_one(strlit "j")) _ eq_refl s out fin v M).
- intros u Run;apply declaration_work_sound.
pose proof (mapped_preserved _ _ _ _ Run M) as U.
cbn [outer_decls outer_loop outer_visit outer_step function_body guestFn_divmnu body after_declarations];
intros a _ b _ c _ q _ rh _.
intros out fin v;apply (corrected_region_sound n Price (set_var (strlit "rhat") rh (set_var (strlit "qhat") q (set_var (strlit "ujn2") c (set_var (strlit "ujn1") b (set_var (strlit "ujn") a u))))) out fin v U).
Qed.
Definition revised_extra g p:=if outer_step p then option_map (fun n=>
(statement_steps(While g p)+outer_body_price n)*word_iterations) corrected_region_price
else division_loop_extra 2 g p.
Definition revised_division_work:=normal_quote_using revised_extra division_fine_seed (function_body guestFn_divmnu).
Lemma outer_price_sound {F} extra :
revised_extra (positive_guard (strlit "j")) (Seq (subtract_one(strlit "j")) outer_decls)=Some extra ->
@fine_budget F statement_steps outer_loop (statement_steps outer_loop+extra).
Proof.
unfold revised_extra;change (outer_step (Seq (subtract_one(strlit "j")) outer_decls)) with true.
destruct corrected_region_price as [n|] eqn:Price;[intros [= <-]|discriminate].
rewrite outer_shape;apply countdown_work_cap;[reflexivity|apply outer_body_sound,Price].
Qed.
Lemma revised_loops {F}:@loop_obligations revised_extra F (function_body guestFn_divmnu).
Proof.
cbv [function_body guestFn_divmnu body];cbn [loop_obligations];repeat split.
all:first [exact (@outer_price_sound F)|unfold revised_extra;apply division_loop_rule;[division_obligations|division_iterations]].
Qed.
Theorem revised_division_sound {F} n : revised_division_work=Some n ->
@fine_budget F statement_steps (function_body guestFn_divmnu) n.
Proof. apply normal_quote_using_sound;[apply division_fine_seed_sound|apply revised_loops]. Qed.
Example revised_divider_checked :
revised_division_work=Some 32326824860103683439012061490490577518825.
Proof. vm_compute;reflexivity. Qed.



Import Qgw QrC QrV QbO.
Definition divider_seed:summary_map:=FEMPTY |+ (strlit "divmnu",32326824860103683439012061490490577518825).
Lemma divider_seed_sound {F}:@normal_env F (normal_lookup divider_seed).
Proof.
assert (D:FLOOKUP guest_table (strlit "divmnu")=Some(map (fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"],(function_body guestFn_divmnu,One))) by (vm_compute;reflexivity).
refine (@put_body_bound F _ _ _ _ _ _ _ D (revised_division_sound _ revised_divider_checked)).
intros f args p sh n L Q;apply (normal_seed_sound _ _ _ _ _ L);unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
Definition divider_names:=map strlit ["trap_with";"scratch_alloc";"memcpy";"stack_pop";"charge_gas";"stack_push";"pc_add";"u256_lt";"u256_to_digits";"digits_to_u256";
"digits_divmod";"u256_divmod";"u256_div";"op_div";"u256_mod";"op_mod";"u256_neg";"u256_abs";"u256_sdiv";"u256_smod";"op_sdiv";"op_smod"].
Definition divider_prices:=List.fold_left add_normal divider_names divider_seed.
Lemma divider_prices_sound {F}:@normal_env F (normal_lookup divider_prices).
Proof.
unfold divider_prices;generalize (@divider_seed_sound F);generalize divider_seed;induction divider_names as [|f rest IH];intros m S;[exact S|apply IH,add_normal_sound,S].
Qed.
End QbGk.

Module Qb1X.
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
Import Qlj QdQ QU QN Qu4 QuA Qbpg QdD Qg3 QcE QaF QT QQ Qhv Qq2 QaN.
Open Scope N_scope.

Import asm.
Import QsG Qbvb Qbph QaM QaZW QbQ.
Import Qbvc Qji Qab Qfz Qw3 Qajj Qtv.
Import QbGk Qvy Qbd8.
Local Opaque evaluate.
Definition count_expr:exp 64:=Op Add [Op Sub [local_arg "m";local_arg "n"];panLang.Const(n2w 1)].
Definition init_outer:prog 64:=Assign Local (strlit "j") count_expr.
Definition packed_inputs {F} (s:state 64 F) (m n:word 64):=
mapped s /\ has_word s (strlit "m") m /\ has_word s (strlit "n") n.
Definition input_work {F} (p:prog 64) m n price:=forall s:state 64 F,packed_inputs s m n -> Qfz.work_at s p price.

Lemma count_initial {F} (s t:state 64 F) m n :
has_word s (strlit "m") m -> has_word s (strlit "n") n ->
evaluate(init_outer,s)=(None,t) -> has_word t (strlit "j") ((m-n)+n2w 1)%w.
Proof.
intros M Nw E;destruct (assignment_state _ _ _ _ E) as (x & X & ->).
cbn [count_expr local_arg eval extra.OPT_MMAP] in X;rewrite M,Nw in X.
change (Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some x) in X;rewrite (proj1 WORD_ADD_0) in X;injection X as <-.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma count_value (m n:word 64):w2n n<=w2n m -> w2n m+1<dimword 64 ->
w2n ((m-n)+n2w 1)%w=w2n m-w2n n+1.
Proof.
intros A B;change(w2n m+1<18446744073709551616) in B;unfold word_add;rewrite w2n_n2w,word_sub_w2n by (apply WORD_LS;exact A).
change (w2n(n2w 1:word 64)) with 1;rewrite N.mod_small;[reflexivity|change (w2n m-w2n n+1<18446744073709551616);lia].
Qed.
Definition packed_loop_price m n :=statement_steps outer_loop+
(statement_steps outer_loop+outer_body_price 1752440687144141325498)*(m-n+1).
Lemma initialized_outer {F} (s t:state 64 F) m n :
packed_inputs s m n -> w2n n<=w2n m -> w2n m+1<dimword 64 -> evaluate(init_outer,s)=(None,t) ->
Qfz.work_at t outer_loop (packed_loop_price (w2n m) (w2n n)).
Proof.
intros (Map & M & Nw) A B Init;pose proof (count_initial s t m n M Nw Init) as J.
intros r z k Run NT W;unfold packed_loop_price;rewrite outer_shape in *.
rewrite <-(count_value m n A B),<-(ordered_index_word w2n _ _ _ J).
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st (strlit "j")) (outer_body_price 1752440687144141325498));
[|exact (conj (mapped_preserved _ _ _ _ Init Map) eq_refl)|exact Run|exact NT|exact W].
intros st j v res u [S ->] G nz clk Step ok;split.
- intros h H;exact (outer_body_sound _ region_price_checked (dec_clock st) res u h S Step ok H).
- destruct (positive_guard_word _ _ _ G nz) as (w & Slot & Pos).
rewrite (ordered_index_word _ _ _ _ Slot);destruct res as [res|];[destruct res|];try exact Pos.
all:pose proof (countdown_running (strlit "j") outer_decls (dec_clock st) u w _ eq_refl Slot Step ltac:(auto)) as After;
exists (ordered_index w2n u (strlit "j"));split;
[rewrite (ordered_index_word _ _ _ _ After),word_sub_w2n;[change (w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change (1<=w2n w);lia]
|split;[exact (mapped_preserved _ _ _ _ Step S)|reflexivity]].
Qed.

Definition simple_quote:=normal_quote_using (division_loop_extra 2) division_fine_seed.
Definition is_outer_start (p:prog 64):=match p with Seq _ (Seq (While _ b) _)=>outer_step b|_=>false end.
Definition outer_suffix:=match function_body guestFn_divmnu with
|Dec _ _ _ (Dec _ _ _ (Seq _ long))=>
let fix tail (p:prog 64):=if is_outer_start p then match p with Seq _ (Seq _ b)=>b|_=>panLang.Skip end
else match p with Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>tail b|_=>panLang.Skip end in tail long
|_=>panLang.Skip end.
Definition outer_start:=Seq init_outer (Seq outer_loop outer_suffix).
Definition start_price m n tail:=1+(statement_steps init_outer+(1+(packed_loop_price m n+tail))).
Lemma start_sound {F} m n tail : w2n n<=w2n m -> w2n m+1<dimword 64 ->
@fine_budget F statement_steps outer_suffix tail -> @input_work F outer_start m n (start_price (w2n m) (w2n n) tail).
Proof.
intros Le Cap Tail s Inp;destruct Inp as (M & A & B);apply seq_after_work.
- intros r t k;apply (normal_quote_sound _ division_fine_seed_sound init_outer _ eq_refl s r t k M).
- intros u E;apply seq_after_work.
+ exact (initialized_outer s u m n (conj M (conj A B)) Le Cap E).
+ intros z L r t k;apply (Tail z r t k (mapped_preserved _ _ _ _ L (mapped_preserved _ _ _ _ E M))).
Qed.
Definition fresh_length k:=negb (bool_decide (k=strlit "m") || bool_decide (k=strlit "n")).
Lemma restore_lengths {F} (s t:state 64 F) k v m n : fresh_length k=true -> packed_inputs s m n -> mapped t ->
packed_inputs (set_var k v (set_locals(locals s)t)) m n.
Proof.
intros Good (Map & A & B) Mt;split;[exact Mt|].
unfold fresh_length in Good;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as [Km Kn].
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;destruct (decide _) as [Same|Diff];try assumption;subst;rewrite (proj2(bool_decide_spec _) eq_refl) in *;discriminate.
Qed.
Lemma seq_length_work {F} p tail m n a b :
framed (strlit "m") p=true -> framed (strlit "n") p=true ->
@fine_budget F statement_steps p a -> @input_work F tail m n b ->
@input_work F (Seq p tail) m n (1+(a+b)).
Proof.
intros Mfr Nfr Paid Tail s (M & A & B);apply seq_after_work.
- intros r t k;exact (Paid s r t k M).
- intros u E;apply Tail;split;[exact (mapped_preserved _ _ _ _ E M)|].
unfold has_word;rewrite (framed_sound _ _ Mfr _ _ _ E Logic.I),(framed_sound _ _ Nfr _ _ _ E Logic.I);auto.
Qed.
Lemma dec_length_work {F} k sh e tail m n b :
fresh_length k=true -> @input_work F tail m n b ->
@input_work F (Dec k sh e tail) m n (statement_steps (Dec k sh e tail)+b).
Proof.
intros Fresh Tail s Inputs r t j E ok W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V z o h;apply Tail;exact (restore_lengths s s k v m n Fresh Inputs (proj1 Inputs)).
Qed.
Lemma bind_length_work {F} k sh f args tail m n a b :
fresh_length k=true -> division_fine_seed f=Some a -> @input_work F tail m n b ->
@input_work F (DecCall k sh f args tail) m n (statement_steps (DecCall k sh f args tail)+(a+b)).
Proof.
intros Fresh Price Tail s Inputs;apply (declaration_work_with_locals _ _ _ _ _ a b s (fun _=>True));[exact (proj1 Inputs)| |].
- intros ps p rt ls L;split;[|auto];intros r t h;exact (division_fine_seed_sound _ _ _ _ _ L Price (set_locals ls (dec_clock s)) r t h (proj1 Inputs)).
- intros u v Map _;apply Tail;exact (restore_lengths s u k v m n Fresh Inputs Map).
Qed.
Fixpoint packed_quote m n (p:prog 64):option N:=
if is_outer_start p then option_map (start_price m n) (simple_quote outer_suffix) else
match p with
|Seq a b=>prefix_grade 1 (sum_grades (simple_quote a) (packed_quote m n b))
|Dec _ _ _ b=>prefix_grade (statement_steps p) (packed_quote m n b)
|DecCall _ _ f _ b=>prefix_grade (statement_steps p) (sum_grades (division_fine_seed f) (packed_quote m n b))
|_=>None end.

Fixpoint spine_checks {F} (p:prog 64) : Prop :=
if is_outer_start p then p=outer_start /\ @loop_obligations (division_loop_extra 2) F outer_suffix else
match p with
|Seq a b=>framed (strlit "m") a=true /\ framed (strlit "n") a=true /\
@loop_obligations (division_loop_extra 2) F a /\ @spine_checks F b
|Dec k _ _ b|DecCall k _ _ _ b=>fresh_length k=true /\ @spine_checks F b
|_=>False end.
Lemma packed_quote_sound {F} m n p price : w2n n<=w2n m -> w2n m+1<dimword 64 ->
@spine_checks F p -> packed_quote (w2n m) (w2n n) p=Some price -> @input_work F p m n price.
Proof.
intros Le Cap;revert price;induction p;intros price C Q;cbn [spine_checks] in C;cbn [packed_quote] in Q;
match type of C with context [if is_outer_start ?cmd then _ else _]=>destruct (is_outer_start cmd) eqn:Mark end;
try solve [destruct C as (Eq & Checks);rewrite Eq;
destruct (simple_quote outer_suffix) as [b|] eqn:T;[injection Q as <-|discriminate];
apply start_sound;[exact Le|exact Cap|exact (normal_quote_using_sound _ _ division_fine_seed_sound _ _ Checks T)]];try contradiction.
- destruct C as (Fresh & Chk);destruct (packed_quote _ _ p) as [b|] eqn:B;[injection Q as <-|discriminate].
apply dec_length_work;[exact Fresh|apply IHp;[exact Chk|reflexivity]].
- destruct C as (M & Nw & Chk & Rest);destruct (simple_quote p1) as [a|] eqn:A,(packed_quote _ _ p2) as [b|] eqn:B;try discriminate.
injection Q as <-;apply seq_length_work;[exact M|exact Nw|exact (normal_quote_using_sound _ _ division_fine_seed_sound _ _ Chk A)|apply IHp2;[exact Rest|reflexivity]].
- destruct C as (Fresh & Rest);match type of Q with context [division_fine_seed ?f]=>destruct (division_fine_seed f) as [a|] eqn:A end;destruct (packed_quote _ _ p) as [b|] eqn:B;try discriminate.
injection Q as <-;apply bind_length_work;[exact Fresh|exact A|apply IHp;[exact Rest|reflexivity]].
Qed.
Lemma packed_spine_checked {F}:@spine_checks F (function_body guestFn_divmnu).
Proof.
cbv [function_body guestFn_divmnu body];cbn [spine_checks is_outer_start outer_step];repeat split;
first [reflexivity|division_obligations|unfold outer_suffix;cbn [function_body guestFn_divmnu body is_outer_start outer_step];division_obligations].
Qed.

Definition limb_counts:list N:=[0;1;2;3;4;5;6;7;8].
Lemma limb_counts_cover n:n<=8 -> List.In n limb_counts.
Proof. cbn [limb_counts List.In];lia. Qed.
Definition packed_divider_cap:=39660499759751141272831.
Definition checked_packed_prices:=forallb (fun m=>forallb (fun n=> if n<=?m then
match packed_quote m n (function_body guestFn_divmnu) with Some price=>price<=?packed_divider_cap|_=>false end
else true) limb_counts) limb_counts.
Example packed_prices_checked:checked_packed_prices=true.
Proof. vm_compute;reflexivity. Qed.
Theorem packed_divider_sound {F} (s:state 64 F) m n :
packed_inputs s m n -> w2n n<=w2n m -> w2n m<=8 ->
Qfz.work_at s (function_body guestFn_divmnu) packed_divider_cap.
Proof.
intros Inputs Le Cap;pose proof packed_prices_checked as Check;unfold checked_packed_prices in Check.
apply forallb_forall with (x:=w2n m) in Check;[|apply limb_counts_cover;lia].
apply forallb_forall with (x:=w2n n) in Check;[|apply limb_counts_cover;lia].
rewrite (proj2(N.leb_le _ _) Le) in Check.
destruct (packed_quote _ _ _) as [p|] eqn:Price;[apply N.leb_le in Check|discriminate].
intros r t k E NT W;pose proof (packed_quote_sound m n _ p Le ltac:(change(w2n m+1<18446744073709551616);lia) packed_spine_checked Price s Inputs r t k E NT W);lia.
Qed.

Import QJ.
End Qb1X.

Module QzJ.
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
Import Qlj QdQ QU QN Qu4 QuA Qbpg QdD Qg3 QcE QaF QT QQ Qhv Qq2 QaN.
Open Scope N_scope.

Import asm.
Import QsG Qbvb Qbph QaM QaZW QbQ.
Import Qbvc Qji Qab Qfz Qw3 Qajj Qtv.
Import QbGk Qvy Qbd8.
Import Qb1X QId QJ QAI QgH Qgw.
Local Opaque evaluate guest_table.
Lemma actual_binding {F} (s:state 64 F) key sh f args tail a b :
(forall p ls rt,entry_call s f args p ls rt ->
let entry:=set_locals ls (dec_clock s) in
Qfz.work_at entry p a /\
forall value mid,evaluate(p,entry)=(Some(panSem.Return value),mid) ->
Qfz.work_at (set_var key value (set_locals(locals s)mid)) tail b) ->
Qfz.work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros Paid r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection W as <-;lia].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection W as <-;lia].
destruct (clock s=?0) eqn:C;[injection W as <-;lia|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call s f args pc ls rt) by (exists vs;auto).
destruct (Paid pc ls rt Entry) as (Body & Tail).
set (st:=set_locals ls (dec_clock s)) in *;destruct (evaluate(pc,st)) as [out u] eqn:R.
assert (Ok:out<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps pc st) as (j & J);rewrite J in W.
pose proof (Body _ _ _ R Ok J) as BP;destruct out as [exit|];[destruct exit|];try solve [injection W as <-;lia].
destruct (_ && _)%bool;[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry]=>set (next:=entry) in * end.
destruct (source_work_total statement_steps tail next) as (h & H);rewrite H in W.
destruct (evaluate(tail,next)) as [res z] eqn:T;injection E as <- _.
pose proof (Tail _ _ eq_refl _ _ _ T Nt H);injection W as <-;lia.
Qed.
Definition scan_charge k ptr len p a b:=statement_steps(length_bind k ptr len p)+(a+b).
Lemma scan_with_result {F} (s:state 64 F) key ptr len p (count:word 64) b :
mapped s -> eval s len=Some(ValWord count) -> w2n count<=8 ->
(forall (mid:state 64 F) w, mapped mid -> w2n w<=w2n count ->
Qfz.work_at (set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) p b) ->
Qfz.work_at s (length_bind key ptr len p) (scan_charge key ptr len p 183 b).
Proof.
intros M Read Cap Tail;apply actual_binding;intros pc ls rt Entry st.
destruct (digits_length_entry s _ _ _ _ _ _ (proj1 M) Read Entry) as (-> & Slot).
split;[intros r t k E ok W;pose proof (digits_length_work st t count r k Slot E ok W);lia|].
intros v u E;destruct (digits_length_result st u count v Slot E) as (w & -> & B);apply Tail;[exact (mapped_preserved _ st u _ E M)|exact B].
Qed.
Definition compare_lengths {F} (s:state 64 F) (mm n:word 64):=mapped s /\ has_word s (strlit "mm") mm /\ has_word s (strlit "n") n.
Lemma priced_divide_call {F} (s:state 64 F) mm n :
compare_lengths s mm n -> w2n n<=w2n mm -> w2n mm<=8 ->
Qfz.work_at s divide_call (statement_steps divide_call+packed_divider_cap).
Proof.
intros (Map & MM & Nw) Le Cap;apply discard_call_work;intros vs pc ls rt A L.
destruct (divide_arguments s n mm vs Nw MM A) as (q & r & u & v & ->).
assert (D:FLOOKUP guest_table (strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by (vm_compute;reflexivity).
rewrite (proj1 Map) in L;destruct (division_lookup _ _ _ _ _ _ _ _ _ _ _ D L) as (-> & DM & DN).
exact (packed_divider_sound (set_locals ls (dec_clock s)) mm n (conj Map (conj DM DN)) Le Cap).
Qed.

Definition wrapper_quote:=normal_quote (normal_lookup divider_prices).
Definition clear_q:=match scan_suffix with Dec _ _ _ (Seq a _)=>a|_=>panLang.Skip end.
Definition reset_i:=match division_tail with Seq a _=>a|_=>panLang.Skip end.
Definition clear_r:=match division_tail with Seq _ (Seq a _)=>a|_=>panLang.Skip end.
Example scan_blocks : scan_suffix=Dec (strlit "i") One (panLang.Const(n2w 0))
(Seq clear_q (Seq shorter (Seq reset_i (Seq clear_r (Seq divide_call finish_digits))))).
Proof. reflexivity. Qed.
Lemma same_lengths {F} p (s t:state 64 F) mm n : framed (strlit "mm") p=true -> framed (strlit "n") p=true ->
compare_lengths s mm n -> evaluate(p,s)=(None,t) -> compare_lengths t mm n.
Proof.
intros A B (Map & M & Nw) E;split;[exact (mapped_preserved _ _ _ _ E Map)|].
unfold has_word;rewrite (framed_sound _ _ A _ _ _ E Logic.I),(framed_sound _ _ B _ _ _ E Logic.I);auto.
Qed.
Lemma wrapper_price_at {F} (s:state 64 F) p k : wrapper_quote p=Some k -> mapped s -> Qfz.work_at s p k.
Proof. intros Q M r t h;exact (normal_quote_sound _ divider_prices_sound _ _ Q s r t h M). Qed.
Lemma shorter_falls {F} (s t:state 64 F) mm n : compare_lengths s mm n ->
evaluate(shorter,s)=(None,t) -> t=s /\ w2n n<=w2n mm.
Proof.
intros (_ & M & Nw) E;rewrite evaluate_eqn in E;cbn [shorter evaluate_body below local_arg eval] in E;rewrite M,Nw in E.
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;destruct (N.ltb_spec (w2n mm) (w2n n)).
- change (evaluate(panLang.Call None (strlit "digits_to_u256") [local_arg "u"],s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[|discriminate].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate];destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[o|] z];[destruct o|];try discriminate;destruct (negb _) in E;discriminate.
- change (evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto.
Qed.
Definition call_and_finish:=1+((statement_steps divide_call+packed_divider_cap)+46).
Definition after_guard_price:=1+(2+(1+(132+call_and_finish))).
Definition scan_suffix_price:=2+(1+(260+(1+(50+after_guard_price)))).
Local Opaque packed_divider_cap divider_prices.
Lemma scan_suffix_sound {F} (s:state 64 F) mm n :
compare_lengths s mm n -> w2n mm<=8 -> Qfz.work_at s scan_suffix scan_suffix_price.
Proof.
intros (Map & M & Nw) Cap;rewrite scan_blocks;intros r t k E NT W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V rstate out cost;set (u:=set_var (strlit "i") v s).
assert (U:compare_lengths u mm n) by (split;[exact Map|];unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
refine (seq_after_work u _ _ 260 _ (wrapper_price_at u clear_q 260 eq_refl Map) _ out rstate cost).
intros z Q;pose proof (same_lengths clear_q u z mm n eq_refl eq_refl U Q) as Z.
apply (seq_after_work z _ _ 50 after_guard_price (wrapper_price_at z shorter 50 eq_refl (proj1 Z))).
intros zz Fall;destruct (shorter_falls z zz mm n Z Fall) as (-> & Le).
apply (seq_after_work z _ _ 2 _ (wrapper_price_at z reset_i 2 eq_refl (proj1 Z))).
intros y Reset;pose proof (same_lengths reset_i z y mm n eq_refl eq_refl Z Reset) as Y.
apply (seq_after_work y _ _ 132 call_and_finish (wrapper_price_at y clear_r 132 eq_refl (proj1 Y))).
intros w Clear;pose proof (same_lengths clear_r y w mm n eq_refl eq_refl Y Clear) as I.
apply (seq_after_work w _ _ _ 46 (priced_divide_call w mm n I Le Cap)).
intros fin Divide;exact (wrapper_price_at fin finish_digits 46 eq_refl (mapped_preserved _ _ _ _ Divide (proj1 I))).
Qed.
Definition pair_price:=scan_charge "n" "v" (panLang.Const(n2w 8))
(length_bind "mm" "u" (local_arg "m") scan_suffix) 183
(scan_charge "mm" "u" (local_arg "m") scan_suffix 183 scan_suffix_price).
Lemma scan_pair_sound {F} (s:state 64 F) m : mapped s -> has_word s (strlit "m") m -> w2n m<=8 ->
Qfz.work_at s scan_pair pair_price.
Proof.
intros Map M Cap;apply (scan_with_result s _ _ _ _ (n2w 8));[exact Map|reflexivity|reflexivity|].
intros mid n Md Ncap;set (u:=set_var (strlit "n") (ValWord n) (set_locals(locals s)mid)).
assert (Read:eval u (local_arg "m")=Some(ValWord m)) by
(unfold u,local_arg;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
apply (scan_with_result u _ _ _ _ m);[exact Md|exact Read|exact Cap|].
intros z mm Mz Len;apply (scan_suffix_sound _ mm n);[|lia].
split;[exact Mz|];unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Definition pack_digits:prog 64:=panLang.Call (Some(None,None)) (strlit "u256_to_digits") [local_arg "v";local_arg "d"].


Definition wrapper_cap:=declaration_work scan_body (1+(75+pair_price)).
Lemma packed_wrapper {F} (s:state 64 F) m : mapped s -> has_word s (strlit "m") m -> w2n m<=8 ->
Qfz.work_at s scan_body wrapper_cap.
Proof.
intros Map M Cap;apply declaration_work_sound.
cbn [scan_body function_body guestFn_digits_divmod body after_declarations];intros q _ r _ v _.
set (u:=set_var (strlit "v") v (set_var (strlit "r") r (set_var (strlit "q") q s))).
apply (seq_after_work u pack_digits scan_pair 75 pair_price (wrapper_price_at u pack_digits 75 eq_refl Map)).
intros z Run;apply (scan_pair_sound z m (mapped_preserved _ _ _ _ Run (Map:mapped u)));[|exact Cap].
unfold has_word;rewrite (framed_sound (strlit "m") pack_digits eq_refl _ _ _ Run Logic.I).
unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M.
Qed.

Import QrC QbO.
Definition packed_binding_site (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Fixpoint u256_quote (p:prog 64) :option N:=
match p with
|Seq a b=>prefix_grade 1 (sum_grades (wrapper_quote a) (u256_quote b))
|Dec _ _ _ b=>prefix_grade (statement_steps p) (u256_quote b)
|DecCall _ _ f _ b=>prefix_grade (statement_steps p)
(if packed_binding_site p then sum_grades (Some wrapper_cap) (wrapper_quote b)
else sum_grades (normal_lookup divider_prices f) (u256_quote b))
|_=>wrapper_quote p end.

Definition packed_decl : FLOOKUP guest_table (strlit "digits_divmod")=
Some(scan_params,(scan_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma literal_packed_bind {F} key sh p b:wrapper_quote p=Some b ->
@fine_budget F statement_steps (DecCall key sh (strlit "digits_divmod") packed_args p)
(statement_steps(DecCall key sh (strlit "digits_divmod") packed_args p)+(wrapper_cap+b)).
Proof.
intros Tail s r t k M;refine (actual_binding s _ _ _ _ _ _ _ _ r t k);intros pc ls rt (args & A & L & _) st.
destruct (packed_values s args A) as (u & d & ->);rewrite (proj1 M) in L.
destruct (scan_lookup _ _ _ _ _ _ _ _ packed_decl L) as (-> & Len).
split;[exact (packed_wrapper st (n2w 8) M Len ltac:(reflexivity))|].
intros v z E;apply wrapper_price_at;[exact Tail|exact (mapped_preserved _ st z _ E M)].
Qed.
Fixpoint literal_sites (p:prog 64):Prop:=match p with
|Seq _ b|Dec _ _ _ b=>literal_sites b
|DecCall _ _ f args b=>if packed_binding_site p then f=strlit "digits_divmod" /\ args=packed_args else literal_sites b
|_=>True end.
Lemma u256_quote_sound {F} p n : literal_sites p -> u256_quote p=Some n -> @fine_budget F statement_steps p n.
Proof.
revert n;induction p;intros price Check Q;cbn [u256_quote] in Q;
try solve [apply normal_quote_sound with (callee:=normal_lookup divider_prices);[exact divider_prices_sound|exact Q]].
- destruct (u256_quote p) as [n|] eqn:N;[injection Q as <-|discriminate].
intros st r t k M E NT W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V u o h;exact (IHp n Check eq_refl (set_var m v st) o u h M).
- destruct (wrapper_quote p1) as [a|] eqn:A,(u256_quote p2) as [b|] eqn:B;try discriminate.
injection Q as <-;intros st r t k M;refine (seq_after_work st _ _ _ _ (wrapper_price_at st p1 a A M) _ r t k).
intros u Run o fin h;exact (IHp2 b Check eq_refl u o fin h (mapped_preserved _ _ _ _ Run M)).
- cbn [literal_sites] in Check;destruct (packed_binding_site _) eqn:Is in Check,Q.
+ destruct Check as (-> & ->);destruct (wrapper_quote p) as [b|] eqn:B;[injection Q as <-|discriminate].
apply literal_packed_bind,B.
+ destruct (normal_lookup divider_prices m0) as [a|] eqn:A,(u256_quote p) as [b|] eqn:B;try discriminate Q.
injection Q as <-;intros st r t k M;refine (declaration_work_with_locals _ _ _ _ _ a b st (fun _=>True) M _ _ r t k).
* intros ps pc rt ls D;split;[|auto];intros o u h;exact (divider_prices_sound _ _ _ _ _ D A (set_locals ls (dec_clock st)) o u h M).
* intros u v Map _ o fin h;exact (IHp b Check eq_refl (set_var m v (set_locals(locals st)u)) o fin h Map).
Qed.
Definition u256_packed_price:=u256_quote (function_body guestFn_u256_divmod).
Example u256_sites_checked:literal_sites (function_body guestFn_u256_divmod).
Proof. repeat split;reflexivity. Qed.
Definition packed_summary:summary_map:=FEMPTY |+ (strlit "u256_divmod",39660499759751141276386).
Example u256_price_checked:u256_packed_price=Some 39660499759751141276386.
Proof. vm_compute;reflexivity. Qed.
Definition packed_dispatch_table:=List.fold_left add_normal divider_names packed_summary.
Lemma packed_dispatch_table_sound {F}:@normal_env F (normal_lookup packed_dispatch_table).
Proof.
assert (D:FLOOKUP guest_table (strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(function_body guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One]))) by (vm_compute;reflexivity).
assert (Seed:@normal_env F (normal_lookup packed_summary)).
{ refine (@put_body_bound F _ _ _ _ _ _ _ D (u256_quote_sound _ _ u256_sites_checked u256_price_checked)).
intros f ps p sh n L Q;apply (normal_seed_sound _ _ _ _ _ L);unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact Q. }
unfold packed_dispatch_table;generalize Seed;generalize packed_summary;induction divider_names as [|f rest IH];intros table Env;[exact Env|apply IH,add_normal_sound,Env].
Qed.
End QzJ.

Module QCa.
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
Import SourceSemantics.
Import QhS QeK QY Qhj QaU Qaj Qa8 Qc7 QU QN QT Qta Qat Qpx QbO Qgw QzJ QbGk QaN QaF QQ QoH QaB.
Open Scope N_scope.
Local Opaque evaluate guest_table.



Definition pop_decl:=Comb[One;One;One;One].
Lemma stack_lookup:FLOOKUP guest_table (strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,pop_decl)).
Proof. vm_compute;reflexivity. Qed.

Definition direct_debit (p:prog 64):=match first_debit p with Some(exist _ (w,_) _)=>Some w|None=>None end.


Fixpoint stack_debit (p:prog 64) :option (word 64):=match p with
| DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then stack_debit q else None
| Seq _ _=>direct_debit p | _=>None end.














Definition leaf_stack_debit (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64) :=
match nullary_name leaf with Some(exist _ f _)=>
match FLOOKUP tab f with Some([],(p,One))=>stack_debit p|_=>None end |_=>None end.




Local Opaque dispatch_route dispatcher leaf_stack_debit.
End QCa.

Module Qsc.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD QjJ Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ QQ Qi2.
Import QLf.
Import Qbcz Qasq.
Import QMH QRR QbM QCd.
Import alignment.

Import Parameters SourceSemantics.
Import QZ Qaq Qdl QfD.
Import Qbz.
Lemma parent_cells_above parent prev rest floor:
separated_records parent prev rest ->floor<=w2n prev ->
chain_footprint ((parent,prev)::rest) (fun a=>floor<=w2n a).
Proof.
intros ((Lo & Hi & Al) & Below & Tail) Low;change(w2n parent+280<=2965299200) in Hi.
assert(Room:w2n parent+280<=dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
intros f [<-|In].
- split;cbn [fst snd];intros i I.
+ assert(i<=192) by(cbn [gas_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
+ assert(i<=40) by(cbn [record_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
- refine(footprint_implies _ _ _ _ Tail f In);intros a [_ H];lia.
Qed.
End Qsc.

Module Qeg.
Import asm.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QZ.
Import QhH.
Import QPx QaI Qaq QhC QbM.
Import QpW QaC Qag Qat.

Import Qsc QcD.
Definition outside_interval (lo size:N) (a:word 64):=w2n a<lo \/ lo+size<=w2n a.
Lemma consecutive_words_outside (ws:list(word_lab 64)) addr dom m m':
w2n addr+8*N.of_nat(List.length ws)<dimword 64 ->mem_stores addr ws dom m=Some m' ->
forall a,outside_interval(w2n addr)(8*N.of_nat(List.length ws))a ->m' a=m a.
Proof.
revert addr m;induction ws as [|v ws IH];intros addr m Room E a Out;cbn [mem_stores] in E;[injection E as <-;reflexivity|].
cbn [List.length] in Room,Out;rewrite Nat2N.inj_succ in Room,Out.
unfold mem_store in E;destruct(classical_dec _) in E;[|discriminate E].
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8) by(change(w2n(addr+n2w 8)%w=w2n addr+8);apply frame_slot_offset;lia).
rewrite(IH _ _ ltac:(rewrite Next;lia) E a);[rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [->|];[unfold outside_interval in Out;lia|reflexivity]|unfold outside_interval in *;rewrite Next;lia].
Qed.
Lemma bounded_store_effect {F} a e (s t:state 64 F) r dst size:
eval s a=Some(ValWord dst) ->w2n dst+size<dimword 64 ->
(forall v,eval s e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->
evaluate(Store a e,s)=(r,t) ->globals t=globals s /\
(forall x,outside_interval(w2n dst)size x ->memory t x=memory s x).
Proof.
intros A Room Width E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E;destruct(eval s e) as [v|] eqn:V in E;[|injection E as _ <-;auto].
cbn [ValWord] in E;destruct(mem_stores _ _ _ _) as [mem|] eqn:Write in E;injection E as _ <-;[|auto].
split;[reflexivity|intros x Out];apply(consecutive_words_outside (flatten v) dst (memaddrs s) (memory s) mem ltac:(pose proof(Width v V);lia) Write);unfold outside_interval in *;pose proof(Width v V);lia.
Qed.
Definition operand_region ev rec tail (base:word 64) count:=
w2n base+32*count<dimword 64 /\chain_footprint ((ev,rec)::tail) (outside_interval(w2n base)(32*count)).
Lemma stored_operand_chain {F} (s t:state 64 F) ev rec tail (base dst:word 64) count i a e r:
current_chain s ev rec tail ->operand_region ev rec tail base count ->
i<count ->w2n dst=w2n base+32*i ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Store a e,s)=(r,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros (Ev & Cur & Ch) (Room & Cells) Range Addr A Width E.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) E) as (G & Write).
assert(Safe:forall x,outside_interval(w2n base)(32*count)x ->memory t x=memory s x) by(intros x H;apply Write;unfold outside_interval in *;lia).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|exact(total_footprint _ _ _ _ Cells Safe)].
exact(transport_spill_chain _ _ _ _ _ _ Ch (fun f I=>proj2(Cells f I)) Safe).
Qed.
End Qeg.

Module QaCm.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Definition common_slots:list N:=[0;16;120;128].
Lemma common_unmetered i:List.In i common_slots ->i<280 /\~List.In i gas_offsets.
Proof. intros [<-|[<-|[<-|[<-|[]]]]];split;cbn [gas_offsets List.In];intuition lia. Qed.
Definition pc_calls:=grant(strlit "pc_add")metered_arithmetic.
Lemma pc_calls_sound {F} ev rec tail cap:separated_records ev rec tail ->@cap_calls F ev rec tail cap pc_calls.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold pc_calls,grant in A;destruct(decide _) as [<-|Other].
- assert(Fn:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Q:cap_check metered_arithmetic [] common_slots (function_body guestFn_pc_add)=true) by(vm_compute;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>exact(cap_check_sound ev rec tail cap metered_arithmetic common_slots Place common_unmetered (metered_arithmetic_sound _ _ _ _ Place) _ [] Q st t r M (fun k In=>False_rect _ In) (cap_transport _ _ _ _ s st eq_refl Ch) Run) end.
- exact(metered_arithmetic_sound _ _ _ _ Place _ _ _ _ _ _ _ _ A L M Ch Run).
Qed.
Lemma returned_pop_chain {F} (s t:state 64 F) ev rec tail ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Run;destruct(gas_cell s ev 16) as [sp] eqn:Cell.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(stack_pop_frame s t ev sp ret (proj1 Ch) (frame_slot_read s ev 16 sp (proj1 Ch) D Cell) Run) as (G & _ & Writes).
exact(unmetered_slot s t ev rec tail 16 Ch Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) G Writes).
Qed.
Definition priced_suffix p:=match first_debit p with
|Some(exist _ (w,q) _)=>if cap_check pc_calls [] common_slots q then Some w else None|None=>None end.
Fixpoint paid_body (p:prog 64):option(word 64):=match p with
|DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then paid_body q else None
|Seq _ _=>priced_suffix p|_=>None end.
Theorem paid_body_sound {F} p w:paid_body p=Some w ->forall (s t:state 64 F) ev rec tail ret,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->current_chain t ev rec tail /\
chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Run;try discriminate Q.
- change(priced_suffix(Seq p1 p2)=Some w) in Q;unfold priced_suffix in Q.
destruct(first_debit(Seq p1 p2)) as [[[amount q] Shape]|] eqn:S in Q;[|discriminate Q].
destruct(cap_check pc_calls [] common_slots q) eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;destruct(literal_call_then_return _ _ _ _ _ q start fin ret (proj1 M) (literal_charge_lookup w) Run) as (val & paid & Pay & Rest).
lazymatch type of Pay with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Ce & Before);
destruct(charge_placed_chain st paid ev rec tail w val M Ce Place eq_refl Pay) as (Cp & Debit) end.
set(cap:=chain_weight paid ((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(cap_check_sound ev rec tail cap pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place) _ [] Check st fin _ (mapped_preserved _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (cap_transport _ _ _ _ paid st eq_refl (conj Cp (N.le_refl cap))) Rest) as (Cf & End) end.
unfold cap in End;split;[exact Cf|lia].
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then paid_body p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & v & z & u & _ & L & Pop & End & ->).
rewrite(proj1 M) in L;rewrite(lookup_body _ _ _ _ _ _ _ _ stack_lookup L) in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & Initial);
destruct(returned_pop_chain st z ev rec tail _ M Cs Place Pop) as (Cz & After) end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(same_memory_chain z st _ _ _ eq_refl Cz) as (Ce & Enter);
destruct(IHp Q st u ev rec tail _ (mapped_preserved _ _ _ _ Pop M) Ce Place End) as (Cu & Paid) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Cf & Final);split;[exact Cf|lia] end.
Qed.
End QaCm.

Module QAS.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Definition push_address:exp 64:=Op Add [gas_load(strlit "ev")8;Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition push_tail:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Definition push_increment:prog 64:=match push_tail with Seq _ p=>p|_=>panLang.Skip end.
Example push_tail_shape:push_tail=Seq(Store push_address (Var Local(strlit "v")))push_increment.
Proof. reflexivity. Qed.
Lemma push_slot_address {F} (s:state 64 F) base sp:
eval s (gas_load(strlit "ev")8)=Some(ValWord base) ->has_word s(strlit "sp")sp ->
eval s push_address=Some(ValWord(base+n2w(32*w2n sp))%w).
Proof.
intros B Sp.
assert(P:eval s(Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(sp*n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Sp;reflexivity).
pose proof(QhC.sum_of_loads s _ _ _ _ B P) as Sum.
rewrite <-(n2w_w2n sp) in Sum at 1;rewrite word_mul_n2w,N.mul_comm in Sum;exact Sum.
Qed.
Theorem operand_push_tail {F} (s t:state 64 F) ev rec tail base count sp r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_region ev rec tail base count ->
has_word s(strlit "sp")sp ->w2n sp<count ->gas_cell s ev 8=panSem.Word base ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(r,t) ->current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Region Sp Less Base Width E.
assert(D:memaddrs s(ev+n2w 8)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
assert(A:=push_slot_address s base sp (frame_slot_read _ ev 8 base (proj1 Ch) D Base) Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp) by(apply frame_slot_offset;pose proof(proj1 Region);lia).
rewrite push_tail_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store push_address (Var Local(strlit "v")),s)) as [o u] eqn:Put.
destruct(stored_operand_chain s u ev rec tail base _ count (w2n sp) push_address (Var Local(strlit "v")) o Ch Region Less Addr A Width Put) as (Cu & W).
destruct o;[injection E as _ <-;split;[exact Cu|lia]|].
set(cap:=chain_weight s ((ev,rec)::tail)).
assert(Q:cap_check metered_arithmetic [] common_slots push_increment=true) by(vm_compute;reflexivity).
exact(cap_check_sound ev rec tail cap metered_arithmetic common_slots Place common_unmetered (metered_arithmetic_sound _ _ _ _ Place)
_ [] Q u t r (mapped_preserved _ _ _ _ Put M) (fun k In=>False_rect _ In) (conj Cu (N.eq_le_incl _ _ W)) E).
Qed.
End QAS.

Module QaVh.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Definition grow_copy:prog 64:=Qfo.copy_call (Var Local(strlit "ns")) (gas_load(strlit "ev")8)
(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]).
Definition grow_install:prog 64:=Seq grow_copy (Seq(Store(gas_addr(strlit "ev")8)(Var Local(strlit "ns")))
(Store(gas_addr(strlit "ev")232)(Var Local(strlit "ncap")))).


Lemma low_operand_region ev rec tail base count:separated_records ev rec tail ->w2n base+32*count<=w2n rec ->
operand_region ev rec tail base count.
Proof.
intros Place Low;split;[pose proof(w2n_lt rec);lia|].
refine(footprint_implies _ _ _ _ (parent_cells_above _ _ _ _ Place (N.le_refl (w2n rec))));intros a A;right;lia.
Qed.
Lemma times_slot_bytes {F} (s:state 64 F) k w:has_word s k w ->
eval s(Panop Mul[Var Local k;panLang.Const(n2w 32)])=Some(ValWord(n2w(32*w2n w))).
Proof.
intros W;cbn [eval extra.OPT_MMAP];rewrite W;change(Some(ValWord(w*n2w 32)%w)=Some(ValWord(n2w(32*w2n w)))).
rewrite <-(n2w_w2n w) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem copy_operand_growth {F} (s t:state 64 F) ev rec tail ns sp capacity:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "ns")ns ->
has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n ns+32*w2n capacity<=w2n rec ->
evaluate(grow_install,s)=(None,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\
gas_cell t ev 8=panSem.Word ns /\gas_cell t ev 232=panSem.Word capacity /\locals t=locals s /\globals t=globals s.
Proof.
intros M Ch Place Ns Sp Cap Bigger Limit Low Run.
destruct(seq_done _ _ _ _ Run) as (u & Copy & Rest).
destruct(seq_done _ _ _ _ Rest) as (v & Base & Size).
pose proof(proj1(placed_basic _ _ _ Place)) as Room.
destruct(Qfo.copy_call_range s u (Var Local(strlit "ns")) (gas_load(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]) ns (32*w2n sp) (proj1 M) Ns (times_slot_bytes _ _ _ Sp)
ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(pose proof(w2n_lt rec);lia) Copy) as (Loc & Around).
pose proof(globals_check_sound _ copy_globals_env grow_copy eq_refl s u _ (proj1 M) Copy) as G.
pose proof(parent_cells_above ev rec tail (w2n rec) Place (N.le_refl _)) as Cells.
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a) by(intros a A;apply Around;right;lia).
destruct Ch as (Ev & Cur & C).
assert(Cu:current_chain u ev rec tail).
{ split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact(transport_spill_chain _ _ _ _ _ _ C (fun f I=>proj2(Cells f I)) Keep)]]. }
pose proof(total_footprint s u _ _ Cells Keep) as W.
assert(Nu:has_word u(strlit "ns")ns) by(unfold has_word;rewrite Loc;exact Ns).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 8 (proj1 Cu)) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns)) Base) as (_ & New & O1).
destruct(store_keeps_bindings _ _ _ _ Base) as (Lv & Gv).
destruct(unmetered_slot u v ev rec tail 8 Cu Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) Gv O1) as (Cv & W1).
assert(CapV:has_word v(strlit "ncap")capacity) by(unfold has_word;rewrite Lv,Loc;exact Cap).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 232 (proj1 Cv)) (CapV:eval v(Var Local(strlit "ncap"))=Some(ValWord capacity)) Size) as (_ & NewCap & O2).
destruct(store_keeps_bindings _ _ _ _ Size) as (Lt & Gt).
destruct(unmetered_slot v t ev rec tail 232 Cv Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) Gt O2) as (Ct & W2).
split;[exact Ct|split;[lia|split;[unfold gas_cell;rewrite O2;[exact New|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|split;[exact NewCap|split;congruence]]]].
Qed.
End QaVh.

Module QJS.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Definition grow_alloc:prog 64:=DecCall(strlit "ns") One (strlit "scratch_alloc")
[Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]] grow_install.
Lemma bind_done_state {F} key sh f es body (s t:state 64 F):
evaluate(DecCall key sh f es body,s)=(None,t) ->
exists vs b ls rt val u z,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\
evaluate(body,set_var key val(set_locals(locals s)u))=(None,z) /\ t=leave_local s z key.
Proof.
intros E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[o|] u] eqn:B;[destruct o|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(body,_)) as [r z] eqn:Run;injection E as -> <-.
exists vs,b,ls,rt,v,u,z;auto.
Qed.
Lemma restore_single (lc:fmap mlstring(panSem.v 64)) k v:
res_var (lc |+ (k,v)) (k,FLOOKUP lc k)=lc.
Proof. apply fmap_eq_flookup;intro x;rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence. Qed.
Import Qk3.
Definition grown_operand {F} (s t:state 64 F) ev rec tail capacity:=
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\
gas_cell t ev 232=panSem.Word capacity /\locals t=locals s /\
exists ns,gas_cell t ev 8=panSem.Word ns /\operand_region ev rec tail ns (w2n capacity) /\w2n ns+32*w2n capacity<=w2n rec /\child_arena t rec.
Theorem allocate_operand_growth {F} (s t:state 64 F) ev rec tail sp capacity fp top:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(grow_alloc,s)=(None,t) ->grown_operand s t ev rec tail capacity.
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below Bigger Limit E.
destruct(bind_done_state _ _ _ _ _ s t E) as (vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(times_slot_bytes _ _ _ Cap) as Bytes.
cbn [extra.OPT_MMAP] in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64) in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in B end.
destruct(scratch_sized_return bytes entry u val (proj1 M) eq_refl B) as (p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=scratch_base bytes top) in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity) by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
assert(Low:w2n ns+32*w2n capacity<=w2n rec) by lia.
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st) in Install end.
assert(Map:mapped x) by exact(mapped_preserved _ _ _ _ B M).
destruct Ch as (Ev & Cur & C).
assert(Chx:current_chain x ev rec tail).
{ split;[change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev|split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G,FLOOKUP_UPDATE;exact Cur|]].
apply(transport_spill_chain s x ev rec _ (fun _=>True) C);[intros f I i In;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a) Mem)]. }
assert(W:chain_weight x ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail)).
{ apply(total_footprint _ _ _ (fun _=>True));[intros f In;split;intros i J;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a) Mem)]. }
assert(K:has_word x(strlit "sp")sp /\has_word x(strlit "ncap")capacity) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(copy_operand_growth x z ev rec tail ns sp capacity Map Chx Place eq_refl (proj1 K) (proj2 K) Bigger Limit Low Install)
as (Cz & Wz & Base & Capacity & Loc & Gz).
lazymatch goal with |-grown_operand _ ?final _ _ _ _=>destruct(same_memory_chain z final _ _ _ eq_refl Cz) as (Cf & Wf) end.
split;[exact Cf|split;[lia|split;[exact Capacity|split]]].
- unfold leave_local;cbn [set_locals locals];rewrite Loc;apply restore_single.
- exists ns;split;[exact Base|split;[exact(low_operand_region _ _ _ _ _ Place Low)|split;[exact Low|]]].
exists fp,ns;change(globals(leave_local s z(strlit "ns"))) with (globals z);rewrite Gz;change(globals x) with (globals u);rewrite G,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption || lia.
Qed.
End QJS.

Module QBI.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Lemma scalar_decl_result {F} k e b (s t:state 64 F) w r:
eval s e=Some(ValWord w) ->evaluate(Dec k One e b,s)=(r,t) ->
exists u,evaluate(b,set_var k(ValWord w)s)=(r,u) /\memory_globals t=memory_globals u.
Proof.
intros V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E.
assert(S:bool_decide(One=shape_of(ValWord w))=true) by(apply bool_decide_spec;reflexivity);rewrite S in E.
destruct(evaluate(b,_)) as [o u] eqn:B;injection E as -> <-;exists u;auto.
Qed.
Theorem stack_push_with_room {F} (s t:state 64 F) ev rec tail base capacity sp r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_region ev rec tail base (w2n capacity) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Room Limit Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M (proj1 Place));destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp r (frame_slot_read s ev 16 sp (proj1 Ch) (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity r (frame_slot_read x ev 232 capacity (proj1 Ch) (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true) by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite S in Body;cbn [ValWord word_cmp] in Body.
destruct(bool_decide(sp=n2w 1024)) eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity) in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
destruct(same_memory_chain s y ev rec tail eq_refl Ch) as (Cy & W).
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(operand_push_tail y v ev rec tail base (w2n capacity) sp r M Cy Place Bank S Room Base Wid Body) as (Cv & Bound).
destruct(same_memory_chain v t ev rec tail (eq_trans Last End) Cv) as (Ct & Eq);split;[exact Ct|lia].
Qed.
End QBI.

Module QH2.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Definition clamp_operand:prog 64:=If(Cmp Lower (panLang.Const(n2w 1024))(Var Local(strlit "ncap")))
(Assign Local(strlit "ncap")(panLang.Const(n2w 1024))) panLang.Skip.
Definition grow_body:prog 64:=Dec(strlit "ncap") One (Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq clamp_operand grow_alloc).
Definition increase_capacity (w:word 64):=N.min 1024 (2*w2n w).
Lemma clamp_result {F} (s t:state 64 F) size:has_word s(strlit "ncap")(n2w size) ->size<dimword 64 ->
evaluate(clamp_operand,s)=(None,t) ->
t=(if 1024<?size then set_var(strlit "ncap")(ValWord(n2w 1024))s else s).
Proof.
intros K Bound E;rewrite evaluate_eqn in E;cbn [clamp_operand evaluate_body eval] in E;rewrite K in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;change(w2n(n2w 1024:word 64)) with 1024 in E;rewrite w2n_n2w,N.mod_small in E by exact Bound.
destruct(1024<?size) eqn:C in *.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _)) in E;cbn [evaluate_body eval] in E;destruct(is_valid_value _ _ _ _) in E;[injection E as <-;reflexivity|discriminate E].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;reflexivity.
Qed.
Lemma grow_body_result {F} (s t:state 64 F) ev rec tail sp cap fp top:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(grow_body,s)=(None,t) ->grown_operand s t ev rec tail (n2w(increase_capacity cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo O Below At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64) by(unfold size;change(dimword 64) with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn [eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn [grow_body evaluate_body] in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq clamp_operand grow_alloc,x) with (o,u)=>(o,leave_local s u (strlit "ncap")) end=(None,t)) in E.
destruct(evaluate(Seq clamp_operand grow_alloc,x)) as [r u] eqn:B in E;injection E as -> <-.
destruct(seq_done _ _ _ _ B) as (y & Clamp & Alloc).
pose proof(clamp_result x y size eq_refl Fit Clamp) as Y.
set(n:=increase_capacity cap).
assert(Ncap:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,increase_capacity;change(dimword 64) with 18446744073709551616;lia]).
assert(Env:memory_globals y=memory_globals s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,increase_capacity;fold size;destruct(N.ltb_spec 1024 size) as [Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn [set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as (Eq & My & Loc);pose proof(f_equal snd Eq) as G;change(globals y=globals s) in G.
destruct(same_memory_chain s y _ _ _ Eq Ch) as (Cy & W).
assert(Keys:has_word y(strlit "sp")sp /\has_word y(strlit "ncap")(n2w n)) by(unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto).
destruct(allocate_operand_growth y u ev rec tail sp (n2w n) fp top My Cy Place (proj1 Keys) (proj2 Keys)
ltac:(rewrite G;exact Hi) ltac:(rewrite G;exact Lo) O Below ltac:(rewrite Ncap;unfold n,increase_capacity;lia) ltac:(rewrite Ncap;apply N.le_min_l) Alloc)
as (Cu & Wu & New & Lu & Base).
lazymatch goal with |-grown_operand _ ?final _ _ _ _=>destruct(same_memory_chain u final _ _ _ eq_refl Cu) as (Cf & Wf) end.
split;[exact Cf|split;[lia|split;[exact New|split;[|exact Base]]]].
unfold leave_local;cbn [set_locals locals];rewrite Lu,Loc;apply restore_single.
Qed.
End QH2.

Module QOp.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Definition push_address:exp 64:=Op Add [gas_load(strlit "ev")8;Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)]].
Import QAS.
Theorem push_tail_updates_height {F} (s t:state 64 F) ev base sp cap ret:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->has_word s(strlit "sp")sp ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<w2n cap ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word cap /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Frame Ev B C Sp Gap Space Width R.
assert(Valid:memaddrs s(ev+n2w 8)%w) by(apply(scalar_frame_access _ _ _ M Frame);vm_compute;congruence).
assert(D:=push_slot_address s base sp (frame_slot_read _ ev 8 base Ev Valid B) Sp).
pose proof(w2n_lt ev) as EV.
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp) by(apply frame_slot_offset;lia).
rewrite push_tail_shape in R;destruct(return_after_store _ _ _ _ _ _ R) as (u & Put & Rest).
destruct(bounded_store_effect push_address (Var Local(strlit "v")) s u None _ 32 D ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) Put) as [Gu Keep].
destruct(store_keeps_bindings _ _ _ _ Put) as [Lu _].
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Gu;exact Ev).
assert(Su:has_word u(strlit "sp")sp) by(unfold has_word;rewrite Lu;exact Sp).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & Write & End).
assert(Plus:eval u(Op Add [Var Local(strlit "sp");panLang.Const(n2w 1)])=Some(ValWord(sp+n2w 1)%w)) by(apply increment_eval;exact Su).
destruct(stored_word u z _ _ _ _ (gas_address_eval u _ ev 16 Eu) Plus Write) as (_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Write) as (_ & Gz).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Room:w2n ev+280<=dimword 64) by(destruct Frame as (_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
split;[exact(eq_trans Gz Gu)|split;[|split;[|exact Cell]]].
all:unfold gas_cell;change(memory (empty_locals z)) with (memory z);rewrite Other;[rewrite Keep|];try assumption;
try solve[intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];
right;rewrite Addr;rewrite frame_slot_offset by lia;lia.
Qed.
End QOp.

Module Qqs.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Definition stack_growth_test:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq test _))=>test|_=>panLang.Skip end.
Definition after_growth:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Lemma growth_test_normal {F} (s t:state 64 F) sp cap r:
has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
w2n sp=w2n cap ->w2n cap<1024 ->evaluate(stack_growth_test,s)=(r,t) ->
evaluate(grow_body,s)=(r,t).
Proof.
intros S C At Small E;rewrite evaluate_eqn in E;cbn [stack_growth_test function_body guestFn_stack_push body evaluate_body eval] in E;rewrite S,C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n,At,N.ltb_irrefl in E;cbn [negb] in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
change(w2n(n2w 1024:word 64)) with 1024 in E;apply N.ltb_lt in Small;rewrite Small in E;cbn [negb] in E.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.
Lemma below_limit_tail {F} (s t:state 64 F) sp r:
has_word s(strlit "sp")sp ->w2n sp<1024 ->evaluate(after_growth,s)=(r,t) ->evaluate(push_tail,s)=(r,t).
Proof.
intros S Small E;rewrite evaluate_eqn in E;cbn [after_growth function_body guestFn_stack_push body evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite S in E;cbn [ValWord word_cmp] in E.
destruct(bool_decide(sp=n2w 1024)) eqn:Eq in E.
{ apply bool_decide_spec in Eq;subst sp;change(1024<1024) in Small;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.
Import QOp Qk3.
Theorem growing_stack_push_layout {F} (s t:state 64 F) ev rec tail sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail) /\
exists base,operand_region ev rec tail base (increase_capacity cap) /\w2n base+32*increase_capacity cap<=w2n ev /\child_arena t rec /\
gas_cell t ev 8=panSem.Word base /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M (proj1 Place));destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp (proj1 Ch) (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap (proj1 Ch) (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return ret),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;pose proof(growth_test_normal y v sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test) as R.
exfalso;exact(falls_through_sound grow_body eq_refl y v _ R). }
rename Body into After.
destruct(same_memory_chain s y _ _ _ eq_refl Ch) as (Cy & W).
destruct(grow_body_result y mid ev rec tail sp cap fp top M Cy Place (proj1 K) (proj2 K) Hi Lo Ordered Below At Range (growth_test_normal y mid sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test)) as (Cm & WM & New & Loc & ns & Base & Bank & BelowRec & Arena).
assert(Sm:has_word mid(strlit "sp")sp) by(unfold has_word;rewrite Loc;apply K).
pose proof(below_limit_tail mid v sp _ Sm ltac:(lia) After) as Tail.
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64) with 18446744073709551616;lia]. }
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(operand_push_tail mid v ev rec tail ns _ sp _ (mapped_preserved _ _ _ _ Test (M:mapped y)) Cm Place Bank Sm ltac:(rewrite Sz;unfold increase_capacity;lia) Base Wid Tail) as (Cv & Bound).
assert(Gap:w2n ns+32*w2n(n2w(increase_capacity cap):word 64)<=w2n ev) by(destruct Place as (_ & RR & _);lia).
destruct(push_tail_updates_height mid v ev ns sp (n2w(increase_capacity cap)) ret (mapped_preserved _ _ _ _ Test (M:mapped y))
(proj1 Place) (proj1 Cm) Base New Sm Gap ltac:(rewrite Sz;unfold increase_capacity;lia) Wid Tail) as (Gv & Bv & Capv & Height).
pose proof(eq_trans Last End) as Mt;injection Mt as Mem Gl.
destruct(same_memory_chain v t _ _ _ (eq_trans Last End) Cv) as (Ct & Eq);split;[exact Ct|split;[lia|]].
exists ns;rewrite Sz in Bank,Gap;split;[exact Bank|split;[exact Gap|split;[unfold child_arena in *;rewrite Gl,Gv;exact Arena|]]].
unfold gas_cell in *;rewrite Mem;auto.
Qed.
Theorem growing_stack_push {F} (s t:state 64 F) ev rec tail sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
destruct(growing_stack_push_layout s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E) as (Ct & Bound & _);auto.
Qed.
End Qqs.

Module QiG.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import QBI.
Theorem full_stack_exit {F} (s t:state 64 F) ev sp capacity r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
1024<=w2n capacity ->w2n capacity<=w2n sp ->evaluate(function_body guestFn_stack_push,s)=(r,t) ->
(r=Some(Exception(strlit "EvmErr")(ValWord(n2w 3))) \/r=Some Error) /\memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Sp Cap Limit Full E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp r (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity r (frame_slot_read x ev 232 capacity Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=false) by(apply N.ltb_ge;exact Full);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
change(w2n(n2w 1024:word 64)) with 1024 in Body.
assert(K:(w2n capacity<?1024)=false) by(apply N.ltb_ge;exact Limit);rewrite K in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Raise _ _)) in Body;cbn [evaluate_body eval] in Body.
destruct(FLOOKUP _ _) in Body;[destruct(_ && _)%bool in Body|];injection Body as <- <-;split;[auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)].
Qed.
End QiG.

Module Qa6C.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qqs QiG.
Theorem returning_stack_push {F} (s t:state 64 F) ev rec tail base sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_region ev rec tail base (w2n cap) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width E.
destruct (N.lt_ge_cases (w2n sp) (w2n cap)) as [Room|Full].
- exact(stack_push_with_room s t ev rec tail base cap sp _ M Ch Place Bank Base Sp Cap Room (proj2 Range) Width E).
- destruct (N.lt_ge_cases (w2n cap) 1024) as [Grow|Limit].
+ exact(growing_stack_push s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below ltac:(lia) ltac:(lia) Width E).
+ destruct(full_stack_exit s t ev sp cap _ M (proj1 Place) (proj1 Ch) Sp Cap Limit Full E) as ([H|H] & _);discriminate H.
Qed.
End Qa6C.

Module QaON.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QRr Qjj.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Avoid.
Variable tag:mlstring.
Variable calls:funname->bool.
Fixpoint avoids_exception (p:prog 64):bool:=
match p with
|Seq x y|If _ x y=>avoids_exception x && avoids_exception y
|Dec _ _ _ q=>avoids_exception q
|DecCall _ _ f _ q=>calls f && avoids_exception q
|Call (Some(None,None)) f _=>calls f
|Raise label _=>bool_decide(label<>tag)
|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Definition excludes_tag {F} p:=forall(s t:state 64 F) err,code s=guest_table ->
evaluate(p,s)<>(Some(Exception tag err),t).
Hypothesis contracts:forall {F} f (vs:list(panSem.v 64)) b ls rt,calls f=true ->
lookup_code guest_table f vs=Some(b,(ls,rt)) ->@excludes_tag F b.
Lemma avoids_exception_sound {F} p:avoids_exception p=true ->@excludes_tag F p.
Proof.
induction p;cbn [avoids_exception];intros Q st t err C E;
try solve[exact(nonthrowing_loop_sound (_,st) Q tag err t E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:R;injection E as -> _;eapply (IHp Q);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[res|] u] eqn:R.
+ injection E as -> <-;exact(IHp1 A _ _ _ C R).
+ exact(IHp2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) C) E).
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 B _ _ _ C E)].
- destruct o as [[[[k name]|] [h|]]|];try discriminate Q.
destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
+ destruct(negb _);discriminate E.
+ injection E as -> -> <-;eapply (contracts _ _ _ _ _ Q L);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as [A B];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
+ destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_)) as [r z] eqn:T;injection E as -> _;eapply (IHp B);[|exact T];exact(eq_trans(evaluate_code_invariant _ _ _ _ R) C).
+ injection E as -> -> <-;eapply (contracts _ _ _ _ _ A L);[|exact R];exact C.
- case_evals E;repeat match type of E with context [match ?v with Some _ => _ | None => _ end]=>destruct v;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
- apply bool_decide_spec in Q;destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(_ && _)%bool;[injection E as Eq _ _;contradiction|discriminate E].
- case_evals E;unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Avoid.
End QaON.

Module QbPI.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QRr Qjj.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QaON QH2 QgW.
Lemma trap_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_trap_with).
Proof.
apply(avoids_exception_sound _ (fun _=>false));[intros F0 f vs b ls rt H L;discriminate H|vm_compute;reflexivity].
Qed.
Lemma scratch_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_scratch_alloc).
Proof.
apply(avoids_exception_sound _ (fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply trap_excludes_evm|discriminate L].
- vm_compute;reflexivity.
Qed.
Theorem growth_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F grow_body.
Proof.
apply(avoids_exception_sound _ (fun f=>(bool_decide(f=strlit "scratch_alloc") || bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as [A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+ rewrite scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply scratch_excludes_evm|discriminate L].
+ rewrite(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t err _;exact(memcpy_never_throws s t _ err).
- vm_compute;reflexivity.
Qed.
End QbPI.

Module Qg1.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qqs QbPI QRr QiG.
Lemma room_growth_skipped {F} (s:state 64 F) sp cap:
has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->w2n sp<w2n cap ->
evaluate(stack_growth_test,s)=(None,s).
Proof.
intros S C Room;rewrite evaluate_eqn;cbn [stack_growth_test function_body guestFn_stack_push body evaluate_body eval];rewrite S,C;cbn [ValWord word_cmp];rewrite word_lo_w2n;apply N.ltb_lt in Room;rewrite Room;cbn [negb].
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Theorem caught_stack_push {F} (s t:state 64 F) ev sp cap err:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->w2n cap<=1024 ->
evaluate(function_body guestFn_stack_push,s)=(Some(Exception(strlit "EvmErr")err),t) ->
w2n sp=1024 /\ err=ValWord(n2w 3) /\ memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Sp Cap Height Limit E.
destruct(N.eq_dec(w2n sp)1024) as [Full|Below].
{ destruct(full_stack_exit s t ev sp cap _ M Frame Ev Sp Cap ltac:(lia) ltac:(lia) E) as ([H|H] & Mem);[injection H as ->;auto|discriminate H]. }
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(Exception(strlit "EvmErr")err),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;destruct(N.lt_ge_cases(w2n sp)(w2n cap)) as [Room|At].
- rewrite(room_growth_skipped y sp cap (proj1 K) (proj2 K) Room) in Test;discriminate Test.
- exfalso;exact(growth_excludes_evm y v err (proj1 M) (growth_test_normal y v sp cap _ (proj1 K) (proj2 K) ltac:(lia) ltac:(lia) Test)). }
assert(Sm:has_word mid(strlit "sp")sp).
{ unfold has_word;rewrite(framed_sound (strlit "sp") stack_growth_test eq_refl y mid None Test I);apply K. }
exfalso;exact(nonthrowing_loop_sound (push_tail,mid) eq_refl _ err v (below_limit_tail mid v sp _ Sm ltac:(lia) Body)).
Qed.
End Qg1.

Module QciT.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QaAB Qary Qbz Qta QayK QoH QhS Qc7.
Import QaCm QPx Qag Qce Qfc.
Lemma exceptional_binding {F} k sh f es q b ls rt (s t:state 64 F) vs tag err:
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->
evaluate(DecCall k sh f es q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\memory_globals t=memory_globals u) \/
(exists v u z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_var k v(set_locals(locals s)u))=(Some(Exception tag err),z) /\memory_globals t=memory_globals z).
Proof.
intros A L E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:Run;[destruct res|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as [r z] eqn:Body;injection E as -> <-.
right;exists v,u,z;auto.
- injection E as -> -> <-;left;exists u;auto.
Qed.
Lemma exceptional_literal_prefix {F} f w b ls rt q (s t:state 64 F) tag err:
lookup_code(code s)f [ValWord w]=Some(b,(ls,rt)) ->
evaluate(charge_first f w q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\memory_globals t=memory_globals u) \/
(exists v u,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_locals(locals s)u)=(Some(Exception tag err),t)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn [charge_first evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _)) in E;cbn [evaluate_body extra.OPT_MMAP eval option.OPTION_BIND] in E.
rewrite L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res|];try discriminate E.
- destruct(negb _) in E;[discriminate E|right;exists v,u;auto].
- injection E as -> -> <-;left;exists u;auto.
Qed.
End QciT.

Module Qiu.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QaAB Qary Qbz Qta QayK QoH QhS Qc7.
Import QaCm QPx Qag Qce Qfc.
Lemma pop_exception_memory {F} (s t:state 64 F) tag err:
code s=guest_table ->evaluate(function_body guestFn_stack_pop,s)=(Some(Exception tag err),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [function_body guestFn_stack_pop body evaluate_body] in E.
destruct(eval s _) as [v|] in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st) in E;destruct(evaluate(p,entry)) as [o u] eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry)) as [[res|] v1] eqn:Guard in Run;
[injection Run as -> <-;exact(read_only_sound _ no_reads_sound guard eq_refl entry v1 _ C Guard)|] end.
exfalso;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run.
cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>destruct(evaluate(Store a e,st)) as [[res|] v2] eqn:Put in Run;
[injection Run as -> <-;exact(store_no_exception a e st _ _ _ Put)|] end.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(_<=?_) in Run|];discriminate Run.
Qed.
Lemma pop_keeps_runnable {F} (s t:state 64 F) ev rec tail ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->runnable_bit t ev rec=runnable_bit s ev rec.
Proof.
intros M Ch Place Run;destruct(gas_cell s ev 16) as [sp] eqn:R.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(stack_pop_frame s t ev sp ret (proj1 Ch) (frame_slot_read _ ev 16 sp (proj1 Ch) D R) Run) as (_ & _ & Keep).
destruct(placed_basic _ _ _ Place) as (Room & Head & _).
unfold runnable_bit,cell_nat,gas_cell.
rewrite (Keep (rec+n2w 32)%w (separated_live_slot ev _ 16 (Head 32 ltac:(cbv [record_offsets List.In];tauto)) Room ltac:(lia))).
rewrite (Keep (ev+n2w 104)%w);[reflexivity|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
Qed.
End Qiu.

Module QaV7.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import QaCm QciT Qiu.
Definition failure_bound {F} (s t:state 64 F) ev rec tail:=
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+runnable_bit s ev rec<=chain_weight s ((ev,rec)::tail)+runnable_bit t ev rec.
Lemma failure_same {F} (s t:state 64 F) ev rec tail:memory_globals t=memory_globals s ->current_chain s ev rec tail ->failure_bound s t ev rec tail.
Proof.
intros Eq Ch;destruct(same_memory_chain _ _ _ _ _ Eq Ch) as (Ct & W).
pose proof(f_equal fst Eq) as Mem;change(memory t=memory s) in Mem.
assert(Bit:runnable_bit t ev rec=runnable_bit s ev rec) by(unfold runnable_bit,cell_nat,gas_cell;rewrite Mem;reflexivity).
split;[exact Ct|lia].
Qed.
Lemma paid_throw_sound {F} p w:paid_body p=Some w ->0<w2n w ->forall(s t:state 64 F) ev rec tail tag err,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(p,s)=(Some(Exception tag err),t) ->failure_bound s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail tag err M Ch Place Run;try discriminate Q.
- change(priced_suffix(Seq p1 p2)=Some w) in Q;unfold priced_suffix in Q.
destruct(first_debit(Seq p1 p2)) as [[[amount q] Shape]|] eqn:S in Q;[|discriminate Q].
destruct(cap_check pc_calls [] common_slots q) eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;assert(L:=literal_charge_lookup w);rewrite <-(proj1 M) in L.
destruct(exceptional_literal_prefix _ _ _ _ _ _ start fin tag err L Run) as [(u & Failed & End)|(v & u & Pay & Rest)].
+ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(charge_exception_unchanged st u tag err (proj1 M) Failed) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pay with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(charge_placed_chain st u ev rec tail w v M Cs Place eq_refl Pay) as (Cu & Debit) end.
set(cap:=chain_weight u ((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(cap_check_sound ev rec tail cap pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place) _ [] Check st fin _ (mapped_preserved _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (cap_transport _ _ _ _ u st eq_refl (conj Cu (N.le_refl cap))) Rest) as (Cf & End) end.
unfold cap in End;assert(B:runnable_bit start ev rec<=1) by(unfold runnable_bit;destruct(_ && _)%bool;lia).
split;[exact Cf|lia].
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then paid_body p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(function_body guestFn_stack_pop,(FEMPTY,pop_decl))).
{ unfold lookup_code;rewrite(proj1 M),stack_lookup;match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(exceptional_binding _ _ _ [] _ _ _ _ start fin [] tag err eq_refl L Run) as [(u & Bad & End)|(v & u & z & Pop & Body & End)].
+ lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(pop_exception_memory st u tag err (proj1 M) Bad) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(returned_pop_chain st u ev rec tail v M Cs Place Pop) as (Cu & EqW);
pose proof(pop_keeps_runnable st u ev rec tail v M Cs Place Pop) as Bit;
change(runnable_bit st ev rec) with (runnable_bit start ev rec) in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain u st _ _ _ eq_refl Cu) as (Ce & Enter);
destruct(IHp Q Pos st z ev rec tail tag err (mapped_preserved _ _ _ _ Pop M) Ce Place Body) as (Cz & Paid);
change(runnable_bit st ev rec) with (runnable_bit u ev rec) in Paid end.
destruct(failure_same z fin ev rec tail End Cz) as (Cf & Final).
split;[exact Cf|lia].
Qed.
End QaV7.

Module QbCy.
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
Import QT QN QU Qat QaU Qkk QSV QHK QQ QcD Qag Qce QdV Qmc Qaj Qaq QaI Qh0 QzT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QZ QLJ QaC QY.
Import Qhj Qbp Qdf.
Import QbM.
Section KeptOffset.
Variable i:N.
Definition release_slot (e a:word 64):= w2n e+280<=dimword 64 /\ i<280 /\ a=(e+n2w i)%w.
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros (Room & Small & ->);rewrite frame_slot_offset by lia;lia. Qed.
Definition tail_keeps_marks {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280 /\w2n off<>i) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
@tail_keeps_marks F keys (Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;destruct Sep as (Room & Small & ->);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;subst off;destruct Off as [_ Diff];apply Diff;rewrite w2n_n2w;apply N.mod_small;lia.
Qed.

Lemma returned_mark_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@frame_effect F f args ->@tail_keeps_marks F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->release_slot e a ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty (slot_above _ _ Sep) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma bind_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_keeps_marks F (k::keys) p ->@tail_keeps_marks F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_keeps_marks F (k::keys) p ->@tail_keeps_marks F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition operand_offset:=i=8 \/ i=16 \/ i=232 \/ i=128.
Theorem frame_tail_keeps_operand {F}:operand_offset ->@tail_keeps_marks F [strlit "msg"] after_bitmap.
Proof.
unfold operand_offset;intro Protected.
apply(bind_mark_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@list_effect F)).
do 3 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@table_effect F)).
do 3 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto|].
apply(assign_mark_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End KeptOffset.
End QbCy.

Module Qb9h.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import QzT QqQ.
Import QQ.
Import Qa46.
Import QbGe QbCy.
Theorem header_operand_context {F} (s t:state 64 F) e msg sm fm ret:
code s=guest_table ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "mem_mark")fm ->gas_cell s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->
evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->
exists u last,gas_cell u e 208=panSem.Word sm /\gas_cell u e 224=panSem.Word fm /\
(forall i,operand_offset i ->gas_cell u e i=gas_cell s e i) /\(mapped s ->mapped u) /\has_word u(strlit "e") e /\has_word u(strlit "msg")msg /\header_arena_change s u /\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
t=leave_local s last(strlit "mem") /\evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Stack Bounds E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert (Fn:FLOOKUP guest_table (strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by (vm_compute;reflexivity).
rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (proj1 (evaluate_invariants _ _ _ _ E)) as Dt.
apply ordered_frame_mem_return in Call;[|exact C];destruct Call as (p & q & -> & Prev & M & Gl & sp & High & Order).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Bind:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "mem") p)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as (De0 & Sr0 & Mk & Mp).
destruct(return_after_store _ _ _ _ _ _ Body) as (v & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
destruct(stored_word entry v _ (local_arg "mem_mark") _ fm (increment_eval _ _ _ (n2w 224) De0) Mk Put) as (_ & W224 & Ov).
assert (Dev:has_word v (strlit "e") e /\ has_word v (strlit "mem") p) by (unfold has_word;rewrite Lv;auto).
destruct Dev as (Dev & Pv).
destruct (header_setup_store 24 (local_arg "mem") _ _ _ e p ret Dev Pv T1) as (w & Lw & Gw & Ow & T2).
assert (Dew:has_word w (strlit "e") e) by (unfold has_word;rewrite Lw;exact Dev).
destruct (header_setup_store 40 (panLang.Const(n2w 1024)) _ _ _ e (n2w 1024) ret Dew eq_refl T2) as (y & Ly & Gy & Oy & T3).
assert (Keys:has_word y (strlit "e") e /\ has_word y (strlit "msg") msg) by (unfold has_word;rewrite Ly,Lw,Lv;auto).
destruct Keys as [DeY SrY].
change(evaluate(copied_header,y)=(Some(panSem.Return ret),last)) in T3;rewrite actual_header_copies in T3.
destruct(message_copies_run header_offsets after_header y last e msg ret DeY SrY T3) as (u & Lu & Gu & Mu & Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i) by(intros;apply frame_slot_offset;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n) in Eq;rewrite !Off in Eq by lia;lia).
assert(C208:gas_cell y e 208=panSem.Word sm).
{ unfold gas_cell in *;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z (e+n2w 208)%w=panSem.Word sm);rewrite M;exact Stack. }
assert(C224:gas_cell y e 224=panSem.Word fm).
{ unfold gas_cell;rewrite Oy,Ow by(apply DistinctSlots;lia);exact W224. }
assert(K:forall j,j=208 \/j=224 \/operand_offset j ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;unfold operand_offset in J;rewrite Mu;apply copies_keep_other;intros d i In.
cbn [header_offsets List.In] in In;destruct In as [H|[H|[H|[H|[]]]]];injection H as <- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros [Code Dom];rewrite Finish in Ct,Dt;change(code last=code s) in Ct;change(memaddrs last=memaddrs s) in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail) as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as Ld;split;congruence. }
assert(Change:header_arena_change s u) by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a).
{ intros a Outside;assert(Diff:forall n,n<=224 ->a<>(e+n2w n)%w) by(intros n Lim Eq;subst a;rewrite Off in Outside by lia;lia).
rewrite Mu,copies_keep_other.
- rewrite Oy,Ow,Ov by(apply Diff;lia);exact(f_equal(fun m=>m a) M).
- intros d i In;cbn [header_offsets List.In] in In;destruct In as [H|[H|[H|[H|[]]]]];injection H as <- <-;apply Diff;lia. }
exists u,last;repeat first[assumption|split];try solve[unfold has_word;rewrite Lu;assumption].
- unfold gas_cell;rewrite K by auto;exact C208.
- unfold gas_cell;rewrite K by auto;exact C224.
- intros i In;unfold gas_cell;rewrite K by auto;unfold operand_offset in In;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m (e+n2w i)%w) M).
Qed.
End Qb9h.

Module QcuF.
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
Import QT QN QU Qat QaU Qkk QSV QHK QQ QcD Qag Qce QdV Qmc Qaj Qaq QaI Qh0 QzT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QLJ.
Definition retains_scratch_ceiling {F} p:=forall (s t:state 64 F) fp ceiling ret,
mapped s ->scratch_below s fp ceiling ->evaluate(p,s)=(Some(panSem.Return ret),t) ->scratch_below t fp ceiling.
Lemma store_scratch_tail {F} a v p:@retains_scratch_ceiling F p ->@retains_scratch_ceiling F (Seq(Store a v)p).
Proof.
intros Safe s t fp ceiling ret M A Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct(store_keeps_bindings _ _ _ _ Put) as [_ G];apply(Safe u t fp ceiling ret (mapped_preserved _ _ _ _ Put M));[unfold scratch_below;rewrite G;exact A|exact Tail].
Qed.
Lemma bind_scratch_tail {F} key shape f args p:@child_callee_safe F f args ->@retains_scratch_ceiling F p ->
@retains_scratch_ceiling F (DecCall key shape f args p).
Proof.
intros Call Safe s t fp ceiling ret M A Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct(Call s u vs pc ls sh fp ceiling ceiling v M A (N.le_refl _) V L B) as [Au _].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(Safe st last fp ceiling ret (mapped_preserved _ _ _ _ B M) Au Tail) end.
Qed.
Lemma counted_scratch_tail {F} k args tail : @retains_scratch_ceiling F tail ->
@retains_scratch_ceiling F (Seq (Call (Some(Some(Local,k),None)) (strlit "htab_count") args) tail).
Proof.
intros Safe s t fp e ret M A Run.
set (p:=Call (Some(Some(Local,k),None)) (strlit "htab_count") args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(p,s)) as [[ex|] u] eqn:Call.
{ injection Run as -> ->;exfalso;exact (frame_statement_exit p eq_refl _ _ _ Call). }
assert (Eq:memory_globals u=memory_globals s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [vs|] in Call;try discriminate Call;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L in Call;try discriminate Call.
destruct (clock s=?0) in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct (evaluate(b,_)) as [[res|] z] eqn:Body in Call;[destruct res|];try discriminate Call.
destruct (negb _) in Call;try discriminate Call;destruct (is_valid_value _ _ _ _) in Call;try discriminate Call;injection Call as <-.
rewrite (proj1 M) in L;exact (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) Body). }
pose proof (f_equal snd Eq) as G;change (globals u=globals s) in G.
assert (Au:scratch_below u fp e) by (unfold scratch_below;rewrite G;exact A).
exact(Safe u t fp e ret (mapped_preserved _ _ _ _ Call M) Au Run).
Qed.
Theorem bitmap_tail_retains_ceiling {F}:@retains_scratch_ceiling F after_bitmap.
Proof.
apply(bind_scratch_tail _ _ _ _ _ (@child_list_safe F));do 3 apply store_scratch_tail.
apply(bind_scratch_tail _ _ _ _ _ (@child_table_safe F));do 3 apply store_scratch_tail.
apply(bind_scratch_tail _ _ _ _ _ (@count_call_safe F _));apply store_scratch_tail;apply counted_scratch_tail;do 4 apply store_scratch_tail.
intros s t fp ceiling ret M A R;apply return_local_state in R;subst;exact A.
Qed.
End QcuF.

Module Qacs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QU QQ Qb1K QbKS QbyH Qbd8 Qcu Qaap Qdk Qat QaU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scan_return_length {F}(s t:state 64 F) len pc r:mapped s ->has_word s(strlit "pc")pc ->has_word s(strlit "n")len ->
evaluate(jd_loop,s)=(r,t) ->(r=None \/ exists v,r=Some(panSem.Return v)) ->
r=None /\w2n len<=w2n pc+33*jd_rank s.
Proof.
remember(jd_rank s)as rank eqn:R;revert s pc R.
induction rank as[k IH]using(well_founded_induction N.lt_wf_0);intros s pc R M P N Run Flow.
change(evaluate(While jd_test jd_body,s)=(r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s jd_test)as[[[flag]| | ]|]eqn:G;try solve[injection Run as <- <-;destruct Flow as[H|[v H]];discriminate H].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ apply bool_decide_spec in Z;subst flag;injection Run as <- <-;split;[reflexivity|].
cbn[jd_test eval]in G;rewrite P,N in G;change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0);[injection Run as <- <-;destruct Flow as[H|[v H]];discriminate H|].
destruct(evaluate(jd_body,dec_clock s))as[[exit|]u]eqn:E.
{ pose proof(falls_through_sound jd_body eq_refl _ _ _ E)as F0.
destruct exit;try contradiction;injection Run as <- <-;destruct Flow as[H|[returned H]];discriminate H. }
pose proof(jd_advance (dec_clock s) u M E)as Drop.
change(jd_rank u<jd_rank s)in Drop.
destruct(jd_pc_delta (dec_clock s) u pc P E)as(d & Width & Next).
pose proof(counter_effect_sound (strlit "n") jd_body 0 eq_refl (dec_clock s) len N)as Same;rewrite E,(proj1 WORD_ADD_0)in Same.
destruct(IH(jd_rank u) ltac:(lia) u (pc+d)%w eq_refl (mapped_preserved _ _ _ _ E M) Next Same Run Flow)as(Done & Bound).
split;[exact Done|];unfold word_add in Bound;rewrite w2n_n2w in Bound.
pose proof(N.mod_le (w2n pc+w2n d)(dimword 64) ltac:(discriminate));lia.
Qed.
Theorem returning_bitmap_length {F}(s t:state 64 F) len ret:mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros M N Run;rewrite compute_jumpdests_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv & u & last & _ & _ & Alloc & Body & ->).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mu.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Ne:has_word entry(strlit "n")len)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(call_then_return _ _ _ entry last _ Body)as(args & b & lc & rt & value & z & _ & _ & Clear & Scan).
pose proof(mapped_preserved _ _ _ _ Clear (Mu:mapped(set_locals lc(dec_clock entry))))as Mz.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init & end_ & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in Loop end.
assert(P:has_word start(strlit "pc")(n2w 0))by(unfold start,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Len:has_word start(strlit "n")len)by(unfold start,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
change(evaluate(Seq jd_loop bitmap_finish,start)=(Some(panSem.Return ret),end_))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(jd_loop,start))as[r mid]eqn:E.
assert(Flow:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Loop as -> _;right;eauto|auto]. }
destruct(scan_return_length start mid len (n2w 0) r Mz P Len E Flow)as(_ & Bound).
assert(K:jd_rank start<=heapEnd)by(unfold jd_rank;destruct(eval start jd_addr)as[[[w]| | ]|];lia).
change(w2n (n2w 0:word 64))with 0 in Bound;change heapEnd with 33806089704 in K;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import Qbp QJ.
Lemma bitmap_call_length {F}(s t:state 64 F) xs b ls sh v:mapped s ->
QJ.entry_call s(strlit "compute_jumpdests")xs b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists len,b=function_body guestFn_compute_jumpdests /\ has_word(set_locals ls(dec_clock s))(strlit "n")len /\ w2n len+63<dimword 64.
Proof.
intros M (vs & _ & Look & _) Run;unfold lookup_code in Look;rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
rewrite Fn in Look;destruct(_ && _)%bool eqn:Ok;[|discriminate Look].
apply andb_true_iff in Ok as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|k a ks vs' A Tail];subst;inversion Tail as[|k' n ks' rest Sh End_];subst;inversion End_;subst.
destruct(shaped_one n (eq_sym Sh))as[len ->];injection Look as <- <- <-.
assert(N:has_word(set_locals (FUPDATE_LIST FEMPTY [(strlit "code",a);(strlit "n",ValWord len)]) (dec_clock s))(strlit "n")len)by reflexivity.
exists len;split;[reflexivity|split;[exact N|eapply returning_bitmap_length;[|exact N|exact Run];exact M]].
Qed.
End Qacs.

Module QbPJ.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import QzT QqQ.
Import Qaap QbyH Qbd8.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Import QciP QbM QLJ.
Import QbCy QcuF.
Import Qacs.
Theorem returned_operand_fields_kept {F} (s t:state 64 F) e msg fp sp ret :
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
scratch_below t fp sp /\ forall i,operand_offset i ->gas_cell t e i=gas_cell s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;destruct(memory s (msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
pose proof(returning_bitmap_length entry z len rv Map eq_refl Call)as Fit.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next) with (globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
assert(Em:empty_word u).
{ destruct Empty as [v V];exists v;rewrite Gu;change(globals next) with (globals z);rewrite Gl,FLOOKUP_UPDATE;exact V. }
assert(Eu:has_word u (strlit "e")e) by(unfold has_word;rewrite Lu;exact En).
assert(K:word_locals [strlit "msg"] u) by(intros k [<-|[]];exists msg;unfold has_word;rewrite Lu;exact Mn).
assert(MapU:mapped u) by(exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call Map:mapped next))).
split.
{ assert(Ceiling:scratch_below u fp sp).
{ exists bm;rewrite Gu;change(globals next) with (globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
exact(bitmap_tail_retains_ceiling u last fp sp ret MapU Ceiling End). }
intros i I;assert(Small:i<280 /\ i<>80) by(unfold operand_offset in I;lia).
assert(Slot:QbCy.release_slot i e (e+n2w i)%w) by(repeat split;try lia).
unfold gas_cell;change(memory last (e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(frame_tail_keeps_operand i I u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End QbPJ.

Module QbVC.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import QzT QqQ.
Import Qa46 QJC.
Import QQ.
Import Qk3 QbGe QbVw QbM.
Import Qb1Q.
Import QawQ QazO Qb9h QbPJ QbCy.
Lemma fresh_frame_zero_words {F} (s z:state 64 F) base pc ls sh value:
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->zero_words_before z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(zeroed_word_range 280 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room E).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem initialized_operand_stack {F} (s t:state 64 F) e msg sm fm ret:
mapped s ->empty_word s ->child_arena s e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "stack_mark")sm ->has_word s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
exists base,w2n base+1024<=w2n e /\child_arena t base /\gas_cell t e 8=panSem.Word base /\gas_cell t e 16=panSem.Word(n2w 0) /\gas_cell t e 232=panSem.Word(n2w 32) /\gas_cell t e 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map) as C.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & Clean).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cv.
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\
has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "stack_mark") sm /\ has_word entry (strlit "stk") stack)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(return_after_store _ _ _ _ _ _ Stores) as (x & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lx Gx].
destruct(stored_word entry x _ (local_arg "stack_mark") _ sm (increment_eval _ _ _ (n2w 208) De0) Sm0 Put) as (_ & W208 & Ox).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct(return_after_store _ _ _ _ _ _ T1) as (y & Put8 & T2).
destruct(store_keeps_bindings _ _ _ _ Put8) as (Ly & Gy).
destruct(stored_word x y _ (local_arg "stk") _ stack (increment_eval _ _ _ (n2w 8) Ex) Sx Put8) as (_ & W8 & Oy).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct(return_after_store _ _ _ _ _ _ T2) as (w & Put232 & Tail).
destruct(store_keeps_bindings _ _ _ _ Put232) as (Lw & Gw).
destruct(stored_word y w _ (panLang.Const(n2w 32)) _ (n2w 32) (increment_eval _ _ _ (n2w 232) Ey) eq_refl Put232) as (_ & W232 & Ow).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).
assert(Cell:gas_cell w e 208=panSem.Word sm).
{ unfold gas_cell;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (Cw:code w=guest_table).
{ pose proof (evaluate_code_invariant _ _ _ _ Tail) as Last.
pose proof (evaluate_code_invariant _ _ _ _ Stores) as Earlier.
rewrite Last in Earlier;exact (eq_trans Earlier (eq_trans Cv (eq_trans Cz C))). }
assert(Mw:mapped w) by(exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map))).
destruct(header_operand_context _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as (u & last & R208 & R224 & Keep & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as (f & p & Fp & Sp & Ord & Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi)) in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low)) in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as <-;injection Low as <-;specialize(Cap Ord);change(w2n stack+1024<=w2n p) in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as (oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change (FLOOKUP (globals z) (strlit "scratch_ptr")=Some(ValWord hi)) in Hi.
change (FLOOKUP (globals z) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize (Cap Ordered);change (w2n stack+1024<=w2n oldsp) in Cap.
assert (Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack)) by (rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:empty_word u).
{ destruct Empty as [v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals z);rewrite Gz;exact V0. }
destruct Au as (lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W16:gas_cell w e 16=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:gas_cell w e 128=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(returned_operand_fields_kept _ _ _ _ _ _ _ (MapU Mw) EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End) as [FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(gas_cell last e 8=panSem.Word stack /\gas_cell last e 16=panSem.Word(n2w 0) /\gas_cell last e 232=panSem.Word(n2w 32) /\gas_cell last e 128=panSem.Word(n2w 0)).
rewrite !K,!Keep by(unfold operand_offset;auto).
repeat split;[unfold gas_cell;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
End QbVC.

Module Qbj5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qb1G Qatl.
Import QaCR QaHQ QaGg QaJR QciE QaPA.
Lemma product_window a b ds last :
List.length a=8%nat -> List.length b=8%nat -> digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
computed_outputs a b=(ds,last) -> List.length ds=7%nat /\ last<base32 /\ digit_sum ds+base32^7*last<2*bn_prime /\
equivalent (montgomery_radix*canonical_reduce(digit_sum ds+base32^7*last)) (digit_sum a*digit_sum b).
Proof.
intros A B Product;unfold computed_outputs;destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;intro U.
destruct (lower_trace a b 8 0 [] 0 m c eq_refl ltac:(lia) L) as (ms & -> & Len & Small & T).
destruct (upper_trace a b ms 7 8 c ds last ltac:(lia) U) as [Out High].
assert (Eq:digit_sum a*digit_sum b+digit_sum ms*bn_prime=montgomery_radix*(digit_sum ds+base32^7*last)).
{ apply full_montgomery_balance;try assumption.
change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply trace_append;[exact T|exact High]. }
pose proof(digits_below_radix _ Small) as M;rewrite Len in M;change (digit_sum ms<montgomery_radix) in M.
assert (P:2*bn_prime<montgomery_radix) by (vm_compute;reflexivity).
assert (Ubound:digit_sum ds+base32^7*last<2*bn_prime).
{ assert (digit_sum ms*bn_prime<montgomery_radix*bn_prime) by (apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
nia. }
split;[exact Out|split;[|split;[exact Ubound|]]].
-
change montgomery_radix with (base32^7*base32) in P;assert (0<base32^7) by (vm_compute;reflexivity);nia.
- pose proof(f_equal (fun n=>n mod bn_prime) Eq) as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
set(raw:=digit_sum ds+base32^7*last) in *;unfold equivalent,canonical_reduce;destruct(N.ltb_spec raw bn_prime);[symmetry;exact Cong|].
replace(montgomery_radix*raw) with (montgomery_radix*(raw-bn_prime)+montgomery_radix*bn_prime) in Cong by nia;rewrite N.Div0.mod_add in Cong;symmetry;exact Cong.
Qed.
Theorem accumulator_window {F} (s t:state 64 F) a b v :
code s=guest_table -> entry_registers s a b 0 -> List.length a=8%nat -> List.length b=8%nat ->
digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
evaluate(accumulator,s)=(Some(panSem.Return v),t) -> number v (montgomery_product a b).
Proof.
intros C Entry A B Product E;pose proof(lower_execution 8 s 0 a b [] 0 ltac:(lia) eq_refl Entry ltac:(intros i I;lia)) as Low.
unfold montgomery_product;destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;destruct Low as (u & Eu & Fu & Rl).
pose proof(upper_execution 7 u 8 a b m [] c ltac:(lia) eq_refl Eu Fu ltac:(intros i I;lia)) as High.
destruct (upper_columns a b m 8 7 c) as [ds last] eqn:U;destruct High as (z & (_ & _ & _ & Carry & _) & Out & Rh).
assert (Code:code z=guest_table) by (rewrite (run_preserves_code _ u z Rh),(run_preserves_code _ s u Rl);exact C).
assert (Calc:computed_outputs a b=(ds,last)) by (unfold computed_outputs;rewrite L;exact U).
destruct (product_window a b ds last A B Product Calc) as (Len & Small & _).
destruct (packed_outputs z ds last Len Small Out Carry) as (raw & V & Num).
rewrite guest_montgomery_columns in E;change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7) in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact (output_reduction_value z t raw _ v Code V Num E).
Qed.
Theorem fq_mul_window {F} (s t:state 64 F) a b c d e f g h v :
let xs:=[a;b;c;d] in let ys:=[e;f;g;h] in code s=guest_table ->
holds_limbs s (strlit "a") xs -> holds_limbs s (strlit "b") ys ->
limbs_value xs*limbs_value ys<montgomery_radix*bn_prime ->
evaluate(function_body guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->
number v (bn_mul (limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B Product E;rewrite checked_setup_program in E.
set (st:=setup_state xs ys setup_steps s).
assert (Hx:split_digits 8 (limbs_value xs)=limb_parts xs).
{ rewrite <-limb_parts_value;exact (split_digits_unique _ (limb_parts_small xs)). }
assert (Hy:split_digits 8 (limbs_value ys)=limb_parts ys).
{ rewrite <-limb_parts_value;exact (split_digits_unique _ (limb_parts_small ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine (setup_run setup_steps accumulator s a b c d e f g h
(fun ret=>number ret (montgomery_product (limb_parts xs) (limb_parts ys))) checked_setup A B _ _ _ E).
intros r u Run;destruct r as [res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply (accumulator_window st u (limb_parts xs) (limb_parts ys));[unfold st;rewrite setup_code;exact Code|apply setup_entry|reflexivity|reflexivity|rewrite !limb_parts_value;exact Product|exact Run].
Qed.

Lemma column_product_value a b ds last:computed_outputs a b=(ds,last) ->montgomery_product a b=canonical_reduce(digit_sum ds+base32^7*last).
Proof.
unfold computed_outputs,montgomery_product;destruct(lower_columns a b 0 8 [] 0) as [m c];destruct(upper_columns a b m 8 7 c);intros [= <- <-];reflexivity.
Qed.
Local Opaque computed_outputs montgomery_product.
Lemma digit_product_window a b:List.length a=8%nat ->List.length b=8%nat ->digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
montgomery_product a b<bn_prime /\equivalent (montgomery_radix*montgomery_product a b)(digit_sum a*digit_sum b).
Proof.
intros A B Product;destruct(computed_outputs a b) as [ds last] eqn:E.
destruct(product_window _ _ _ _ A B Product E) as (_ & _ & Bound & Cong).
rewrite(column_product_value _ _ _ _ E);split;[|exact Cong].
set(raw:=digit_sum ds+base32^7*last) in *;unfold canonical_reduce;destruct(N.ltb_spec raw bn_prime);lia.
Qed.
Theorem bn_mul_window a b:a<montgomery_radix ->b<montgomery_radix ->a*b<montgomery_radix*bn_prime ->
bn_mul a b<bn_prime /\equivalent (montgomery_radix*bn_mul a b)(a*b).
Proof.
intros A B Product;unfold bn_mul;pose proof(digit_product_window _ _ (split_count 8 a)(split_count 8 b)) as W.
rewrite(split_value 8 a A),(split_value 8 b B) in W;exact(W Product).
Qed.
Lemma mixed_product_size a b:a<montgomery_radix ->b<montgomery_radix ->(a<bn_prime \/ b<bn_prime) ->
a*b<montgomery_radix*bn_prime.
Proof. intros A B [R|R];[rewrite N.mul_comm|];apply N.mul_lt_mono;assumption. Qed.
Local Opaque bn_mul.
Theorem bn_mul_mixed a b:a<montgomery_radix ->b<montgomery_radix ->(a<bn_prime \/b<bn_prime) ->
bn_mul a b<bn_prime /\equivalent (bn_mul a b)(a*b*inverse_radix).
Proof.
intros A B One;destruct(bn_mul_window a b A B (mixed_product_size a b A B One)) as (Bound & H).
split;[exact Bound|];pose proof(equivalent_times _ _ inverse_radix H) as Scaled.
rewrite <-N.mul_assoc,(N.mul_comm (bn_mul a b) inverse_radix),N.mul_assoc in Scaled.
unfold equivalent in *;rewrite <-Scaled,N.Div0.mul_mod.
change((montgomery_radix*inverse_radix) mod bn_prime) with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
End Qbj5.

Module QbmI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qb1G Qatl.
Import QaCR QaHQ QaGg QaJR QciE QaPA.
Import Qbj5 QaQx Q4o QaVd.
Local Opaque bn_mul.
Theorem full_leading_product top lead inv :
top<montgomery_radix -> lead<montgomery_radix -> inv<bn_prime -> equivalent (inv*lead) 1 ->
bn_mul (bn_mul top (bn_mul inv inverse_scale)) lead=top mod bn_prime.
Proof.
intros T L I Unit.
assert (S:inverse_scale<bn_prime) by (vm_compute;reflexivity).
pose proof (proj1 (bn_mul_spec _ _ I S)) as IS.
assert(P:bn_prime<montgomery_radix) by(vm_compute;reflexivity).
destruct(bn_mul_mixed top (bn_mul inv inverse_scale) T ltac:(lia) (or_intror IS)) as (QS & Inner).
destruct(bn_mul_mixed _ _ ltac:(exact(N.lt_trans _ _ _ QS P)) L (or_introl QS)) as (Reduced & Outer).
assert (Eq:equivalent (bn_mul (bn_mul top (bn_mul inv inverse_scale)) lead) top).
{ eapply eq_trans;[exact Outer|].
pose proof (equivalent_times _ _ (lead*inverse_radix) Inner) as Q.
replace (bn_mul top (bn_mul inv inverse_scale)*lead*inverse_radix) with (bn_mul top (bn_mul inv inverse_scale)*(lead*inverse_radix)) by ring.
eapply eq_trans;[exact Q|].
pose proof (equivalent_times _ _ (top*inverse_radix*lead*inverse_radix) (bn_mul_reduced _ _ I S)) as C.
replace (top*bn_mul inv inverse_scale*inverse_radix*(lead*inverse_radix)) with
(bn_mul inv inverse_scale*(top*inverse_radix*lead*inverse_radix)) by ring.
eapply eq_trans;[exact C|].
replace (inv*inverse_scale*inverse_radix*(top*inverse_radix*lead*inverse_radix)) with
((inv*lead)*(inverse_scale*inverse_radix^3*top)) by (change (inverse_radix^3) with (inverse_radix*inverse_radix*inverse_radix);ring).
eapply eq_trans;[exact (equivalent_times _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(equivalent_times (inverse_scale*inverse_radix^3) 1 top ltac:(vm_compute;reflexivity)) as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite N.mod_small in Eq at 1 by exact Reduced;exact Eq.
Qed.

Definition leading_remainder top:=top-top mod bn_prime.
Lemma leading_remainder_multiple top:leading_remainder top=(top/bn_prime)*bn_prime.
Proof.
unfold leading_remainder;pose proof(N.div_mod top bn_prime ltac:(vm_compute;discriminate));nia.
Qed.
Lemma leading_remainder_fixed top:leading_remainder(leading_remainder top)=leading_remainder top.
Proof.
unfold leading_remainder at 1;rewrite leading_remainder_multiple,N.Div0.mod_mul,N.sub_0_r;reflexivity.
Qed.
Lemma stalled_multiplier top inverse:top<montgomery_radix ->inverse<bn_prime ->top mod bn_prime=0 ->
bn_mul top inverse=0.
Proof.
intros T I Z;assert(P:bn_prime<montgomery_radix) by(vm_compute;reflexivity).
destruct(bn_mul_mixed top inverse T ltac:(lia) (or_intror I)) as (B & E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact B.
rewrite N.Div0.mul_mod in E;rewrite (N.Div0.mul_mod top inverse bn_prime),Z in E;exact E.
Qed.
End QbmI.

Module Qbpn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qb1G Qatl.
Import QaCR QaHQ QaGg QaJR QciE QaPA.
Import Qbj5 QaQx Q4o QaVd.
Local Opaque bn_mul.
Import QbmI QaCl Qayw.
Lemma number_radix v n:number v n ->n<montgomery_radix.
Proof. intros(a & b & c & d & _ & <-);exact(limbs_below_modulus [a;b;c;d]). Qed.
Lemma mixed_lookup:FLOOKUP guest_table(strlit "fq_mul")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_mul,quad_shape)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table function_body guestFn_fq_mul.
Lemma multiply_mixed_arguments {F} (s t:state 64 F) q b pc ls sh v av bv:
number av q ->number bv b ->(q<bn_prime \/b<bn_prime) ->code s=guest_table ->
lookup_code(code s)(strlit "fq_mul")[av;bv]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) -> number v(bn_mul q b).
Proof.
intros A B One C L Run;pose proof(mixed_product_size _ _ (number_radix _ _ A)(number_radix _ _ B) One) as Product.
destruct A as (a1 & a2 & a3 & a4 & -> & <-);destruct B as (b1 & b2 & b3 & b4 & -> & <-).
unfold lookup_code in L;rewrite C,mixed_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
eapply(fq_mul_window entry t a1 a2 a3 a4 b1 b2 b3 b4 v C);[reflexivity|reflexivity|exact Product|exact Run].
Qed.
Theorem inverse_leading_residue lead top inverse:fq_inv_result lead inverse ->top<montgomery_radix ->lead<montgomery_radix ->
exists k,number inverse k /\k<bn_prime /\bn_mul(bn_mul top k)lead=top mod bn_prime /\
bn_mul (leading_remainder top) k=0.
Proof.
intros(x & (X & Inv) & Value) T L;exists(bn_mul x inverse_scale);split;[exact Value|].
assert(K:bn_mul x inverse_scale<bn_prime) by(exact(proj1(bn_mul_spec x inverse_scale X ltac:(vm_compute;reflexivity)))).
split;[exact K|split;[apply full_leading_product;try assumption;rewrite N.mul_comm;exact Inv|]].
apply stalled_multiplier;[unfold leading_remainder;lia|exact K|rewrite leading_remainder_multiple;apply N.Div0.mod_mul].
Qed.
End Qbpn.

Module QcuG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import Qa8 Qb81 QaCk QaCl QaAy Q92 QaCS.
Import Qaz8 Qbpn QbmI Qbj5.
Lemma mixed_field_sub {F} (s t:state 64 F) x y v:
code s=guest_table -> local_number s (strlit "a") x -> local_number s (strlit "b") y ->
y<bn_prime -> evaluate(function_body guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
number v (sub_coefficient x y bn_prime).
Proof.
intros C X Y B Run;destruct(N.ltb_spec x y) as [Less|Ge].
- apply(fq_sub_value s t x y v C X Y ltac:(lia) B Run).
- unfold sub_coefficient;
replace (x <? y) with false by (symmetry;apply N.ltb_ge;exact Ge).
exact(field_sub_ordered s t x y v C X Y Ge Run).
Qed.
Theorem mixed_submul_store {F} (s t:state 64 F) x y base shift i :
code s=guest_table -> local_number s (strlit "ai") x -> local_number s (strlit "p") y -> y<bn_prime ->
has_word s (strlit "a") base -> has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
shift+i<13 -> evaluate(submul_write,s)=(None,t) ->
slot_number t base (shift+i) (sub_coefficient x y bn_prime).
Proof.
intros C (av & A & An) (pv & P & Pn) Yb Base Sh Id Bound E.
destruct (seq_done _ _ _ _ E) as (mid & Sub & Rest).
destruct (seq_done _ _ _ _ Rest) as (z & Store & Inc).
destruct (updated_local _ _ _ _ _ Sub) as (args & p & ls & shape & ret & done_ & Args & Look & R & Loc).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,P in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "fq_sub")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_sub,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert (Z:number ret (sub_coefficient x y bn_prime)) by
(apply (mixed_field_sub entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Yb|exact R]) end.
assert (V:eval mid (Var Local(strlit "ai"))=Some ret) by (cbn [eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert (At:eval mid submul_address=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply shifted_slot_addr;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof (@read_only_sound F _ no_reads_sound submul_increment eq_refl z t _ (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C)) Inc) as End.
apply (slot_memory z t);[exact (f_equal fst End)|exact (stored_slot_number mid z submul_address (Var Local(strlit "ai")) base (shift+i) _ ret Bound At V Z Store)].
Qed.
Theorem mixed_submul_iteration {F} (s t:state 64 F) dst src shift i quotient lead top :
code s=guest_table -> has_word s (strlit "a") dst -> has_word s (strlit "b") src ->
has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
local_number s (strlit "q") quotient -> slot_number s src i lead -> slot_number s dst (shift+i) top ->
quotient<bn_prime -> shift+i<13 ->
evaluate(snd submul_loop,s)=(None,t) ->
slot_number t dst (shift+i) (sub_coefficient top (bn_mul quotient lead) bn_prime).
Proof.
intros C A B Sh I (q & Q & Qn) Lead Top Qb Bound Run.
destruct (normal_decl _ _ _ _ _ _ Run) as (bi & u & Read & Bind & ->).
set (sb:=set_var (strlit "bi") bi s) in *.
assert (Bi:number bi lead).
{ eapply (loaded_slot s coeff_addr src i lead bi);[|exact Lead|exact Read].
unfold coeff_addr;rewrite (indexed_eval _ _ _ _ _ 32 B I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & prod & z & last & Vs & Look & Mul & Decl & ->).
cbn [extra.OPT_MMAP eval sb locals set_var set_locals] in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as <-.
pose proof (multiply_mixed_arguments sb z quotient lead p ls sh prod q bi Qn Bi (or_introl Qb) C Look Mul) as Pr.
assert (Memory:memory z=memory s).
{ assert (Cs:code sb=guest_table) by exact C;rewrite Cs in Look.
exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock sb)) z _ C Mul)). }
set (sp:=set_var (strlit "p") prod (set_locals (locals sb) z)) in *.
destruct (normal_decl _ _ _ _ _ _ Decl) as (ai & fin & Ai & Write & ->).
set (sa:=set_var (strlit "ai") ai sp) in *.
assert (Local: has_word sp (strlit "a") dst /\ has_word sp (strlit "s") (n2w shift) /\ has_word sp (strlit "i") (n2w i)).
{ unfold has_word,sp,sb;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as (Da & Ss & Ii).
assert (Num:number ai top).
{ apply (loaded_slot sp submul_address dst (shift+i) top ai (shifted_slot_addr sp dst shift i Da Ss Ii));[apply (slot_memory s);assumption|exact Ai]. }
change (slot_number fin dst (shift+i) (sub_coefficient top (bn_mul quotient lead) bn_prime)).
apply (mixed_submul_store sa fin top (bn_mul quotient lead) dst shift i);[exact (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)| | |exact (proj1(bn_mul_mixed quotient lead (number_radix _ _ Qn) (number_radix _ _ Bi) (or_introl Qb)))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.
End QcuG.

Module Qbvl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import Qa8 Qb81 QaCk QaCl QaAy Q92 QaCS.
Import Qaz8 Qbpn QbmI Qbj5.
Import QcuG Qayw.
Import Logic.Classical_Pred_Type.
Lemma equal_limb_values (xs ys:list(word 64)):length xs=length ys ->limbs_value xs=limbs_value ys ->xs=ys.
Proof.
revert ys;induction xs as [|a xs IH];intros [|b ys] Size Eq;try discriminate Size;[reflexivity|].
cbn [limbs_value] in Eq.
assert(A:=w2n_lt a);assert(B:=w2n_lt b);change (dimword 64) with 18446744073709551616 in A,B.
assert(W:w2n a=w2n b).
{ pose proof(f_equal(fun n=>n mod 18446744073709551616) Eq) as M;cbn beta in M.
rewrite !(N.mul_comm 18446744073709551616),!N.Div0.mod_add in M;rewrite !N.mod_small in M by assumption;exact M. }
assert(a=b) by (rewrite <-(n2w_w2n a),<-(n2w_w2n b);rewrite W;reflexivity).
f_equal;[assumption|apply IH;[injection Size;auto|lia]].
Qed.
Lemma same_slot_value {F} (s t:state 64 F) base i x:
slot_number s base i x ->slot_number t base i x ->
forall k,k<4 ->coefficient_cell t base i k=coefficient_cell s base i k.
Proof.
intros(a & b & c & d & V & A & B & C & D)(e & f & g & h & U & E & G & H & I).
pose proof(equal_limb_values [a;b;c;d] [e;f;g;h] eq_refl (eq_trans V(eq_sym U))) as L.
injection L as <- <- <- <-;intros k K;assert(Cases:k=0 \/ k=1 \/ k=2 \/ k=3) by lia;destruct Cases as [->|[->|[->| ->]]];congruence.
Qed.
Lemma zero_mixed_product b:b<montgomery_radix -> bn_mul 0 b=0.
Proof.
intro B;assert(Z:0<bn_prime) by(vm_compute;reflexivity).
destruct(bn_mul_mixed 0 b ltac:(vm_compute;reflexivity) B (or_introl Z)) as (Bound & E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact Bound;exact E.
Qed.
Theorem zero_submul_memory_step {F} (s t:state 64 F) dst src shift i lead top:
division_args s dst src shift 0 -> has_word s (strlit "i") (n2w i) ->
slot_number s src i lead ->slot_number s dst (shift+i) top ->shift+i<13 ->
evaluate(snd submul_loop,s)=(None,t) -> memory t=memory s.
Proof.
intros (Code & A & B & Sh & Q) I Lead Top Cap Run.
assert(L:lead<montgomery_radix).
{ destruct Lead as (a & b & c & d & <- & _);exact(limbs_below_modulus [a;b;c;d]). }
pose proof(mixed_submul_iteration s t dst src shift i 0 lead top Code A B Sh I Q Lead Top ltac:(vm_compute;reflexivity) Cap Run) as Updated.
rewrite (zero_mixed_product _ L) in Updated;unfold sub_coefficient in Updated.
replace (top <? 0) with false in Updated by (symmetry;apply N.ltb_ge;lia);rewrite N.sub_0_r in Updated.
apply functional_extensionality;intro addr;destruct(classical_dec (outside_slot dst addr (shift+i))) as [Out|Inside].
- exact(submul_iteration_other s t dst shift i Code A Sh I Run addr Out).
- unfold outside_slot in Inside;apply Classical_Pred_Type.not_all_ex_not in Inside;destruct Inside as [k K].
assert(Kb:k<4) by (apply NNPP;intro N;apply K;contradiction).
assert(At:addr=(dst+n2w(32*(shift+i)+8*k))%w) by (apply NNPP;intro N;apply K;auto).
subst addr;exact(same_slot_value s t dst (shift+i) top Top Updated k Kb).
Qed.
End Qbvl.

Module QbCz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import Qa8 Qb81 QaCk QaCl QaAy Q92 QaCS.
Import Qaz8 Qbpn QbmI Qbj5.
Import QcuG Qayw.
Import Logic.Classical_Pred_Type.
Import Qbvl Q4o.
Definition leading_value_progress {F} (orig:state 64 F) dst src shift n q lead top i (s:state 64 F) :=
division_args s dst src shift q /\ slot_number s src n lead /\
(if i<=?n then slot_number s dst (shift+n) top else
slot_number s dst (shift+n) (sub_coefficient top (bn_mul q lead) bn_prime)) /\
forall j k,shift+n<j<13 -> k<4 -> coefficient_cell s dst j k=coefficient_cell orig dst j k.
Lemma full_step_progress {F} (orig s t:state 64 F) dst src shift n q lead top i :
shift+n<13 -> array_disjoint dst src -> q<bn_prime ->
i<=n -> has_word s (strlit "i") (n2w i) -> leading_value_progress orig dst src shift n q lead top i s ->
evaluate(snd submul_loop,dec_clock s)=(None,t) -> leading_value_progress orig dst src shift n q lead top (i+1) t.
Proof.
intros Cap Disjoint Q Active I (Args & Src & Top & High) Run.
pose proof (submul_step_args _ _ _ _ _ _ Args Run) as Args'.
destruct Args as (C & A & B & Sh & Qn).
pose proof (submul_iteration_other (dec_clock s) t dst shift i C A Sh I Run) as Frame.
rewrite (proj2 (N.leb_le _ _) Active) in Top.
split;[exact Args'|];split.
- apply (slot_cells_transfer s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+ destruct (N.leb_spec (i+1) n) as [Earlier|Last].
* apply (slot_cells_transfer s);[intros k K;apply Frame,distinct_slot;lia|exact Top].
* assert (i=n) by lia;subst i;exact(mixed_submul_iteration (dec_clock s) t dst src shift n q lead top C A B Sh I Qn Src Top Q Cap Run).
+ intros j k J K;rewrite <- (High j k J K);apply Frame,distinct_slot;lia.
Qed.
Theorem full_submul_return {F} (s t:state 64 F) dst src shift n q lead top ret :
division_args s dst src shift q -> has_word s (strlit "db") (n2w n) ->
slot_number s src n lead -> slot_number s dst (shift+n) top -> shift+n<13 -> array_disjoint dst src ->
q<bn_prime ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
slot_number t dst (shift+n) (sub_coefficient top (bn_mul q lead) bn_prime) /\
(forall j k,shift+n<j<13 -> k<4 -> coefficient_cell t dst j k=coefficient_cell s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q E.
set (P:=leading_value_progress s dst src shift n q lead top).
assert (Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ unfold P,leading_value_progress;destruct Args as (C & A & B & Sh & v & V & Val).
split;[unfold division_args,has_word,local_number;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite (proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct (submul_routine_fold n P s t ret ltac:(lia) D Start
(fun i u v=>full_step_progress s u v dst src shift n q lead top i Cap Disjoint Q) E) as (last & Post & Mem).
destruct Post as (_ & _ & Zero & High);rewrite (proj2(N.leb_gt (n+1) n) ltac:(lia)) in Zero.
split;[exact(slot_memory last t _ _ _ Mem Zero)|unfold coefficient_cell in *;rewrite Mem;exact High].
Qed.
End QbCz.

Module QbGl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import QaCk Q4o QaCR.
Import QaCl Qa8 QdV.
Import QaU Q92 QaM Qcu QfP.
Import QaCS QZ.
Import QzF QaAy Qa45 Qbcv QaPz QaSi QaZY Qa44.
Import byte alignment.
Import Qaz8 QatI.
Import Qauy.

Import Qatm Qau.
Import QatJ QaI.
Import QbCz Qbvl QbmI Qbpn Qbj5 Qayw.
Lemma slot_number_empty {F} (s:state 64 F) base j x:
slot_number s base j x -> (empty_slot s base j <-> x=0).
Proof.
intros(a & b & c & d & V & A & B & C & D);split.
- intro Z;pose proof(Z 0 ltac:(lia)) as Z0;pose proof(Z 1 ltac:(lia)) as Z1;pose proof(Z 2 ltac:(lia)) as Z2;pose proof(Z 3 ltac:(lia)) as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;exact(eq_sym V).
- intro X;rewrite X in V.
assert(E:=equal_limb_values [a;b;c;d] [n2w 0;n2w 0;n2w 0;n2w 0] eq_refl V).
injection E as -> -> -> ->;intros k K;assert(Cases:k=0 \/ k=1 \/ k=2 \/ k=3) by lia;destruct Cases as [->|[->|[->| ->]]];assumption.
Qed.
Lemma scan_full_leading {F} (s t:state 64 F) base d v x: d<13 ->
slot_number s base d x -> zero_suffix s base (d+1) ->known_degree s base v ->memory t=memory s ->
(x=0 /\ degree_certificate t base d v) \/ (x<>0 /\v=ValWord(n2w d)).
Proof.
intros Cap Slot High K Mem;pose proof(slot_number_empty s base d x Slot) as Empty.
destruct(N.eq_dec x 0) as [Z|NZ].
- left;split;[exact Z|apply(narrow_degree s t base d v Mem);[|exact K]].
intros j k J B;destruct(N.eq_dec d j) as [<-|Diff];[apply(proj2 Empty Z);exact B|apply High;lia].
- right;split;[exact NZ|]. assert(Full:~empty_slot s base d) by (intro H;apply NZ;apply Empty;exact H).
destruct K as [(V & All)|(j & Bound & -> & Nonzero & Tail)].
+ exfalso;apply Full;intros k Kb;apply All;lia.
+ assert(j=d) by (destruct (N.lt_trichotomy j d) as [Less|[Same|More]];[exfalso;apply Full;intros k Kb;apply Tail;lia|exact Same|exfalso;apply Nonzero;intros k Kb;apply High;lia]).
subst j;reflexivity.
Qed.
End QbGl.

Module QbK8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import QaCk Q4o QaCR.
Import QaCl Qa8 QdV.
Import QaU Q92 QaM Qcu QfP.
Import QaCS QZ.
Import QzF QaAy Qa45 Qbcv QaPz QaSi QaZY Qa44.
Import byte alignment.
Import Qaz8 QatI.
Import Qauy.

Import Qatm Qau.
Import QatJ QaI.
Import QbCz Qbvl QbmI Qbpn Qbj5 Qayw.
Import QbGl.
Theorem division_full_tail {F} (s t:state 64 F) dst src d n q lead top :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) -> n<=d<13 ->
local_number s (strlit "cf") q -> slot_number s src n lead ->slot_number s dst d top ->
array_disjoint dst src ->accessible_coefficients s dst ->q<bn_prime ->bn_mul q lead=top mod bn_prime ->
zero_suffix s dst (d+1) ->evaluate(division_tail,s)=(None,t) ->
exists v,locals t=locals s |+ (strlit "d0",v) /\slot_number t src n lead /\
slot_number t dst d (leading_remainder top) /\ zero_suffix t dst (d+1) /\
((leading_remainder top=0 /\degree_certificate t dst d v) \/ (leading_remainder top<>0 /\v=ValWord(n2w d))).
Proof.
intros C D S D0 D1 Bound Qn Lead Top Apart Access Q Product High E.
destruct(seq_done _ _ _ _ E) as (u & Sub & Deg).
destruct(submul_call_entry s u dst src d n q C D S D0 D1 (proj1 Bound) Qn Sub) as (ent & fin & ret & Args & Db & Me & Run & Mu & Loc).
assert(Sum:d-n+n=d) by lia.
assert(Lead':slot_number ent src n lead) by (apply(slot_memory s);assumption).
assert(Top':slot_number ent dst (d-n+n) top) by (rewrite Sum;apply(slot_memory s);assumption).
destruct(full_submul_return ent fin dst src (d-n) n q lead top ret Args Db Lead' Top' ltac:(lia) Apart Q Run) as (Val & Above).
rewrite Sum,Product in Val;unfold sub_coefficient in Val;replace(top <? top mod bn_prime) with false in Val by (symmetry;apply N.ltb_ge,N.Div0.mod_le).
rewrite Sum in Above.
assert(HighU:zero_suffix u dst (d+1)).
{ intros j k J K;unfold coefficient_cell;rewrite Mu;change(coefficient_cell fin dst j k=panSem.Word(n2w 0)).
rewrite Above by lia;unfold coefficient_cell;rewrite Me;apply High;lia. }
assert(Lfin:slot_number fin src n lead).
{ apply(slot_cells_transfer ent);[|exact Lead'];intros k K;apply(outside_array_return ent fin dst src (d-n) n q ret _ Args Db ltac:(lia));[intros;apply Apart;lia|exact Run]. }
assert(Au:accessible_coefficients u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access. }
assert(Du:has_word u (strlit "r0") dst) by(unfold has_word;rewrite Loc;exact D).
destruct(assigned_degree u t _ dst (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C) Du Au Deg) as (v & Slots & Mt & Know).
assert(U:slot_number u dst d (leading_remainder top)) by (apply(slot_memory fin);assumption).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[apply(slot_memory fin);[exact(eq_trans Mt Mu)|exact Lfin]|]].
split;[apply(slot_memory u);assumption|split;[unfold zero_suffix,coefficient_cell in *;rewrite Mt;exact HighU|]].
exact(scan_full_leading u t dst d v _ (proj2 Bound) U HighU Know Mt).
Qed.
End QbK8.

Module QbVD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import QaCk Q4o QaCR.
Import QaCl Qa8 QdV.
Import QaU Q92 QaM Qcu QfP.
Import QaCS QZ.
Import QzF QaAy Qa45 Qbcv QaPz QaSi QaZY Qa44.
Import byte alignment.
Import Qaz8 QatI.
Import Qauy.

Import Qatm Qau.
Import QatJ QaI.
Import QbCz Qbvl QbmI Qbpn Qbj5 Qayw.
Import QbGl.
Import QbK8 QatK.
Theorem full_division_iteration {F} (s t:state 64 F) dst src qbase d n lead top inverse :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "q") qbase -> has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) ->
FLOOKUP(locals s)(strlit "linv")=Some inverse -> fq_inv_result lead inverse ->
n<=d<13 -> slot_number s src n lead -> slot_number s dst d top ->
array_disjoint dst src -> array_disjoint qbase dst -> array_disjoint qbase src ->
accessible_coefficients s dst -> zero_suffix s dst (d+1) ->
evaluate(division_iteration,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ slot_number t src n lead /\slot_number t dst d (leading_remainder top) /\zero_suffix t dst (d+1) /\
((leading_remainder top=0 /\degree_certificate t dst d v) \/ (leading_remainder top<>0 /\v=ValWord(n2w d))) /\
exists k, number inverse k /\ bn_mul (leading_remainder top) k=0.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Top Apart Qd Qs Access High E.
assert(L:lead<montgomery_radix) by(destruct Lead as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
assert(T:top<montgomery_radix) by(destruct Top as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
destruct(inverse_leading_residue lead top inverse Inv T L) as (x & X & Xb & Cancel & Stuck).
destruct (normal_decl _ _ _ _ _ _ E) as (tv & u & Read & Bind & ->).
assert (Tn:number tv top).
{ apply (loaded_slot s (indexed_address (strlit "r0") (strlit "d0") 32) dst d top tv);[rewrite (indexed_eval _ _ _ _ _ 32 D D0);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set (st:=set_var (strlit "top") tv s) in *.
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn [extra.OPT_MMAP eval st set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as <-.
pose proof(multiply_mixed_arguments st z top x p ls sh cf tv inverse Tn X (or_intror Xb) C Look Mul) as Cf.
assert (Mz:memory z=memory s).
{ change (code st) with (code s) in Look;rewrite C in Look;exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock st)) z _ C Mul)). }
set (sc:=set_var (strlit "cf") cf (set_locals (locals st) z)) in *.
destruct (seq_done _ _ _ _ Tail) as (mid & Store & End).
assert (Inputs:has_word sc (strlit "q") qbase /\ has_word sc (strlit "d0") (n2w d) /\ has_word sc (strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as (Qc & Dc & Nc & Fc).
assert (Same:forall base,array_disjoint qbase base -> same_coefficients s mid base).
{ intros base Ab j k J K;rewrite (quotient_store_frame sc mid qbase d n cf (bn_mul top x) Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold coefficient_cell;cbn [sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct (QaI.store_keeps_bindings _ _ _ _ Store) as (Lm & Gm).
assert (Cm:code mid=guest_table) by exact (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)).
assert (Ac:accessible_coefficients mid dst).
{ destruct (evaluate_invariants _ _ _ _ Mul) as (Dm & _);destruct (evaluate_invariants _ _ _ _ Store) as (Ds & _).
unfold accessible_coefficients in *;rewrite Ds;change (memaddrs z=memaddrs s) in Dm;change (forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert (Slots:has_word mid (strlit "r0") dst /\ has_word mid (strlit "r1") src /\ has_word mid (strlit "d0") (n2w d) /\ has_word mid (strlit "d1") (n2w n) /\ local_number mid (strlit "cf") (bn_mul top x)).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as (Md & Ms & M0 & M1 & Mn).
destruct (division_full_tail mid fin dst src d n (bn_mul top x) lead top Cm Md Ms M0 M1 Bound Mn
(slot_cells_transfer s mid src n lead (fun k K=>Same src Qs n k ltac:(lia) K) Lead)
(slot_cells_transfer s mid dst d top (fun k K=>Same dst Qd d k (proj2 Bound) K) Top)
Apart Ac (proj1(bn_mul_mixed top x T (number_radix _ _ X) (or_intror Xb))) Cancel
(zero_transfer s mid dst (d+1) (Same dst Qd) High) End) as (v & Loc & Lf & Vf & Hf & Cases).
exists v;split;[|split;[exact Lf|split;[exact Vf|split;[exact Hf|split;[exact Cases|exists x;auto]]]]].
cbn [leave_local set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End QbVD.

Module QbVE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import QaCk Q4o QaCR.
Import QaCl Qa8 QdV.
Import QaU Q92 QaM Qcu QfP.
Import QaCS QZ.
Import QzF QaAy Qa45 Qbcv QaPz QaSi QaZY Qa44.
Import byte alignment.
Import Qaz8 QatI.
Import Qauy.

Import Qatm Qau.
Import QatJ QaI.
Import QbCz Qbvl QbmI Qbpn Qbj5 Qayw.
Import QbGl.
Import QbK8 QatK.
Import QaPB QbVD.
Definition stalled_context {F} (s:state 64 F) dst src qb d n lead top inverse:=
code s=guest_table /\has_word s (strlit "r0") dst /\has_word s (strlit "r1") src /\
has_word s (strlit "q") qb /\has_word s (strlit "d0") (n2w d) /\has_word s (strlit "d1") (n2w n) /\
FLOOKUP(locals s)(strlit "linv")=Some inverse /\slot_number s src n lead /\slot_number s dst d top /\
accessible_coefficients s dst /\zero_suffix s dst (d+1).
Theorem stalled_division_no_exit {F} (s t:state 64 F) dst src qb d n lead top inverse:
n<=d<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
leading_remainder top=top ->top<>0 ->stalled_context s dst src qb d n lead top inverse ->
evaluate(While division_guard division_iteration,s)=(None,t) ->False.
Proof.
intros Bound Inv Apart Qd Qs Fixed NZ.
remember(clock s) as fuel eqn:Fuel;revert s Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s Fuel (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(small_signed_guard s d n ltac:(lia) ltac:(lia) D0 D1) in E.
rewrite(proj2(N.leb_le n d)(proj1 Bound)) in E.
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0) eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s)) as [[res|] u] eqn:Run.
{ pose proof(falls_through_sound division_iteration eq_refl (dec_clock s) u (Some res) Run) as No;destruct res;contradiction || discriminate E. }
destruct(full_division_iteration (dec_clock s) u dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as (v & D0' & Lead' & Top' & High' & Cases & _).
rewrite Fixed in Top',Cases;destruct Cases as [[Z _]|[_ ->]];[contradiction|].
pose proof(evaluate_clock _ _ _ _ Run) as Time;cbn [clock dec_clock set_clock] in Time.
apply(IH (clock u) ltac:(lia) u eq_refl);[|exact E].
unfold stalled_context;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|].
repeat match goal with |- has_word _ (strlit "d0") _ /\ _=>split;[exact D0'|]
| |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
End QbVE.

Module QciU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import QaCk Q4o QaCR.
Import QaCl Qa8 QdV.
Import QaU Q92 QaM Qcu QfP.
Import QaCS QZ.
Import QzF QaAy Qa45 Qbcv QaPz QaSi QaZY Qa44.
Import byte alignment.
Import Qaz8 QatI.
Import Qauy.

Import Qatm Qau.
Import QatJ QaI.
Import QbCz Qbvl QbmI Qbpn Qbj5 Qayw.
Import QbGl.
Import QbK8 QatK.
Import QaPB QbVD.
Import QbVE.
Theorem returning_division_decreases {F} (s t final:state 64 F) dst src qb d n lead top inverse:
n<=d<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
stalled_context s dst src qb d n lead top inverse ->
evaluate(division_iteration,dec_clock s)=(None,t) ->
evaluate(While division_guard division_iteration,t)=(None,final) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\degree_certificate t dst d v /\
slot_number t src n lead /\slot_number t dst d 0.
Proof.
intros Bound Inv Apart Qd Qs (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) Run Tail.
destruct(full_division_iteration (dec_clock s) t dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as (v & D0' & Lead' & Top' & High' & Cases & _).
destruct Cases as [[Zero Cert]|[NZ ->]].
- exists v;rewrite Zero in Top';auto.
- exfalso;apply(stalled_division_no_exit t final dst src qb d n lead (leading_remainder top) inverse Bound Inv Apart Qd Qs (leading_remainder_fixed top) NZ);[|exact Tail].
unfold stalled_context;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|].
repeat match goal with |- has_word _ (strlit "d0") _ /\ _=>split;[exact D0'|]
| |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
End QciU.

Module QbGm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import QaCk Q4o QaCR.
Import QaCl Qa8 QdV.
Import QaU Q92 QaM Qcu QfP.
Import QaCS QZ.
Import QzF QaAy Qa45 Qbcv QaPz QaSi QaZY Qa44.
Import byte alignment.
Import Qaz8 QatI.
Import Qauy.

Import Qatm Qau.
Import QatJ QaI.
Import QbCz Qbvl QbmI Qbpn Qbj5 Qayw.
Import QbGl.
Import QbK8 QatK.
Import QaPB QbVD.
Import QbVE.
Import QciU Qauz QbKT QcE QaF QaN Qfz QQ.


Definition full_context {F} (s:state 64 F) dst src qb n lead inverse :=
mapped s /\ has_word s (strlit "r0") dst /\ has_word s (strlit "r1") src /\ has_word s (strlit "q") qb /\
has_word s (strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse /\
slot_number s src n lead /\ accessible_coefficients s dst.
Lemma arbitrary_slot {F} (s:state 64 F) base d :exists top,slot_number s base d top.
Proof.
exists(limbs_value [limb_at s base d 0;limb_at s base d 1;limb_at s base d 2;limb_at s base d 3]).
do 4 eexists;split;[reflexivity|repeat split;apply every_slot_word].
Qed.
End QbGm.

Module QcLW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaoP QaFK QU Q7C.
Open Scope N_scope.
Local Opaque evaluate.

Import QaK0 QaJQ QaHQ QaGg QaHP Qax0 QacJ QamF Qe5 Qas7.
Import QaJR QN QT QgV Q3F QawP.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaDB QaCj QaHO QaCi Qatl.
Import QaRj QacJ.
Import QaRk QaQx QaEI Qiw.
Import QaSj QaTi QaGf.
Import QaUp Qlk QaPA.
Import Qdf QaVc QhF QaGh QU2.
Import QaZ QaVd Qxv Qf8 Qag QaB QaSk Qgr Qce.
Import QaCk Q4o QaCR.
Import QaCl Qa8 QdV.
Import QaU Q92 QaM Qcu QfP.
Import QaCS QZ.
Import QzF QaAy Qa45 Qbcv QaPz QaSi QaZY Qa44.
Import byte alignment.
Import Qaz8 QatI.
Import Qauy.

Import Qatm Qau.
Import QatJ QaI.
Import QbCz Qbvl QbmI Qbpn Qbj5 Qayw.
Import QbGl.
Import QbK8 QatK.
Import QaPB QbVD.
Import QbVE.
Import QciU Qauz QbKT QcE QaF QaN Qfz QQ.
Import QbGm.
Theorem full_division_exit {F} (s t:state 64 F) dst src qb n lead inverse value :
n<13 -> fq_inv_result lead inverse -> array_disjoint dst src -> array_disjoint qb dst -> array_disjoint qb src ->
full_context s dst src qb n lead inverse -> FLOOKUP(locals s)(strlit "d0")=Some value -> degree_certificate s dst 13 value ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
full_context t dst src qb n lead inverse /\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ degree_certificate t dst n v.
Proof.
intros Cap Inv Apart Qd Qs;remember (clock s) as fuel eqn:Fuel;revert s value Fuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as (M & D & S & Q & D1 & LX & Lead & Ac).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct Cert as [(-> & Zero)|(d & Db & -> & NZ & High)].
- rewrite (sentinel_guard s n Cap D0 D1) in E;change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead Ac)))))))|eexists;split;[exact D0|left;auto]].
- rewrite (small_signed_guard s d n Db Cap D0 D1) in E;destruct (N.leb_spec n d) as [Active|Exit].
2:{ change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead Ac)))))))|exists (ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct (clock s=?0) eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct (evaluate(division_iteration,dec_clock s)) as [[res|] u] eqn:Run.
{ pose proof (falls_through_sound division_iteration eq_refl (dec_clock s) u (Some res) Run) as No;destruct res;contradiction || discriminate E. }
destruct(arbitrary_slot s dst d) as (top & Top).
assert(Context:stalled_context s dst src qb d n lead top inverse) by (unfold stalled_context;repeat first [assumption|exact(proj1 M)|split]).
destruct(returning_division_decreases s u t dst src qb d n lead top inverse (conj Active Db) Inv Apart Qd Qs Context Run E)
as (v & V & Next & Lu & Cleared).
pose proof(evaluate_clock _ _ _ _ Run) as Time;cbn [clock dec_clock set_clock] in Time.
apply (IH (clock u) ltac:(lia) u v eq_refl);[|exact V|apply (ranked_degree_weaken u dst d 13 v);[lia|exact Next]|exact E].
split;[exact (mapped_preserved _ _ _ _ Run M)|].
repeat match goal with |- has_word _ ?key _ /\ _ =>split;[unfold has_word;rewrite (framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite (framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|].
destruct (evaluate_invariants _ _ _ _ Run) as (Dom & _);unfold accessible_coefficients;rewrite Dom;exact Ac.
Qed.
End QcLW.

Module QcLX.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx QbGm QcLW.
Definition full_rotation_inputs {F} (s:state 64 F) n:=exists a b qb x y tmp lead inv v,
n<13 /\fq_inv_result lead inv /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
full_context s a b qb n lead inv /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Definition full_before_lead {F} (s:state 64 F) n:=exists a b qb x y tmp lead v,
mapped s /\has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
n<13 /\0<lead /\slot_number s b n lead /\
accessible_coefficients s a /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Lemma full_inverse_bind {F} (s u:state 64 F) n:
full_before_lead s n ->caller_path reduction_site_mark reduce_then_rotate u read_lead s ->full_rotation_inputs u n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Path.
unfold read_lead in Path;inversion Path;subst.
unfold inverse_bind in H7;inversion H7;subst.
pose proof(marked_entry _ _ _ _ _ H14 eq_refl) as Same;subst u.
assert(Num:number v0 lead).
{ apply(loaded_slot s (indexed_address (strlit "r1")(strlit "d1") 32) b n lead v0);[rewrite(indexed_eval _ _ _ _ _ 32 B D1);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as (vs & Args & Look & _);cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
pose proof(proj1 M) as Code.
assert(Decl:FLOOKUP guest_table(strlit "fq_inv")=Some([(strlit "a",quad_shape)],(function_body guestFn_fq_inv,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s)) with (code s) in Look;rewrite Code,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set (entry:=st) in H11 end.
assert(Answer:fq_inv_result lead v1) by (apply(fq_inv_answer entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s) by (exact(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 9) _ inverse_data entry mid _ Code H11))).
set (u:=set_var(strlit "linv") v1 (set_locals(locals(set_var(strlit "lead") v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u) by exact(mapped_preserved _ _ _ _ H11 (M:mapped entry)).
assert(Cells:forall base,same_coefficients s u base).
{ intros base j k J K;unfold coefficient_cell;change(memory u) with (memory mid);rewrite Mem;reflexivity. }
assert(Degree':degree_certificate u a 13 v).
{ unfold degree_certificate,zero_suffix,empty_slot,coefficient_cell in Degree|-*;change(memory u) with (memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold full_context;split;[exact UM|];unfold has_word;repeat first [solve[unfold accessible_coefficients;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact (slot_memory s u b n lead Mem Slot)|apply(reduced_transfer s u _ (Cells _));assumption|unfold accessible_coefficients in *;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold has_word;repeat first [split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End QcLX.
