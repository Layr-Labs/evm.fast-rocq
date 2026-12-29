From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0024 ProofBatch0001 ProofBatch0025 ProofBatch0013 ProofBatch0026 ProofBatch0006 ProofBatch0021 ProofBatch0002 ProofBatch0023 ProofBatch0034 ProofBatch0010 ProofBatch0009 ProofBatch0003 ProofBatch0004 ProofBatch0005 ProofBatch0014 ProofBatch0018 ProofBatch0022 ProofBatch0019 ProofBatch0011 ProofBatch0017 ProofBatch0020 ProofBatch0028.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.

Module Qkn.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx QCI Qpt QcZ Qbu QbX Qrg QDk Qji.
Inductive launch_chain {F} (start s:state 64 F) (root:word 64):word 64->list(word 64)->Prop:=
|launch_root:Yj s root 16=panSem.Word(n2w 0) ->launch_chain start s root root[]
|launch_child rec prev kind tail:Yj s rec 8=panSem.Word prev ->Yj s rec 16=panSem.Word kind ->
kind<>n2w 0 ->YbLt start s rec ->launch_chain start s root prev tail ->launch_chain start s root rec(rec::tail).




Definition YbM6 root(stack:list(word 64))(P:word 64->Prop):=P(root+n2w 16)%w/\forall rec,List.In rec stack ->
forall off,List.In off[8;16;48;56] ->P(rec+n2w off)%w.
Lemma YbM7 {F}(start s t:state 64 F)root rec stack:
launch_chain start s root rec stack ->clock t<=clock s ->
YbM6 root stack(fun a=>memory t a=memory s a) ->launch_chain start t root rec stack.
Proof.
intros Chain Time;induction Chain;intros(Root&Cells).
- constructor;unfold Yj in*;congruence.
- assert(Keep:forall i,List.In i[8;16;48;56] ->Yj t rec i=Yj s rec i)by(exact(Cells rec(or_introl eq_refl))).
eapply(launch_child _ _ _ rec prev kind);[rewrite Keep by(cbn;auto);assumption|rewrite Keep by(cbn;auto);assumption|assumption| |].
+apply(YbLu _ s _ _ H2 Time);apply Keep;cbn;auto.
+apply IHChain;split;[exact Root|intros r In;exact(Cells r(or_intror In))].
Qed.
End Qkn.

Module QjB.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx QCI Qpt QcZ Qbu QbX Qrg QaZ QcK Qap.
Fixpoint no_body_return(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>no_body_return a&&no_body_return b
|Dec _ _ _ b=>no_body_return b
|panLang.Call(Some(None,Some(_,(_,h))))_ _=>no_body_return h
|_=>falls_through p end.
Lemma YbM8 {F} p:no_body_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[no_body_return];try solve[intros H st fin rv R;exact(Yio _ H _ _ _ R)].
- intros H st fin rv R;destruct(returned_decl _ _ _ _ _ _ _ R)as(x&u&_&B&_);exact(IH p H _ _ _ B).
- intros H st fin rv R;apply Bool.andb_true_iff in H as(A&B);rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection R as ->_;exact(IH p1 A _ _ _ L)|exact(IH p2 B _ _ _ R)].
- intros H st fin rv R;apply Bool.andb_true_iff in H as(A&B);rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval st e)as[[[w]| | ]|];try discriminate R;destruct(negb _);[exact(IH p1 A _ _ _ R)|exact(IH p2 B _ _ _ R)].
- destruct o as[[[dst|][[tag[key h]]|]]|];try solve[intros H st fin rv R;exact(Yio _ H _ _ _ R)].
intros H st fin rv R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(extra.OPT_MMAP _ _)in R;[|discriminate R];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in R;[|discriminate R].
destruct(clock st=?0)in R;[discriminate R|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[o|]z]in R;[destruct o|];try discriminate R;try solve[destruct(negb _)in R;discriminate R].
destruct(bool_decide _)in R;[|discriminate R];destruct(FLOOKUP _ _)in R;[|discriminate R];destruct(_&&_)%bool in R;[|discriminate R];exact(IH h H _ _ _ R).
Qed.
Definition Ycr:=match drop_declarations 11(Yh guestFn_finish_child)with Seq q _=>q|_=>panLang.Skip end.
Example creation_prefix_returns:no_body_return Ycr=true.
Proof. vm_compute;reflexivity. Qed.
End QjB.

Module QSx.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qce QCI QjB Qpe Qph Qbu QbX Qrg QJ Qay.
Theorem YbM9 {F} (s t:state 64 F)child rec parent previous kind msg ret:
code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
YiQ s rec parent previous kind msg -> (forall en:state 64 F,memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->
YeW Ycr en(rec+n2w 8)%w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
destruct(YbLr _ _ _ _ _ _ _ E)as(r&z&R&Body&M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbLr _ _ _ _ _ _ _ Body)as(c&z' &C&Body' &M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell:=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbLr _ _ _ _ _ _ _ E)as(val&z&V&T&Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(YbLr _ _ _ _ _ _ _ Body')as(refund&rz&ReadRefund&RefundBody&RM).
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YEn st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbLr _ _ _ _ _ _ _ Body')as(val&z&_&T&Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>
change q with Ycr in Body';
destruct(Ydq Ycr rest entry _ _(YbM8 _ creation_prefix_returns)Body')as(mid&Pre&After)end.
clear Body';rename After into Body'.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylt(strlit "rec")Ycr eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylt(strlit "parent")Ycr eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ unfold Yj;rewrite(YgR Ycr entry(rec+n2w 8)%w Code(ParentSlot entry eq_refl Re K) (Ycr,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YaXZ _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.

lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YEn pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(Yb6E st last _(eq_trans Cm Code)Body')as(Gev&Gcur);
assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QSx.

Module QnV.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN.
Definition YbMA {F}(start s:state 64 F):=exists root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\launch_chain start s root rec stack.
End QnV.

Module Qa9R.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa.
Definition YbMB:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"main";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"].
Definition YbMC f:=negb(existsb(fun k=>bool_decide(f=k))YbMB).
Example finish_callers_closed:forallb(YaG finish_header YbMC)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example step_excludes_finish:excludes_site finish_header YbMC YfU=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbMD {F}(s t:state 64 F):code s=Yi ->~reached YfU s finish_body t.
Proof. intros C R;discriminate(YaT finish_header YbMC finish_callers_closed YfU s finish_body t C step_excludes_finish R). Qed.
End Qa9R.

Module QLZ.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa QaE Qx4 Qa9R Qac QaJ Qat Qfa Qag.
Definition YzR:=match Ybv with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YHJ:=match Ybv with If _ p _=>p|_=>panLang.Skip end.
Lemma YbME {F}(s u:state 64 F):Ya s(strlit "done")(n2w 0) ->~reached Ybv s finish_body u.
Proof.
intros D R;change(reached(If YzR YHJ panLang.Skip)s finish_body u)in R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Edge&More)];[discriminate Bad|];inversion Edge;subst.
assert(Off:eval t YzR=Some(ValWord(n2w 0)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite D;reflexivity).
match goal with H:eval t YzR=Some(ValWord ?w) |- _=>rewrite Off in H;injection H as<- end.
change(reached panLang.Skip t finish_body u)in More;destruct(Ya2 _ _ _ _ More)as[(Bad&_)|(a&v&Step&_)];[discriminate Bad|inversion Step].
Qed.
Lemma YbMF {F}(s mid u:state 64 F):code s=Yi ->evaluate(YfU,Ya5 s)=(None,mid) ->
reached Ybv mid finish_body u ->Yl mid=Yl s.
Proof.
intros C Select At;destruct(YaN YI YfU(Ya5 s))as(j&J).
destruct(YahL _ _ _ Select J)as[(_&Same&_)|(pc&z&n&_&Call&N& -> &_)].
- exact Same.
- exfalso;eapply YbME;[|exact At].
assert(D:Ya z(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 s)pc)z n C Call N);unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcQ,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QLZ.

Module QhB.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa QaE Qx4 Qa9R Qac QaJ Qat Qfa Qag QLZ QmT Qh0.
Definition excludes_finish:=excludes_site finish_header YbMC.
Lemma YbMG {F} p(s t:state 64 F):code s=Yi ->excludes_finish p=true ->~reached p s finish_body t.
Proof. intros C Q R;discriminate(YaT _ _ finish_callers_closed p s finish_body t C Q R). Qed.
Definition YbMH:=match finish_body with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example finish_suffix_excludes:excludes_finish YbMH=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbMI {F}(s t:state 64 F):code s=Yi ->reached finish_body s finish_body t ->t=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_& ->)|(q&u&E&Tail)];[reflexivity|].
change(child_run(Dec(strlit "rec")One(Var Global(strlit "cur_cont"))YbMH)s q u)in E;inversion E;subst;exfalso;lazymatch type of Tail with reached _ ?st _ _=>exact(YbMG YbMH st t C finish_suffix_excludes Tail)end.
Qed.
Definition Yw5:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]:prog 64.
Definition YHC:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err2",Yw5))))(strlit "finish_child")[].
Definition YfL:=Dec(strlit "err2")One(panLang.Const(n2w 0))YHC.
Definition YYE:=If YkW Ypc YfL.
Example choose_child_shape:YHJ=Seq panLang.Skip(Seq(panLang.Call(Some(None,None))(strlit "frame_epilogue")[])YYE).
Proof. reflexivity. Qed.
Lemma YbMJ {F}(s t:state 64 F):code s=Yi ->reached YHC s finish_body t ->Yy t=Yy s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YHC in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C finish_decl L)as ->end.
lazymatch type of Tail with reached finish_body ?entry _ _=>pose proof(YbMI entry t C Tail)as ->end;reflexivity.
- exfalso;lazymatch type of Tail with reached _ ?st _ _=>refine(YbMG Yw5 st t _ eq_refl Tail)end.
lazymatch goal with H:evaluate(_,_)=(Some(Exception _ _),?st) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end.
Qed.
Lemma YbMK {F}(s t:state 64 F):code s=Yi ->reached YYE s finish_body t ->Yy t=Yy s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|];unfold YYE in Edge;inversion Edge;subst.
match goal with H:eval _ YkW=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0)))in Tail end.
- exfalso;exact(YbMG Ypc _ _ C eq_refl Tail).
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&v&E&More)];[discriminate Bad|];unfold YfL in E;inversion E;subst.
lazymatch type of More with reached YHC ?st _ _=>exact(YbMJ st t C More)end.
Qed.
End QhB.

Module Qd1.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa QaE Qx4 Qa9R Qac QaJ Qat Qfa Qag QLZ QbX Qrg QhB Qkn QaM Qce Qah QmT Qay.
Definition epilogue_call:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].




Lemma YbML {F}(s u:state 64 F):code s=Yi ->reached Ybv s finish_body u ->
exists t,evaluate(epilogue_call,s)=(None,t) /\reached YYE t finish_body u.
Proof.
intros C R;change(reached(If YzR YHJ panLang.Skip)s finish_body u)in R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with H:eval _ YzR=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0)))in Tail end.
2:exfalso;exact(YbMG panLang.Skip _ _ C eq_refl Tail).
rewrite choose_child_shape in Tail.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&mid&E&More)];[discriminate Bad|];inversion E;subst.
- exfalso;exact(YbMG panLang.Skip _ _ C eq_refl More).
- match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
destruct(Ya2 _ _ _ _ More)as[(Bad&_)|(b&v&E2&Rest)];[discriminate Bad|];inversion E2;subst.
+exfalso;exact(YbMG epilogue_call _ _ C eq_refl Rest).
+eexists;split;eassumption.
Qed.
End Qd1.

Module QIe.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QY Q8x QbD Qam Qcx Qak Qax Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa QaE Qx4 Qa9R Qac QaJ Qat Qfa Qag QLZ QbX Qrg QhB Qkn QaM Qce Qah QmT Qay Qh0 Qa0 QbL Qbf Qd1 QaD Qpk.
Lemma YbMM {F}(s t:state 64 F):evaluate(Ypc,s)=(None,t) ->Ya t(strlit "go")(n2w 0).
Proof.
intros E;destruct(Ya4 _ _ _ _ E)as(x&_&More);destruct(Ya4 _ _ _ _ More)as(y&_&Assign).
destruct(YcX _ _ _ _ Assign)as(v& [= <-] & ->);apply YaS.
Qed.
Lemma YbMN {F}(s t:state 64 F):evaluate(YYE,s)=(None,t) ->
~Ya t(strlit "go")(n2w 0) ->
exists u,evaluate(YHC,set_var(strlit "err2")(ValWord(n2w 0))s)=(None,u) /\t=YcQ s u(strlit "err2").
Proof.
intros E Again;unfold YYE in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YkW)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[exfalso;apply Again;exact(YbMM _ _ E)|].
destruct(YdU _ _ _ _ _ _ E)as(x&u& [= <-] &Call&End);exists u;auto.
Qed.
Theorem continuing_cleanup {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybv,s)=(None,t) ->
~Ya t(strlit "go")(n2w 0) ->
exists mid u,evaluate(epilogue_call,s)=(None,mid) /\evaluate(YHC,set_var(strlit "err2")(ValWord(n2w 0))mid)=(None,u) /\t=YcQ mid u(strlit "err2").
Proof.
intros Done E Again;change(evaluate(If YzR YHJ panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(On:eval s YzR=Some(ValWord(n2w 1)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite choose_child_shape in E.
destruct(Ya4 _ _ _ _ E)as(z&Skip&Work);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya4 _ _ _ _ Work)as(mid&Epi&B);destruct(YbMN _ _ B Again)as(u&Call&Eq);exists mid,u;auto.
Qed.
End QIe.

Module Qjo.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0 QaX QnV.
Definition YjJ {F}(s u:state 64 F)pc:=YcQ s
(YcQ(Ya5 s)(YcQ(set_var(strlit "pc")pc(Ya5 s))u(strlit "err"))(strlit "pc"))(strlit "done").
Theorem YbMO {F}(s t:state 64 F):code s=Yi ->evaluate(YV,s)=(None,t) ->
((exists mid fin,evaluate(YfU,Ya5 s)=(None,mid) /\Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\
evaluate(Ybv,mid)=(None,fin) /\t=YcQ s fin(strlit "done")) \/
(exists pc u,eval s(Yba(strlit "ev")0)=Some pc/\evaluate(YA,Ybm(Ya5 s)pc)=(None,u) /\
t=YjJ s u pc)).
Proof.
intros C E;destruct(YaN YI YV s)as(k&W).
destruct(YahK _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YahQ _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(YahL _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- left;exists mid,fin;auto 8.
- right;destruct(YRK _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 s)pc)u n C Call N).
unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YahR last fin h Dl Finish H)as(-> & ->).
exists pc,u;split;[exact Pc|split;[exact Call|reflexivity]].
Qed.
End Qjo.

Module QAM.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV Qjo QJ Qaa QbL Qbf.
Lemma YbMP {F} root(start s t:state 64 F)g q:
reached root start(If g YahI q)s ->evaluate(If g YahI q,s)=(None,t) ->
t=set_var(strlit "done")(ValWord(n2w 1))s \/reached root start q s/\evaluate(q,s)=(None,t).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
pose proof(branch_run(F:=F)g YahI q s w G)as B;destruct(negb _)in B,Run.
- destruct(YcX _ _ _ _ Run)as(x& [= <-] & ->);left;reflexivity.
- right;split;[eapply reached_child;eassumption|exact Run].
Qed.
Lemma YbMQ {F} root(start s t:state 64 F)k sh e q:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(None,t) ->
exists x u,eval s e=Some x/\reached root start q(set_var k x s) /\evaluate(q,set_var k x s)=(None,u) /\t=YcQ s u k.
Proof.
intros At E;pose proof E as R;destruct(YdU _ _ _ _ _ _ E)as(x&u&X&Body& ->).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite X in R;destruct(bool_decide _)eqn:Sh in R;[apply bool_decide_spec in Sh|discriminate R].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem YbMR {F} root(start s t:state 64 F):
reached root start YfU s ->evaluate(YfU,s)=(None,t) ->
(Ya t(strlit "done")(n2w 1) /\Yl t=Yl s) \/
exists pc u,eval s(Yba(strlit "ev")0)=Some pc/\reached root start YA(Ybm s pc) /\
evaluate(YA,Ybm s pc)=(None,u) /\t=YcQ s(YcQ(set_var(strlit "pc")pc s)u(strlit "err"))(strlit "pc").
Proof.
intros At Run;destruct(YbMP _ _ _ _ _ _ At Run)as[->|(A&T)];[left;split;[apply YaS|reflexivity]|].
destruct(YbMP _ _ _ _ _ _ A T)as[->|(B&V)];[left;split;[apply YaS|reflexivity]|].
destruct(YbMQ _ _ _ _ _ _ _ _ B V)as(pc&z&Pc&D&Q& ->).
destruct(YbMP _ _ _ _ _ _ D Q)as[->|(H&Next)].
{ left;split;[|reflexivity];unfold Ya,YcQ;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(YbMQ _ _ _ _ _ _ _ _ H Next)as(x&u& [= <-] &Reach&Call& ->).
right;exists pc,u;auto.
Qed.
End QAM.

Module QNZ.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QY Q8x QbD Qam Qcx Qak Qax Qdh QdO QaX Qb4 Qep Qbe QnV Qbl Qaa QaE Qx4 Qa9R Qac QaJ Qat Qfa Qag QLZ QbX Qrg QhB Qkn QaM Qce Qah QmT Qay Qh0 Qa0 QbL Qbf Qd1 QaD Qpk QIe QAM.
Lemma YbMS {F} root(start s t:state 64 F)g p q:reached root start(If g p q)s ->evaluate(If g p q,s)=(None,t) ->
(reached root start p s/\evaluate(p,s)=(None,t)) \/(reached root start q s/\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run g p q s w G)as Step;destruct(negb _)in Step,E;[left|right];split;try exact E;eapply reached_child;eassumption.
Qed.
Theorem YbMT {F} root(start s t:state 64 F):reached root start Ybv s ->
Ya s(strlit "done")(n2w 1) ->evaluate(Ybv,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->
exists mid u,let call:=set_var(strlit "err2")(ValWord(n2w 0))mid in evaluate(epilogue_call,s)=(None,mid) /\
reached root start YHC call/\evaluate(YHC,call)=(None,u) /\t=YcQ mid u(strlit "err2").
Proof.
intros At Done E Again.
assert(On:eval s YzR=Some(ValWord(n2w 1)))by(cbn[YzR Ybv YV Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
pose proof(branch_run YzR YHJ panLang.Skip s _ On)as Arm.
change(child_run Ybv s YHJ s)in Arm.
assert(W:reached root start YHJ s)by(eapply reached_child;eassumption).
change(evaluate(If YzR YHJ panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite On in E;change(evaluate(YHJ,s)=(None,t))in E.
rewrite choose_child_shape in W,E;destruct(Ya4 _ _ _ _ E)as(z&Skip&Work);pose proof Skip as S;rewrite evaluate_eqn in S;injection S as<-.
assert(N:reached root start(Seq epilogue_call YYE)s)by(eapply reached_child;[exact W|eapply seq_right_run;exact Skip]).
destruct(Ya4 _ _ _ _ Work)as(mid&Epi&Do).
assert(K:reached root start YYE mid)by(eapply reached_child;[exact N|eapply seq_right_run;exact Epi]).
destruct(YbMS _ _ _ _ _ _ _ K Do)as[(_&R)|(Visit&Body)];[exfalso;apply Again;exact(YbMM _ _ R)|].
destruct(YbMQ _ _ _ _ _ _ _ _ Visit Body)as(x&u& [= <-] &Hit&Invoke&End).
exists mid,u;auto.
Qed.
End QNZ.

Module Qps.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV Qjo QJ Qaa QbL Qbf QAM.
Theorem YbMU {F} root(start s t:state 64 F):
code s=Yi ->reached root start YV s ->evaluate(YV,s)=(None,t) ->
(exists mid fin,reached root start Ybv mid/\evaluate(YfU,Ya5 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\evaluate(Ybv,mid)=(None,fin) /\t=YcQ s fin(strlit "done")) \/
(exists pc u,let call:=Ybm(Ya5 s)pc in reached root start YA call/\
evaluate(YA,call)=(None,u) /\t=YjJ s u pc).
Proof.
intros C At E;destruct(YbMQ _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya4 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YfU(Ya5 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMR _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaN YI YA(Ybm(Ya5 s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 s)pc)u n C Call N);
unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaN YI Ybv last)as(j&J);destruct(YahR _ _ _ Dl Right J)as(-> &_).
exists pc,u;auto.
Qed.
End Qps.

Module QaU.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ Qag Qac QaD.

Definition Yaf(r:option(result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
End QaU.

Module Qa9S.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ Qag Qac QaD.

Import QaU QaX Qbm Qce Qah Qbu Qrg QbX Qkn.
Definition YbMV(op:N):=existsb(N.eqb op)[240;241;242;244;245;250].
Definition YbMW(p:prog 64):=match p with Raise _ _=>true|_=>false end.
Definition YbMX n:=let op:=N.of_nat n in match Ygc(n2w op)dispatcher with
|Some(_,Some p)=>YbMV op|| (keeps_key(strlit "cur_cont")YmA p&&Ypk p)
|_=>false end.
Example reflected_launch_routes:forallb YbMX Yzz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbMY {F}(s:state 64 F)op:op<256 ->Ya s(strlit "op")(n2w op) ->
exists n p,Ygc(n2w op)dispatcher=Some(n,Some p) /\evaluate(dispatcher,s)=evaluate(p,s) /\
(YbMV op=true \/keeps_key(strlit "cur_cont")YmA p=true/\Ypk p=true).
Proof.
intros Bound Local;assert(In:List.In(N.to_nat op)Yzz)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))reflected_launch_routes _ In)as Q;unfold YbMX in Q;rewrite N2Nat.id in Q.
destruct(Ygc(n2w op)dispatcher)as[[n[p|]]|]eqn:Route;try discriminate Q.
destruct(Yk4 _ _ _ Route s Local)as(_&Eq&_).
exists n,p;split;[reflexivity|split;[exact Eq|]];apply orb_true_iff in Q;destruct Q as[A|B];[left;exact A|right;apply andb_true_iff;exact B].
Qed.


Definition YbMZ {F}(start s:state 64 F)p:=forall root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
launch_chain start s root rec stack ->YbM6 root stack(YeW p s).
End Qa9S.

Module Qa9T.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ.


Example dispatch_declaration:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)).
Proof. vm_compute;reflexivity. Qed.
End Qa9T.

Module QDS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbm QJ QU.
Open Scope N_scope.
Theorem YFy {F} op p n leaf root(start s:state 64 F):
Ygc op p=Some(n,Some leaf) ->Ya s(strlit "op")op ->
reached root start p s ->reached root start leaf s.
Proof.
revert n;induction p;intros n R Word At;cbn[Ygc]in R;try discriminate R.
- destruct(YaEP p1 p2);[injection R as _<-;exact At|].
destruct(Ygc op p1)as[[k[q|]]|]eqn:A;try discriminate R.
+injection R as _<-;eapply IHp1;[reflexivity|exact Word|eapply reached_child;[exact At|constructor]].
+destruct(Ygc op p2)as[[j[q|]]|]eqn:B;try discriminate R.
injection R as _<-;eapply IHp2;[reflexivity|exact Word|].
eapply reached_child;[exact At|apply seq_right_run;exact(proj1(Yk4 _ _ _ A s Word))].
- destruct(dispatch_guard op e)as[b|]eqn:G;[|discriminate R].
pose proof(YaEN _ _ _ _ Word G)as V.
pose proof(branch_run e p1 p2 s _ V)as Branch.
destruct b;cbn in Branch;match type of R with context[Ygc op ?body] =>
destruct(Ygc op body)as[[j[q|]]|]eqn:A;try discriminate R;
injection R as _<-;first[eapply IHp1;[reflexivity|exact Word|]|eapply IHp2;[reflexivity|exact Word|]];
eapply reached_child;[exact At|exact Branch]end.
- injection R as _<-;exact At.
- injection R as _<-;exact At.
Qed.
End QDS.

Module Qbq.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Definition YaW r:=match r with None=>True|_=>Yaf r end.
End Qbq.

Module QDT.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq.
Definition YbMa {F}(start:state 64 F)site f args:=forall s p ls rt r t,
reached QG.entry_call start site s ->YbMA start s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Yaf r ->YbMA start t.


Definition local_destination(dst:option(varkind*varname)):=match dst with Some(Global,_)=>false|_=>true end.
End QDT.

Module Qbw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaU Qbq QDT.
Open Scope N_scope.
Local Opaque evaluate.
Section preservation.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable invariant:state 64 F->Prop.
Hypothesis same:forall s t,Yy t=Yy s ->invariant s ->invariant t.
Definition YdW(p:prog 64):=forall s r t,reached root start p s ->
invariant s ->evaluate(p,s)=(r,t) ->YaW r ->invariant t.
Lemma YbMb a b:YdW a ->YdW b ->YdW(Seq a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Left:reached root start a s)by(eapply reached_child;[exact At|constructor]).
destruct(evaluate(a,s))as[[x|]u]eqn:L in E.
- injection E as<- <-;exact(A _ _ _ Left Live L Flow).
- exact(B _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)) (A _ _ _ Left Live L I)E Flow).
Qed.
Lemma YbMc e a b:YdW a ->YdW b ->YdW(If e a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| | ]|]eqn:V in E;try solve[injection E as<- <-;contradiction].
pose proof(branch_run e a b s w V)as Path;destruct(negb _)in E,Path;
first[exact(A _ _ _(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(B _ _ _(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma YbMd x sh e p:YdW p ->YdW(Dec x sh e p).
Proof.
intros P s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V in E;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in E;[apply bool_decide_spec in Shape|injection E as<- <-;contradiction].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Run in E;injection E as<- <-.
assert(Child:reached root start p en)by(eapply reached_child;[exact At|eapply dec_run;eassumption]).
pose proof(P _ _ _ Child(same s en eq_refl Live)Run Flow)as L.
match goal with|-invariant ?z=>exact(same u z eq_refl L)end.
Qed.
Definition YcE site f args:=forall s p ls rt r t,
reached root start site s ->invariant s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Yaf r ->invariant t.
Lemma YbMe x sh f args p:
YcE(DecCall x sh f args p)f args ->YdW p ->YdW(DecCall x sh f args p).
Proof.
intros Fn Tail s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction];apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o z]eqn:P in E;injection E as<- <-.
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
assert(AtP:reached root start p en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(Tail _ _ _ AtP(same u en eq_refl Before)P Flow)as Last.
match goal with|-invariant ?res=>exact(same z res eq_refl Last)end.
- injection E as<- <-;match goal with|-invariant ?z=>exact(same u z eq_refl(Fn _ _ _ _ _ _ At Live Enter B Flow))end.
Qed.
Lemma YbMf dst f args:local_destination dst=true ->
YcE(panLang.Call(Some(dst,None))f args)f args ->YdW(panLang.Call(Some(dst,None))f args).
Proof.
intros Local Fn s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
destruct dst as[[[|]key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;
match goal with|-invariant ?z=>exact(same u z eq_refl Before)end.
- injection E as<- <-;match goal with|-invariant ?z=>exact(same u z eq_refl(Fn _ _ _ _ _ _ At Live Enter B Flow))end.
Qed.

End preservation.
End Qbw.

Module QDY.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Definition YbMg:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition driver_sequence:=Seq Yca YbMg.
End QDY.

Module Qcy.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ Qbu QbX Qrg QDk Qji Qkn QSx QjB QCI QdO Qbl Qaa Qbe QaX QqN QnV Qab.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qbe QaX Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY QnV Q6r.
Definition Yne {F}(s:state 64 F):=exists ev rec,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Definition YT2:N:=2^65.


Lemma YbMh {F}(s:state 64 F):Yne s ->exists n,Yft s n/\n<=YT2.
Proof.
intros(ev&rec&E&R&K);exists(Ygz s[(ev,rec)]);split.
- exists ev,rec,[(ev,rec)];repeat split;try assumption;constructor;exact K.
- change(Ybi s ev 64+Ybi s ev 192+1+Yhd s ev rec+0<=YT2).
assert(Max:forall off,Ybi s ev off<2^64).
{ intros off;unfold Ybi;destruct(Yj s ev off)as[w];exact(w2n_lt w). }
specialize(Max 64)as Gas;specialize(Max 192)as Spill;unfold Yhd,YT2;destruct(_&&_)%bool;lia.
Qed.
End Qcy.

Module Qbg.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.

Import Qag QcD.
Fixpoint arithmetic_read_only allow(p:prog 64):=match p with
|Primitive _ _ _|panLang.Break|panLang.Continue=>true
|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f
|Call _ _ _=>false
|Seq p q|If _ p q=>arithmetic_read_only allow p&&arithmetic_read_only allow q
|While _ p|Dec _ _ _ p=>arithmetic_read_only allow p
|DecCall _ _ f _ p=>allow f&&arithmetic_read_only allow p
|_=>Ylx allow p end.
Local Opaque Yi evaluate.
Theorem Ydk {F} allow(env:@read_env F allow)p:
arithmetic_read_only allow p=true ->@Y3z F p.
Proof.
induction p;cbn[arithmetic_read_only];try solve[apply(Yf5 allow env)].
- intros Q st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q(set_locals _ st)_ _ C B).
- intros _ st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;reflexivity.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:B;pose proof(IHp1 A _ _ _ C B)as Mem.
destruct o;[injection E as<- <-;exact Mem|exact(eq_trans(IHp2 D _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E)Mem)].
- intros Q st t r C E;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 D _ _ _ C E)].
- intro Q;apply Ya8i,IHp,Q.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as<- <-;reflexivity.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as<- <-;reflexivity.
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try solve[intros H;discriminate H].
all:intros A st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity];
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity];
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as Mem;
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem];
destruct(negb _)in E;try destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;exact Mem.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as Mem.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem].
destruct(_&&_)%bool;[|injection E as<- <-;exact Mem];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
exact(eq_trans(IHp D(set_var m v(set_locals(locals st)u))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Y)Mem).
Qed.
Fixpoint arithmetic_reader(fuel:nat)f:=match fuel with
|O=>false|S n=>match FLOOKUP Yi f with Some(_, (p,_))=>arithmetic_read_only(arithmetic_reader n)p|None=>false end end.
Theorem YbQ {F} fuel:@read_env F(arithmetic_reader fuel).
Proof.
induction fuel as[|n IH];intros f Q;[discriminate Q|];cbn[arithmetic_reader]in Q.
destruct(FLOOKUP Yi f)as[[args[b rt]]|]eqn:D in Q;[|discriminate Q].
intros vs pc ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Ydk _ IH b Q).
Qed.
End Qbg.

Module Qds.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaU Qbq QDT.
Open Scope N_scope.
Local Opaque evaluate.
Import Qbw Qip QfU.
Fixpoint ordinary_with_bytes(p:prog 64):bool:=match p with
|StoreByte _ _=>true
|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_with_bytes q
|Seq x y|If _ x y=>ordinary_with_bytes x&&ordinary_with_bytes y
|_=>ordinary_or_raise p end.
Lemma YfQ {F} p:ordinary_with_bytes p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBc r.
Proof.
induction p;cbn[ordinary_with_bytes];intros H st t r E;try solve[exact(YuI _ H _ _ _ E)].
all:try solve[eapply(Yb98 _ _(IHp H));exact E].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact Logic.I].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
- destruct(eval st e)as[[[w]| | ]|],(eval st e0)as[[[v]| | ]|];try solve[injection E as<- _;exact Logic.I].
destruct(mem_store_byte _ _ _ _ _);injection E as<- _;exact Logic.I.
- apply andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact Logic.I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact Logic.I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact Logic.I].
destruct(clock st=?0);[injection E as<- _;exact Logic.I|];rewrite fix_clock_evaluate in E;destruct(evaluate(pc,_))as[[o|]u];[destruct o|];try solve[injection E as<- _;exact Logic.I].
destruct(_&&_)%bool;[|injection E as<- _;exact Logic.I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
Qed.
Theorem YbMi {F} root(start:state 64 F)(P:state 64 F->Prop)g p:
(forall s t,Yy t=Yy s ->P s ->P t) ->ordinary_with_bytes p=true ->
YdW root start P p ->YdW root start P(While g p).
Proof.
intros Same Safe Body s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->r t At Credit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;contradiction].
destruct(negb _)eqn:On;[|injection E as<- <-;exact Credit].
destruct(clock s=?0)eqn:Tick;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start p(dec_clock s))by(exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))).
assert(Fund:P(dec_clock s))by exact(Same s(dec_clock s)eq_refl Credit).
destruct(evaluate(p,dec_clock s))as[[v|]u]eqn:B.
- pose proof(YfQ p Safe _ _ _ B)as Ord;destruct v;try contradiction;
injection E as<- <-;exact(Body _ _ _ Visit Fund B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in*;lia).
apply(IH(clock u)L u eq_refl r t(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl))) (Body _ _ _ Visit Fund B Logic.I)E Flow).
Qed.
End Qds.

Module QdP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbw QDT Qag QJ Qaf Qao QN QT Qds Qip.
Fixpoint YeR(leaf:prog 64->bool)(callee:funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>YeR leaf callee a&&YeR leaf callee b
|While _ b=>ordinary_with_bytes b&&YeR leaf callee b
|Dec _ _ _ b=>YeR leaf callee b
|DecCall _ _ f _ b=>callee f&&YeR leaf callee b
|Call(Some(dst,None))f _=>local_destination dst&&callee f
|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yy t=Yy s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->YdW root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcE root start P p f args.
Theorem Yyl p:YeR leaf callee p=true ->YdW root start P p.
Proof.
induction p;cbn[YeR];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intro;exact(leaves q H)|]end;try discriminate.
- intro Q;apply YbMd;[exact same|auto].
- rewrite andb_true_iff;intros(A&B);apply YbMb;auto.
- rewrite andb_true_iff;intros(A&B);apply YbMc;auto.
- rewrite andb_true_iff;intros(K&B);apply YbMi;[exact same|exact K|auto].
- lazymatch goal with|-context[match ?kind with _=>_ end]=>destruct kind as[[dst[handler|]]|]end;try discriminate.
rewrite andb_true_iff;intros(L&K);apply YbMf;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q);apply YbMe;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.
End QdP.

Module QwJ.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qbg QqR QdP Qbw QaU Qbq Qao.
Definition YbMj:list funname:=[strlit "move_ether";strlit "emit_transfer_log";strlit "run_precompile"].
Definition YGb f:=existsb(fun k=>bool_decide(f=k))YbMj.
Definition prologue_reads f:=if YGb f then false else arithmetic_reader 3 f.
Local Opaque Yi arithmetic_reader YGb.
Lemma YbMk {F}:@read_env F prologue_reads.
Proof. intros f R;unfold prologue_reads in R;destruct(YGb f)eqn:E in R.
- discriminate R.
- exact(@YbQ F 3 f R). Qed.
Local Transparent arithmetic_reader YGb Yi.
Definition YbMl:=YeR(arithmetic_read_only prologue_reads)(fun f=>prologue_reads f||YGb f).
Example reflected_prologue:YbMl prologue=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque arithmetic_reader prologue_reads YGb Yi.
Definition YbMm {F}(entry:state 64 F)ev rec cap:=forall site f args,
YGb f=true ->YN site f args ->
YcE prologue entry(fun s=>root_credit s ev rec cap)site f args.
Theorem YbMn {F}(entry z:state 64 F)ev rec cap r:
code entry=Yi ->root_credit entry ev rec cap ->YbMm entry ev rec cap ->
evaluate(prologue,entry)=(r,z) ->Yb68 r ->root_credit z ev rec cap.
Proof.
intros Code Fund Actions Body End.
set(P:=fun s:state 64 F=>root_credit s ev rec cap).
assert(Frame:forall s t,Yy t=Yy s ->P s ->P t)by(intros;unfold P in*;eapply YyR;eassumption).
assert(Quote:YdW prologue entry P prologue).
{ refine(Yyl prologue entry P Frame(arithmetic_read_only prologue_reads)(fun f=>prologue_reads f||YGb f)_ _ prologue reflected_prologue).
- intros p Q s rr t At Credit Run Flow;apply(Frame s t);[|exact Credit].
exact(Ydk prologue_reads(@YbMk F)p Q s t rr(YP _ _ Code _ _ At)Run).
- intros site f args K Here;apply orb_true_iff in K as[Read|Mut];[|exact(Actions site f args Mut Here)].
intros s p ls rt rr t At Credit Enter Run Flow;destruct Enter as(vs&Args&Look&Tick).
pose proof(YP _ _ Code _ _ At)as Cs;rewrite Cs in Look.
apply(Frame s t);[|exact Credit];exact(YbMk f Read vs p ls rt Look(set_locals ls(dec_clock s))t rr Cs Run). }
apply(Quote entry r z(reached_root _ _)Fund Body);destruct r;[exact End|contradiction].
Qed.
End QwJ.

Module QjH.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV.
Definition Ypx {F}(s:state 64 F)ev rec:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Lemma YbMo {F}(s:state 64 F)ev rec:Ypx s ev rec<->root_credit s ev rec YT2.
Proof.
split.
- intros(E&C&K);split;[split;[exact E|split;[exact C|constructor;exact K]]|].
assert(Max:forall off,Ybi s ev off<2^64)by(intros off;unfold Ybi;destruct(Yj s ev off)as[w];exact(w2n_lt w)).
pose proof(Max 64);pose proof(Max 192);unfold YT2,spendable;lia.
- intros((E&C&Ch) &Gas);split;[exact E|split;[exact C|]].
inversion Ch as[ec rc K|ec rc par pr kind msg fs NZ L Older];subst;[exact K|inversion Older].
Qed.
Lemma YbMp {F} root(start:state 64 F)site f args ev rec:
code start=Yi ->YmA f=true ->
(forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->
Ypx s ev rec ->YeW p(set_locals ls(dec_clock s))(rec+n2w 16)%w) ->
YcE root start(fun s=>root_credit s ev rec YT2)site f args.
Proof.
intros Code Allowed Foot s p ls rt r t At Credit Enter Run Flow;apply YbMo in Credit.
pose proof(YP _ _ Code _ _ At)as Cs;set(en:=set_locals ls(dec_clock s))in*.
pose proof(YgR p en(rec+n2w 16)%w Cs(Foot s p ls rt At Enter Credit) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter)r t Run)as Mem.
assert(G:forall key,List.forallb(entry_ok key YmA)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yap _ _ Table(p,en)Cs(Yz8 _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YbMo;destruct Credit as(E&C&K);unfold Ypx;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table));split;[exact E|split;[exact C|unfold Yj;rewrite Mem;exact K]].
Qed.
End QjH.

Module QgH.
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
Import Qb7 Qfa QbX Qak QY QN QT.
Open Scope N_scope.
Definition Yrz:prog 64:=Store(Yfn(strlit "cur_cont")24)(Var Local(strlit "snapshot")).
Example snapshot_cut_shape:Yb2X=Seq Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot") [] (Seq Yrz Skip)).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YTO {F} (s t:state 64 F)rec:
code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Yb2X,s)=(None,t) ->
globals t=globals s/\forall addr,addr<>(rec+n2w 24)%w ->memory t addr=memory s addr.
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_locals dec_clock globals]in E.
change(globals(dec_clock s))with(globals s)in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[v|]eqn:V;[|discriminate E].
destruct(_<=?_)eqn:Size;[|discriminate E].
destruct(_&&_)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as[Shape _];apply bool_decide_spec in Shape;destruct v as[atom|fields|nm fields];try discriminate Shape.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Yrz)in E.
cbn[Yrz evaluate_body]in E.
match type of E with context[eval ?u(Yfn _ _)]=>rewrite(Ydx u _ _ 24 Cur)in E end.
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;injection E as<-.
split;[reflexivity|intros addr Sep];apply(YB3 addr(rec+n2w 24)%w[atom] (memaddrs s) (memory s)m);[split;[exact Sep|exact I]|exact Store].
Qed.

Import QaB QZ Qbr Qch QaN QaL Qag.
End QgH.

Module QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak QbD Qaf QU.
Definition YbMq:prog 64:=Seq Yrz Ycg.
Definition YbMr:prog 64:=DecCall(strlit "snapshot")One(strlit "state_snapshot")[]YbMq.
Example root_prepare_tail_shape:prepared=Seq panLang.Skip YbMr.
Proof. reflexivity. Qed.
Definition YbMs(e:exp 64):=match e with Op Add[Var Global k;Const w]=>bool_decide(k=strlit "cur_cont") &&bool_decide(w=n2w 24)|_=>false end.
Definition YbMt(e:exp 64):=match e with Var Local k=>bool_decide(k=strlit "snapshot")|_=>false end.
Definition YbMu(p:prog 64):=match p with panLang.Store a e=>YbMs a&&YbMt e|_=>false end.
Definition YbMv(p:prog 64):=match p with Seq a b=>YbMu a&&Yb61 b|_=>false end.
Definition YbMw(p:prog 64):=match p with DecCall k One f[]b=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&YbMv b|_=>false end.
Definition YbMx(p:prog 64):=match p with Seq panLang.Skip b=>YbMw b|_=>false end.
Example snapshot_origins:YBf Yb61 YbMv Ymj/\
YBf YbMv YbMw Ymj/\YBf YbMw YbMx Ymj.
Proof. vm_compute;repeat split;reflexivity. Qed.
Ltac solve_mark_match H:=repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
Lemma YbMy p:YbMu p=true ->p=Yrz.
Proof.
destruct p;try discriminate;cbn[YbMu];rewrite andb_true_iff;intros(A&B).
unfold YbMs in A;solve_mark_match A;apply andb_true_iff in A as(K&W);apply bool_decide_spec in K,W;subst.
unfold YbMt in B;solve_mark_match B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma YbMz p:YbMv p=true ->p=YbMq.
Proof. destruct p;try discriminate;cbn[YbMv];rewrite andb_true_iff;intros(A&B);rewrite(YbMy _ A),(Yb65 _ B);reflexivity. Qed.
Lemma YbN0 p:YbMw p=true ->p=YbMr.
Proof.
intro H;unfold YbMw in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K&N) &B).
apply bool_decide_spec in K,N;subst;rewrite(YbMz _ B);reflexivity.
Qed.
Lemma YbN1 p:YbMx p=true ->p=prepared.
Proof. intro H;unfold YbMx in H;solve_mark_match H;rewrite(YbN0 _ H);reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
End QgN.

Module QaT.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax Qao.

Import Qck.
Section catalogue.
Variable selected:prog 64->bool.
Fixpoint collect_sites(p:prog 64):list(prog 64):=
(if selected p then[p]else[]) ++match p with
|Seq a b|If _ a b=>collect_sites a++collect_sites b
|While _ a|Dec _ _ _ a|DecCall _ _ _ _ a|Call(Some(_,Some(_,(_,a))))_ _=>collect_sites a
|_=>[]end.
Definition YbN2(d:funname*(list(varname*shape)*(prog 64*shape))):=collect_sites(fst(snd(snd d))).
Definition YeZ root:=collect_sites root++List.flat_map YbN2(functions guestAst).
Lemma YbN3 fs f args p rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(args,(p,rt)) ->
forall q,List.In q(collect_sites p) ->List.In q(List.flat_map YbN2 fs).
Proof.
intros D q I;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply in_flat_map;exists(f,(args,(p,rt)));split;assumption.
Qed.
Lemma YbN4 f args p rt:FLOOKUP Yi f=Some(args,(p,rt)) ->
forall q,List.In q(collect_sites p) ->List.In q(List.flat_map YbN2(functions guestAst)).
Proof. exact(YbN3(functions guestAst)f args p rt). Qed.
Local Opaque guestAst Yi.
Lemma YbN5 {F} root(s:state 64 F)f xs p ls rt:
code s=Yi ->entry_call s f xs p ls rt ->
forall q,List.In q(collect_sites p) ->List.In q(YeZ root).
Proof.
intros C(vs&_&L&_)q I;unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[params[b sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];apply in_or_app;right;exact(YbN4 _ _ _ _ D q I).
Qed.
Lemma YbN6 {F} root(start s:state 64 F)p:code start=Yi ->reached root start p s ->
forall q,List.In q(collect_sites p) ->List.In q(YeZ root).
Proof.
intros Code R;induction R as[|a u b v At IH Edge].
- intros;apply in_or_app;auto.
- pose proof(YP _ _ Code _ _ At)as Cu;destruct Edge;intros q0 I.
all:try solve[eapply YbN5;[exact Cu|eassumption|exact I]].
all:try solve[exact(IH q0 I)].
all:apply IH;cbn[collect_sites];apply in_or_app;right;try assumption.
all:try solve[apply in_or_app;auto].
destruct(negb _)in I;apply in_or_app;auto.
Qed.
Theorem Yc5 {F} root(start s:state 64 F)p:code start=Yi ->reached root start p s ->
selected p=true ->List.In p(YeZ root).
Proof.
intros C R S;apply(YbN6 root start s p C R);destruct p;cbn[collect_sites];apply in_or_app;left;rewrite S;left;reflexivity.
Qed.
End catalogue.
End QaT.

Module QbE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag.
Definition after_open_site:=Seq preparation prepared.
Definition YPG:=Seq panLang.Skip after_open_site.
Definition YbN7(p:prog 64):=match p with Seq _ b=>YbMx b|_=>false end.
Definition YbN8(p:prog 64):=match p with Seq panLang.Skip b=>YbN7 b|_=>false end.
Definition YpH(mark:prog 64->bool)(parent:prog 64):=
YBf mark(YiZ mark)Ymj/\
YeZ(YiZ mark)QG.entry_call=[parent] /\
excludes_site(YhU mark(YiZ mark))(fun _=>true)QG.entry_call=true/\ mark QG.entry_call=false.
Example preparation_origins:YpH YbMx after_open_site/\YpH YbN7 YPG/\YpH YbN8 root_open.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yki {F} mark parent(start s:state 64 F)q:
YpH mark parent ->code start=Yi ->reached QG.entry_call start q s ->mark q=true ->
exists x,reached QG.entry_call start parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&Initial&Off)C At M.
destruct(Yf8 mark _ _ D P QG.entry_call start s q C Initial Off At M)
as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc5 _ _ _ _ _ C R Matched)as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Theorem YbN9 {F}(start s:state 64 F):code start=Yi ->
reached QG.entry_call start prepared s ->exists x u en z ret,
reached QG.entry_call start root_open x/\
reached QG.entry_call start(Yh guestFn_frame_open)en/\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
Ya en(strlit "kind")(n2w 0) /\ (exists msg,Ya en(strlit "msg")msg/\Ya x(strlit "msg")msg) /\Yy en=Yy x/\ Yy u=Yy z/\
reached QG.entry_call start after_open_site u/\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A&B&D).
destruct(Yki _ _ _ _ _ A C R eq_refl)as(u&Ready&Step);unfold after_open_site in Step;inversion Step;subst.
destruct(Yki _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YPG in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Yki _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YP _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Ye9 msg(eq_sym Sh))as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End QbE.

Module QVz.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ Qii.
Theorem YbNA {F} (s t:state 64 F)ev rec tail amount ret:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)+w2n amount=Ygz s((ev,rec)::tail).
Proof.
intros M(Ev&Cur&Ch)Place Amt Run;destruct(Yayc _ _ _ Place)as(Room&Sep).
destruct(YJV s t ev ret Ev Run)as(G&Writes).
assert(Outside:forall a,YaxR ev a ->memory t a=memory s a).
{ intros a H;apply Writes;apply(YTL ev a _ H Room);lia. }
assert(Eff:Yaxb s t ev)by(split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|exact Outside]]).
destruct(Yaxf s t ev rec tail Ch Sep Eff)as(Next&Same).
destruct(Yj s ev 64)as[before]eqn:R.
assert(Dom:memaddrs s(ev+n2w 64)%w)by(apply(Ycf _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(Y2w s t ev before amount ret Ev Amt(YeI _ ev 64 before Ev Dom R)Run)as(after&New&Debit).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact Next]]|].
change(YGA t(ev,rec)+Ygz t tail+w2n amount=YGA s(ev,rec)+Ygz s tail).
rewrite Same;unfold YGA,Yhd,Ybi;cbn[fst snd];unfold Yj in*.
rewrite(Outside _(proj1 Sep 32 ltac:(cbv[YaxV List.In];tauto))),New,R.
assert(Keep:forall i,i<280 ->i<>64 ->i<>184 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i Bound N64 N184;apply Writes;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(Keep 104 ltac:(lia)ltac:(lia)ltac:(lia)),(Keep 192 ltac:(lia)ltac:(lia)ltac:(lia));lia.
Qed.
Import Qag QcD.
Lemma YbNB {F} a e(s t:state 64 F)tag err:
evaluate(Store a e,s)<>(Some(Exception tag err),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x
| |-context[if ?b then _ else _]=>destruct b end;discriminate.
Qed.
Lemma YbNC {F} (s t:state 64 F)tag err:
code s=Yi ->evaluate(Yh guestFn_charge_gas,s)=(Some(Exception tag err),t) ->
Yy t=Yy s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[Yh guestFn_charge_gas body evaluate_body]in E.
destruct(eval s _)as[v|]eqn:V in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st)in E;destruct(evaluate(p,entry))as[o u]eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry))as[[res|]v1]eqn:Guard in Run;
[injection Run as -> <-;exact(Yf5 _ Yg5 guard eq_refl entry v1 _ C Guard)|]end.
exfalso;do 2(rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>let v2:=fresh "next" in destruct(evaluate(Store a e,st))as[[res|]v2]eqn:Put in Run;
[injection Run as -> <-;exact(YbNB a e st _ _ _ Put)|clear Put]end).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.
End QVz.
