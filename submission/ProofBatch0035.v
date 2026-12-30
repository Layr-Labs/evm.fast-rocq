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
Module Qkf.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv QCO Qpz QcZ Qbt QbX Qrx QDm Qja.
Inductive launch_chain {F} (start s:state 64 F) (root:word 64):word 64->list(word 64)->Prop:=
|launch_root:Yj s root 16=panSem.Word(n2w 0) ->launch_chain start s root root[]
|launch_child rec prev kind tail:Yj s rec 8=panSem.Word prev ->Yj s rec 16=panSem.Word kind ->kind<>n2w 0 ->YbLu start s rec ->launch_chain start s root prev tail ->launch_chain start s root rec(rec::tail).
Definition YbM7 root(stack:list(word 64))(P:word 64->Prop):=P(root+n2w 16)%w/\forall rec,List.In rec stack ->forall off,List.In off[8;16;48;56] ->P(rec+n2w off)%w.
Lemma YbM8 {F}(start s t:state 64 F)root rec stack:launch_chain start s root rec stack ->clock t<=clock s ->YbM7 root stack(fun a=>memory t a=memory s a) ->launch_chain start t root rec stack.
Proof.
intros Chain Time;induction Chain;intros(Root&Cells).
- constructor;unfold Yj in*;congruence.
- assert(Keep:forall i,List.In i[8;16;48;56] ->Yj t rec i=Yj s rec i)by(exact(Cells rec(or_introl eq_refl))).
eapply(launch_child _ _ _ rec prev kind);[rewrite Keep by(cbn;auto);assumption|rewrite Keep by(cbn;auto);assumption|assumption| |].
+apply(YbLv _ s _ _ H2 Time);apply Keep;cbn;auto.
+apply IHChain;split;[exact Root|intros r In;exact(Cells r(or_intror In))].
Qed.
End Qkf.
Module Qjr.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv QCO Qpz QcZ Qbt QbX Qrx QaY QcJ Qap.
Fixpoint no_body_return(p:prog 64):bool:=match p with|Seq a b|If _ a b=>no_body_return a&&no_body_return b|Dec _ _ _ b=>no_body_return b|panLang.Call(Some(None,Some(_,(_,h))))_ _=>no_body_return h|_=>falls_through p end.
Lemma YbM9 {F} p:no_body_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[no_body_return];try solve[intros H st fin rv R;exact(Yiq _ H _ _ _ R)].
- intros H st fin rv R;destruct(returned_decl _ _ _ _ _ _ _ R)as(x&u&_&B&_);exact(IH p H _ _ _ B).
- intros H st fin rv R;apply Bool.andb_true_iff in H as(A&B);rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection R as ->_;exact(IH p1 A _ _ _ L)|exact(IH p2 B _ _ _ R)].
- intros H st fin rv R;apply Bool.andb_true_iff in H as(A&B);rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval st e)as[[[w]| | ]|];try discriminate R;destruct(negb _);[exact(IH p1 A _ _ _ R)|exact(IH p2 B _ _ _ R)].
- destruct o as[[[dst|][[tag[key h]]|]]|];try solve[intros H st fin rv R;exact(Yiq _ H _ _ _ R)].
intros H st fin rv R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(extra.OPT_MMAP _ _)in R;[|discriminate R];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in R;[|discriminate R].
destruct(clock st=?0)in R;[discriminate R|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[o|]z]in R;[destruct o|];try discriminate R;try solve[destruct(negb _)in R;discriminate R].
destruct(bool_decide _)in R;[|discriminate R];destruct(FLOOKUP _ _)in R;[|discriminate R];destruct(_&&_)%bool in R;[|discriminate R];exact(IH h H _ _ _ R).
Qed.
Definition Ycs:=match drop_declarations 11(Yi guestFn_finish_child)with Seq q _=>q|_=>panLang.Skip end.
Example creation_prefix_returns:no_body_return Ycs=true.
Proof. vm_compute;reflexivity. Qed.
End Qjr.
Module QSk.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay.
Theorem YbMA {F} (s t:state 64 F)child rec parent previous kind msg ret:code s=Yh ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->YiM s rec parent previous kind msg -> (forall en:state 64 F,memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->Ye0 Ycs en(rec+n2w 8)%w) ->evaluate(Yi guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
destruct(YbLs _ _ _ _ _ _ _ E)as(r&z&R&Body&M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbLs _ _ _ _ _ _ _ Body)as(c&z' &C&Body' &M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbLs _ _ _ _ _ _ _ E)as(val&z&V&T&Mem);lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YEC st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(YbLs _ _ _ _ _ _ _ Body')as(refund&rz&ReadRefund&RefundBody&RM).
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YEC st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbLs _ _ _ _ _ _ _ Body')as(val&z&_&T&Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with Ycs in Body';destruct(Ydv Ycs rest entry _ _(YbM9 _ creation_prefix_returns)Body')as(mid&Pre&After)end.
clear Body';rename After into Body'.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(YlD(strlit "rec")Ycs eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(YlD(strlit "parent")Ycs eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ unfold Yj;rewrite(Yg3 Ycs entry(rec+n2w 8)%w Code(ParentSlot entry eq_refl Re K) (Ycs,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YaXY _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YEC pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6E st last _(eq_trans Cm Code)Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QSk.
Module QnJ.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Definition YbMB {F}(start s:state 64 F):=exists root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\launch_chain start s root rec stack.
End QnJ.
Module Qa9P.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QaC QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Definition YbMC:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"main";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"].
Definition YbMD f:=negb(existsb(fun k=>bool_decide(f=k))YbMC).
Example finish_callers_closed:forallb(YaG finish_header YbMD)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example step_excludes_finish:excludes_site finish_header YbMD YfX=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbME {F}(s t:state 64 F):code s=Yh ->~reached YfX s finish_body t.
Proof. intros C R;discriminate(YaU finish_header YbMD finish_callers_closed YfX s finish_body t C step_excludes_finish R). Qed.
End Qa9P.
Module QL2.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QaC QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Import QaE Qxp Qa9P Qac QaJ Qat Qfe Qah.
Definition Yzc:=match Ybu with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YGY:=match Ybu with If _ p _=>p|_=>panLang.Skip end.
Lemma YbMF {F}(s u:state 64 F):Ya s(strlit "done")(n2w 0) ->~reached Ybu s finish_body u.
Proof.
intros D R;change(reached(If Yzc YGY panLang.Skip)s finish_body u)in R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Edge&More)];[discriminate Bad|];inversion Edge;subst.
assert(Off:eval t Yzc=Some(ValWord(n2w 0)))by(cbn[Yzc Ybu YU Yi guestFn_run_frames body eval];rewrite D;reflexivity).
match goal with H:eval t Yzc=Some(ValWord ?w) |- _=>rewrite Off in H;injection H as<- end.
change(reached panLang.Skip t finish_body u)in More;destruct(Ya2 _ _ _ _ More)as[(Bad&_)|(a&v&Step&_)];[discriminate Bad|inversion Step].
Qed.
Lemma YbMG {F}(s mid u:state 64 F):code s=Yh ->evaluate(YfX,Ya0 s)=(None,mid) ->reached Ybu mid finish_body u ->Yl mid=Yl s.
Proof.
intros C Select At;destruct(YaL YI YfX(Ya0 s))as(j&J).
destruct(YahM _ _ _ Select J)as[(_&Same&_)|(pc&z&n&_&Call&N& -> &_)].
- exact Same.
- exfalso;eapply YbMF;[|exact At].
assert(D:Ya z(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahR(Ybk(Ya0 s)pc)z n C Call N);unfold Ybk,Ya0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcQ,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QL2.
Module Qhr.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QaC QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Import QaE Qxp Qa9P Qac QaJ Qat Qfe Qah QL2 QmY QhU.
Definition excludes_finish:=excludes_site finish_header YbMD.
Lemma YbMH {F} p(s t:state 64 F):code s=Yh ->excludes_finish p=true ->~reached p s finish_body t.
Proof. intros C Q R;discriminate(YaU _ _ finish_callers_closed p s finish_body t C Q R). Qed.
Definition YbMI:=match finish_body with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example finish_suffix_excludes:excludes_finish YbMI=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbMJ {F}(s t:state 64 F):code s=Yh ->reached finish_body s finish_body t ->t=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_& ->)|(q&u&E&Tail)];[reflexivity|].
change(child_run(Dec(strlit "rec")One(Var Global(strlit "cur_cont"))YbMI)s q u)in E;inversion E;subst;exfalso;lazymatch type of Tail with reached _ ?st _ _=>exact(YbMH YbMI st t C finish_suffix_excludes Tail)end.
Qed.
Definition YwS:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]:prog 64.
Definition YGS:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err2",YwS))))(strlit "finish_child")[].
Definition YfN:=Dec(strlit "err2")One(panLang.Const(n2w 0))YGS.
Definition YUY:=If YkZ Yo9 YfN.
Example choose_child_shape:YGY=Seq panLang.Skip(Seq(panLang.Call(Some(None,None))(strlit "frame_epilogue")[])YUY).
Proof. reflexivity. Qed.
Lemma YbMK {F}(s t:state 64 F):code s=Yh ->reached YGS s finish_body t ->Yy t=Yy s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YGS in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C finish_decl L)as ->end.
lazymatch type of Tail with reached finish_body ?entry _ _=>pose proof(YbMJ entry t C Tail)as ->end;reflexivity.
- exfalso;lazymatch type of Tail with reached _ ?st _ _=>refine(YbMH YwS st t _ eq_refl Tail)end.
lazymatch goal with H:evaluate(_,_)=(Some(Exception _ _),?st) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end.
Qed.
Lemma YbML {F}(s t:state 64 F):code s=Yh ->reached YUY s finish_body t ->Yy t=Yy s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|];unfold YUY in Edge;inversion Edge;subst.
match goal with H:eval _ YkZ=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0)))in Tail end.
- exfalso;exact(YbMH Yo9 _ _ C eq_refl Tail).
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&v&E&More)];[discriminate Bad|];unfold YfN in E;inversion E;subst.
lazymatch type of More with reached YGS ?st _ _=>exact(YbMK st t C More)end.
Qed.
End Qhr.
Module QdY.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QaC QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Import QaE Qxp Qa9P Qac QaJ Qat Qfe Qah QL2 QbX Qrx Qhr Qkf QaM Qcc Qag QmY Qay.
Definition epilogue_call:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].
Lemma YbMM {F}(s u:state 64 F):code s=Yh ->reached Ybu s finish_body u ->exists t,evaluate(epilogue_call,s)=(None,t) /\reached YUY t finish_body u.
Proof.
intros C R;change(reached(If Yzc YGY panLang.Skip)s finish_body u)in R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with H:eval _ Yzc=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0)))in Tail end.
2:exfalso;exact(YbMH panLang.Skip _ _ C eq_refl Tail).
rewrite choose_child_shape in Tail.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&mid&E&More)];[discriminate Bad|];inversion E;subst.
- exfalso;exact(YbMH panLang.Skip _ _ C eq_refl More).
- match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
destruct(Ya2 _ _ _ _ More)as[(Bad&_)|(b&v&E2&Rest)];[discriminate Bad|];inversion E2;subst.
+exfalso;exact(YbMH epilogue_call _ _ C eq_refl Rest).
+eexists;split;eassumption.
Qed.
End QdY.
Module QIq.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Import QaE Qxp Qa9P Qac QaJ Qat Qfe Qah QL2 QbX Qrx Qhr Qkf QaM Qcc Qag QmY Qay QhU Qa0 QbJ Qbc QdY QaC Qpq.
Lemma YbMN {F}(s t:state 64 F):evaluate(Yo9,s)=(None,t) ->Ya t(strlit "go")(n2w 0).
Proof.
intros E;destruct(Ya3 _ _ _ _ E)as(x&_&More);destruct(Ya3 _ _ _ _ More)as(y&_&Assign).
destruct(YcY _ _ _ _ Assign)as(v& [= <-] & ->);apply YaS.
Qed.
Lemma YbMO {F}(s t:state 64 F):evaluate(YUY,s)=(None,t) ->
~Ya t(strlit "go")(n2w 0) ->exists u,evaluate(YGS,set_var(strlit "err2")(ValWord(n2w 0))s)=(None,u) /\t=YcQ s u(strlit "err2").
Proof.
intros E Again;unfold YUY in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YkZ)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[exfalso;apply Again;exact(YbMN _ _ E)|].
destruct(YdV _ _ _ _ _ _ E)as(x&u& [= <-] &Call&End);exists u;auto.
Qed.
Theorem continuing_cleanup {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybu,s)=(None,t) ->
~Ya t(strlit "go")(n2w 0) ->exists mid u,evaluate(epilogue_call,s)=(None,mid) /\evaluate(YGS,set_var(strlit "err2")(ValWord(n2w 0))mid)=(None,u) /\t=YcQ mid u(strlit "err2").
Proof.
intros Done E Again;change(evaluate(If Yzc YGY panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(On:eval s Yzc=Some(ValWord(n2w 1)))by(cbn[Yzc Ybu YU Yi guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite choose_child_shape in E.
destruct(Ya3 _ _ _ _ E)as(z&Skip&Work);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya3 _ _ _ _ Work)as(mid&Epi&B);destruct(YbMO _ _ B Again)as(u&Call&Eq);exists mid,u;auto.
Qed.
End QIq.
Module Qje.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS.
Import QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Definition YjN {F}(s u:state 64 F)pc:=YcQ s(YcQ(Ya0 s)(YcQ(set_var(strlit "pc")pc(Ya0 s))u(strlit "err"))(strlit "pc"))(strlit "done").
Theorem YbMP {F}(s t:state 64 F):code s=Yh ->evaluate(YU,s)=(None,t) ->
((exists mid fin,evaluate(YfX,Ya0 s)=(None,mid) /\Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\
evaluate(Ybu,mid)=(None,fin) /\t=YcQ s fin(strlit "done")) \/
(exists pc u,eval s(Ya9(strlit "ev")0)=Some pc/\evaluate(YA,Ybk(Ya0 s)pc)=(None,u) /\
t=YjN s u pc)).
Proof.
intros C E;destruct(YaL YI YU s)as(k&W).
destruct(YahL _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YSx _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(YahM _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- left;exists mid,fin;auto 8.
- right;destruct(YSh _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahR(Ybk(Ya0 s)pc)u n C Call N).
unfold Ybk,Ya0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YahQ last fin h Dl Finish H)as(-> & ->).
exists pc,u;split;[exact Pc|split;[exact Call|reflexivity]].
Qed.
End Qje.
Module QzX.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS.
Import QaJ Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import Qje QJ Qaa QbJ Qbc.
Lemma YbMQ {F} root(start s t:state 64 F)g q:reached root start(If g YahJ q)s ->evaluate(If g YahJ q,s)=(None,t) ->t=set_var(strlit "done")(ValWord(n2w 1))s \/reached root start q s/\evaluate(q,s)=(None,t).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
pose proof(branch_run(F:=F)g YahJ q s w G)as B;destruct(negb _)in B,Run.
- destruct(YcY _ _ _ _ Run)as(x& [= <-] & ->);left;reflexivity.
- right;split;[eapply reached_child;eassumption|exact Run].
Qed.
Lemma YbMR {F} root(start s t:state 64 F)k sh e q:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(None,t) ->exists x u,eval s e=Some x/\reached root start q(set_var k x s) /\evaluate(q,set_var k x s)=(None,u) /\t=YcQ s u k.
Proof.
intros At E;pose proof E as R;destruct(YdV _ _ _ _ _ _ E)as(x&u&X&Body& ->).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite X in R;destruct(bool_decide _)eqn:Sh in R;[apply bool_decide_spec in Sh|discriminate R].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem YbMS {F} root(start s t:state 64 F):reached root start YfX s ->evaluate(YfX,s)=(None,t) ->
(Ya t(strlit "done")(n2w 1) /\Yl t=Yl s) \/exists pc u,eval s(Ya9(strlit "ev")0)=Some pc/\reached root start YA(Ybk s pc) /\
evaluate(YA,Ybk s pc)=(None,u) /\t=YcQ s(YcQ(set_var(strlit "pc")pc s)u(strlit "err"))(strlit "pc").
Proof.
intros At Run;destruct(YbMQ _ _ _ _ _ _ At Run)as[->|(A&T)];[left;split;[apply YaS|reflexivity]|].
destruct(YbMQ _ _ _ _ _ _ A T)as[->|(B&V)];[left;split;[apply YaS|reflexivity]|].
destruct(YbMR _ _ _ _ _ _ _ _ B V)as(pc&z&Pc&D&Q& ->).
destruct(YbMQ _ _ _ _ _ _ D Q)as[->|(H&Next)].
{ left;split;[|reflexivity];unfold Ya,YcQ;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(YbMR _ _ _ _ _ _ _ _ H Next)as(x&u& [= <-] &Reach&Call& ->).
right;exists pc,u;auto.
Qed.
End QzX.
Module QN9.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QY Q8s QbB Qam Qcv Qak Qax.
Import Qde QdM FrameIterationWork QbZ Qeh Qba QnJ Qbj Qaa.
Import QaE Qxp Qa9P Qac QaJ Qat Qfe Qah QL2 QbX Qrx Qhr Qkf QaM Qcc Qag QmY Qay QhU Qa0 QbJ Qbc QdY QaC Qpq QIq QzX.
Lemma YbMT {F} root(start s t:state 64 F)g p q:reached root start(If g p q)s ->evaluate(If g p q,s)=(None,t) ->
(reached root start p s/\evaluate(p,s)=(None,t)) \/(reached root start q s/\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run g p q s w G)as Step;destruct(negb _)in Step,E;[left|right];split;try exact E;eapply reached_child;eassumption.
Qed.
Theorem YbMU {F} root(start s t:state 64 F):reached root start Ybu s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybu,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->exists mid u,let call:=set_var(strlit "err2")(ValWord(n2w 0))mid in evaluate(epilogue_call,s)=(None,mid) /\
reached root start YGS call/\evaluate(YGS,call)=(None,u) /\t=YcQ mid u(strlit "err2").
Proof.
intros At Done E Again.
assert(On:eval s Yzc=Some(ValWord(n2w 1)))by(cbn[Yzc Ybu YU Yi guestFn_run_frames body eval];rewrite Done;reflexivity).
pose proof(branch_run Yzc YGY panLang.Skip s _ On)as Arm.
change(child_run Ybu s YGY s)in Arm.
assert(W:reached root start YGY s)by(eapply reached_child;eassumption).
change(evaluate(If Yzc YGY panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite On in E;change(evaluate(YGY,s)=(None,t))in E.
rewrite choose_child_shape in W,E;destruct(Ya3 _ _ _ _ E)as(z&Skip&Work);pose proof Skip as S;rewrite evaluate_eqn in S;injection S as<-.
assert(N:reached root start(Seq epilogue_call YUY)s)by(eapply reached_child;[exact W|eapply seq_right_run;exact Skip]).
destruct(Ya3 _ _ _ _ Work)as(mid&Epi&Do).
assert(K:reached root start YUY mid)by(eapply reached_child;[exact N|eapply seq_right_run;exact Epi]).
destruct(YbMT _ _ _ _ _ _ _ K Do)as[(_&R)|(Visit&Body)];[exfalso;apply Again;exact(YbMN _ _ R)|].
destruct(YbMR _ _ _ _ _ _ _ _ Visit Body)as(x&u& [= <-] &Hit&Invoke&End).
exists mid,u;auto.
Qed.
End QN9.
Module Qpy.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS.
Import QaJ Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import Qje QJ Qaa QbJ Qbc QzX.
Theorem YbMV {F} root(start s t:state 64 F):code s=Yh ->reached root start YU s ->evaluate(YU,s)=(None,t) ->
(exists mid fin,reached root start Ybu mid/\evaluate(YfX,Ya0 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\evaluate(Ybu,mid)=(None,fin) /\t=YcQ s fin(strlit "done")) \/
(exists pc u,let call:=Ybk(Ya0 s)pc in reached root start YA call/\
evaluate(YA,call)=(None,u) /\t=YjN s u pc).
Proof.
intros C At E;destruct(YbMR _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya3 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YfX(Ya0 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMS _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaL YI YA(Ybk(Ya0 s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahR(Ybk(Ya0 s)pc)u n C Call N);unfold Ybk,Ya0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaL YI Ybu last)as(j&J);destruct(YahQ _ _ _ Dl Right J)as(-> &_).
exists pc,u;auto.
Qed.
End Qpy.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ QdY QbZ QN9 Qpy Qje Qhr QaJ Qah Qac QaC.
Definition Yaf(r:option(result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
End QaU.
Module Qa9Q.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QnJ QdY QbZ QN9 Qpy Qje Qhr QaJ Qah Qac QaC.
Import QaU.
Import FrameIterationWork Qbk Qcc Qag Qbt Qrx QbX Qkf.
Definition YbMW(op:N):=existsb(N.eqb op)[240;241;242;244;245;250].
Definition YbMX(p:prog 64):=match p with Raise _ _=>true|_=>false end.
Definition YbMY n:=let op:=N.of_nat n in match YfU(n2w op)dispatcher with|Some(_,Some p)=>YbMW op|| (keeps_key(strlit "cur_cont")Ymw p&&Ypt p)
|_=>false end.
Example reflected_launch_routes:forallb YbMY YzK=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbMZ {F}(s:state 64 F)op:op<256 ->Ya s(strlit "op")(n2w op) ->exists n p,YfU(n2w op)dispatcher=Some(n,Some p) /\evaluate(dispatcher,s)=evaluate(p,s) /\
(YbMW op=true \/keeps_key(strlit "cur_cont")Ymw p=true/\Ypt p=true).
Proof.
intros Bound Local;assert(In:List.In(N.to_nat op)YzK)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))reflected_launch_routes _ In)as Q;unfold YbMY in Q;rewrite N2Nat.id in Q.
destruct(YfU(n2w op)dispatcher)as[[n[p|]]|]eqn:Route;try discriminate Q.
destruct(YkY _ _ _ Route s Local)as(_&Eq&_).
exists n,p;split;[reflexivity|split;[exact Eq|]];apply orb_true_iff in Q;destruct Q as[A|B];[left;exact A|right;apply andb_true_iff;exact B].
Qed.
Definition YbMa {F}(start s:state 64 F)p:=forall root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->launch_chain start s root rec stack ->YbM7 root stack(Ye0 p s).
End Qa9Q.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Example dispatch_declaration:FLOOKUP Yh(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)).
Proof. vm_compute;reflexivity. Qed.
End Qa9R.
Module QCS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbk QJ QU.
Open Scope N_scope.
Theorem YFM {F} op p n leaf root(start s:state 64 F):YfU op p=Some(n,Some leaf) ->Ya s(strlit "op")op ->reached root start p s ->reached root start leaf s.
Proof.
revert n;induction p;intros n R Word At;cbn[YfU]in R;try discriminate R.
- destruct(YaEO p1 p2);[injection R as _<-;exact At|].
destruct(YfU op p1)as[[k[q|]]|]eqn:A;try discriminate R.
+injection R as _<-;eapply IHp1;[reflexivity|exact Word|eapply reached_child;[exact At|constructor]].
+destruct(YfU op p2)as[[j[q|]]|]eqn:B;try discriminate R.
injection R as _<-;eapply IHp2;[reflexivity|exact Word|].
eapply reached_child;[exact At|apply seq_right_run;exact(proj1(YkY _ _ _ A s Word))].
- destruct(dispatch_guard op e)as[b|]eqn:G;[|discriminate R].
pose proof(YaEM _ _ _ _ Word G)as V.
pose proof(branch_run e p1 p2 s _ V)as Branch.
destruct b;cbn in Branch;match type of R with context[YfU op ?body] =>destruct(YfU op body)as[[j[q|]]|]eqn:A;try discriminate R;injection R as _<-;first[eapply IHp1;[reflexivity|exact Word|]|eapply IHp2;[reflexivity|exact Word|]];eapply reached_child;[exact At|exact Branch]end.
- injection R as _<-;exact At.
- injection R as _<-;exact At.
Qed.
End QCS.
Module Qbn.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Definition YaX r:=match r with None=>True|_=>Yaf r end.
End Qbn.
Module QDU.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn.
Definition YbMb {F}(start:state 64 F)site f args:=forall s p ls rt r t,reached QG.entry_call start site s ->YbMB start s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->YbMB start t.
Definition local_destination(dst:option(varkind*varname)):=match dst with Some(Global,_)=>false|_=>true end.
End QDU.
Module Qbu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qah QaU Qbn QDU.
Open Scope N_scope.
Local Opaque evaluate.
Section preservation.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable invariant:state 64 F->Prop.
Hypothesis same:forall s t,Yy t=Yy s ->invariant s ->invariant t.
Definition Yd0(p:prog 64):=forall s r t,reached root start p s ->invariant s ->evaluate(p,s)=(r,t) ->YaX r ->invariant t.
Lemma YbMc a b:Yd0 a ->Yd0 b ->Yd0(Seq a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Left:reached root start a s)by(eapply reached_child;[exact At|constructor]).
destruct(evaluate(a,s))as[[x|]u]eqn:L in E.
- injection E as<- <-;exact(A _ _ _ Left Live L Flow).
- exact(B _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)) (A _ _ _ Left Live L I)E Flow).
Qed.
Lemma YbMd e a b:Yd0 a ->Yd0 b ->Yd0(If e a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| | ]|]eqn:V in E;try solve[injection E as<- <-;contradiction].
pose proof(branch_run e a b s w V)as Path;destruct(negb _)in E,Path;first[exact(A _ _ _(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(B _ _ _(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma YbMe x sh e p:Yd0 p ->Yd0(Dec x sh e p).
Proof.
intros P s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V in E;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in E;[apply bool_decide_spec in Shape|injection E as<- <-;contradiction].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Run in E;injection E as<- <-.
assert(Child:reached root start p en)by(eapply reached_child;[exact At|eapply dec_run;eassumption]).
pose proof(P _ _ _ Child(same s en eq_refl Live)Run Flow)as L.
match goal with|-invariant ?z=>exact(same u z eq_refl L)end.
Qed.
Definition YcF site f args:=forall s p ls rt r t,reached root start site s ->invariant s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->invariant t.
Lemma YbMf x sh f args p:YcF(DecCall x sh f args p)f args ->Yd0 p ->Yd0(DecCall x sh f args p).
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
Lemma YbMg dst f args:local_destination dst=true ->YcF(panLang.Call(Some(dst,None))f args)f args ->Yd0(panLang.Call(Some(dst,None))f args).
Proof.
intros Local Fn s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
destruct dst as[[[|]key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;match goal with|-invariant ?z=>exact(same u z eq_refl Before)end.
- injection E as<- <-;match goal with|-invariant ?z=>exact(same u z eq_refl(Fn _ _ _ _ _ _ At Live Enter B Flow))end.
Qed.
End preservation.
End Qbu.
Module QD5.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Definition YbMh:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition driver_sequence:=Seq Yb7 YbMh.
End QD5.
Module Qct.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import words.
Import Qba FrameIterationWork Qto QwF QY QbR Qat QbM QJ Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y.
Definition Yne {F}(s:state 64 F):=exists ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Definition YUF:N:=2^65.
Lemma YbMi {F}(s:state 64 F):Yne s ->exists n,YeP s n/\n<=YUF.
Proof.
intros(ev&rec&E&R&K);exists(Ygt s[(ev,rec)]);split.
- exists ev,rec,[(ev,rec)];repeat split;try assumption;constructor;exact K.
- change(Ybj s ev 64+Ybj s ev 192+1+Ygh s ev rec+0<=YUF).
assert(Max:forall off,Ybj s ev off<2^64).
{ intros off;unfold Ybj;destruct(Yj s ev off)as[w];exact(w2n_lt w). }
specialize(Max 64)as Gas;specialize(Max 192)as Spill;unfold Ygh,YUF;destruct(_&&_)%bool;lia.
Qed.
End Qct.
Module Qbe.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.
Import Qah QcD.
Fixpoint arithmetic_read_only allow(p:prog 64):=match p with|Primitive _ _ _|panLang.Break|panLang.Continue=>true|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f|Call _ _ _=>false|Seq p q|If _ p q=>arithmetic_read_only allow p&&arithmetic_read_only allow q|While _ p|Dec _ _ _ p=>arithmetic_read_only allow p|DecCall _ _ f _ p=>allow f&&arithmetic_read_only allow p|_=>YlJ allow p end.
Local Opaque Yh evaluate.
Theorem Ydq {F} allow(env:@read_env F allow)p:arithmetic_read_only allow p=true ->@Y3U F p.
Proof.
induction p;cbn[arithmetic_read_only];try solve[apply(Yf7 allow env)].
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
- intro Q;apply Ya8h,IHp,Q.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as<- <-;reflexivity.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as<- <-;reflexivity.
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try solve[intros H;discriminate H].
all:intros A st t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity];rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity];destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as Mem;destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem];destruct(negb _)in E;try destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;exact Mem.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as Mem.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem].
destruct(_&&_)%bool;[|injection E as<- <-;exact Mem];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
exact(eq_trans(IHp D(set_var m v(set_locals(locals st)u))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Y)Mem).
Qed.
Fixpoint arithmetic_reader(fuel:nat)f:=match fuel with|O=>false|S n=>match FLOOKUP Yh f with Some(_, (p,_))=>arithmetic_read_only(arithmetic_reader n)p|None=>false end end.
Theorem YbV {F} fuel:@read_env F(arithmetic_reader fuel).
Proof.
induction fuel as[|n IH];intros f Q;[discriminate Q|];cbn[arithmetic_reader]in Q.
destruct(FLOOKUP Yh f)as[[args[b rt]]|]eqn:D in Q;[|discriminate Q].
intros vs pc ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Ydq _ IH b Q).
Qed.
End Qbe.
Module Qds.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qah QaU Qbn QDU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qbu Qir QfN.
Fixpoint ordinary_with_bytes(p:prog 64):bool:=match p with|StoreByte _ _=>true|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_with_bytes q|Seq x y|If _ x y=>ordinary_with_bytes x&&ordinary_with_bytes y|_=>ordinary_or_raise p end.
Lemma YfT {F} p:ordinary_with_bytes p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBb r.
Proof.
induction p;cbn[ordinary_with_bytes];intros H st t r E;try solve[exact(Yun _ H _ _ _ E)].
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
Theorem YbMj {F} root(start:state 64 F)(P:state 64 F->Prop)g p:
(forall s t,Yy t=Yy s ->P s ->P t) ->ordinary_with_bytes p=true ->Yd0 root start P p ->Yd0 root start P(While g p).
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
- pose proof(YfT p Safe _ _ _ B)as Ord;destruct v;try contradiction;injection E as<- <-;exact(Body _ _ _ Visit Fund B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in*;lia).
apply(IH(clock u)L u eq_refl r t(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl))) (Body _ _ _ Visit Fund B Logic.I)E Flow).
Qed.
End Qds.
Module QdN.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbu QDU Qah QJ Qaf Qao QN QT Qds Qir.
Fixpoint YeN(leaf:prog 64->bool)(callee:funname->bool)(p:prog 64):bool:=if leaf p then true else match p with|Seq a b|If _ a b=>YeN leaf callee a&&YeN leaf callee b|While _ b=>ordinary_with_bytes b&&YeN leaf callee b|Dec _ _ _ b=>YeN leaf callee b|DecCall _ _ f _ b=>callee f&&YeN leaf callee b|Call(Some(dst,None))f _=>local_destination dst&&callee f|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yy t=Yy s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->Yd0 root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcF root start P p f args.
Theorem Yyp p:YeN leaf callee p=true ->Yd0 root start P p.
Proof.
induction p;cbn[YeN];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intro;exact(leaves q H)|]end;try discriminate.
- intro Q;apply YbMe;[exact same|auto].
- rewrite andb_true_iff;intros(A&B);apply YbMc;auto.
- rewrite andb_true_iff;intros(A&B);apply YbMd;auto.
- rewrite andb_true_iff;intros(K&B);apply YbMj;[exact same|exact K|auto].
- lazymatch goal with|-context[match ?kind with _=>_ end]=>destruct kind as[[dst[handler|]]|]end;try discriminate.
rewrite andb_true_iff;intros(L&K);apply YbMg;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q);apply YbMf;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.
End QdN.
Module Qw2.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qbe Qq5 QdN Qbu QaU Qbn Qao.
Definition YbMk:list funname:=[strlit "move_ether";strlit "emit_transfer_log";strlit "run_precompile"].
Definition YGw f:=existsb(fun k=>bool_decide(f=k))YbMk.
Definition prologue_reads f:=if YGw f then false else arithmetic_reader 3 f.
Local Opaque Yh arithmetic_reader YGw.
Lemma YbMl {F}:@read_env F prologue_reads.
Proof. intros f R;unfold prologue_reads in R;destruct(YGw f)eqn:E in R.
- discriminate R.
- exact(@YbV F 3 f R). Qed.
Local Transparent arithmetic_reader YGw Yh.
Definition YbMm:=YeN(arithmetic_read_only prologue_reads)(fun f=>prologue_reads f||YGw f).
Example reflected_prologue:YbMm prologue=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque arithmetic_reader prologue_reads YGw Yh.
Definition YbMn {F}(entry:state 64 F)ev rec cap:=forall site f args,YGw f=true ->YN site f args ->YcF prologue entry(fun s=>root_credit s ev rec cap)site f args.
Theorem YbMo {F}(entry z:state 64 F)ev rec cap r:code entry=Yh ->root_credit entry ev rec cap ->YbMn entry ev rec cap ->evaluate(prologue,entry)=(r,z) ->Yb68 r ->root_credit z ev rec cap.
Proof.
intros Code Fund Actions Body End.
set(P:=fun s:state 64 F=>root_credit s ev rec cap).
assert(Frame:forall s t,Yy t=Yy s ->P s ->P t)by(intros;unfold P in*;eapply YyX;eassumption).
assert(Quote:Yd0 prologue entry P prologue).
{ refine(Yyp prologue entry P Frame(arithmetic_read_only prologue_reads)(fun f=>prologue_reads f||YGw f)_ _ prologue reflected_prologue).
- intros p Q s rr t At Credit Run Flow;apply(Frame s t);[|exact Credit].
exact(Ydq prologue_reads(@YbMl F)p Q s t rr(YP _ _ Code _ _ At)Run).
- intros site f args K Here;apply orb_true_iff in K as[Read|Mut];[|exact(Actions site f args Mut Here)].
intros s p ls rt rr t At Credit Enter Run Flow;destruct Enter as(vs&Args&Look&Tick).
pose proof(YP _ _ Code _ _ At)as Cs;rewrite Cs in Look.
apply(Frame s t);[|exact Credit];exact(YbMl f Read vs p ls rt Look(set_locals ls(dec_clock s))t rr Cs Run). }
apply(Quote entry r z(reached_root _ _)Fund Body);destruct r;[exact End|contradiction].
Qed.
End Qw2.
Module QjM.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ.
Definition YpN {F}(s:state 64 F)ev rec:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Lemma YbMp {F}(s:state 64 F)ev rec:YpN s ev rec<->root_credit s ev rec YUF.
Proof.
split.
- intros(E&C&K);split;[split;[exact E|split;[exact C|constructor;exact K]]|].
assert(Max:forall off,Ybj s ev off<2^64)by(intros off;unfold Ybj;destruct(Yj s ev off)as[w];exact(w2n_lt w)).
pose proof(Max 64);pose proof(Max 192);unfold YUF,spendable;lia.
- intros((E&C&Ch) &Gas);split;[exact E|split;[exact C|]].
inversion Ch as[ec rc K|ec rc par pr kind msg fs NZ L Older];subst;[exact K|inversion Older].
Qed.
Lemma YbMq {F} root(start:state 64 F)site f args ev rec:code start=Yh ->Ymw f=true ->
(forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->YpN s ev rec ->Ye0 p(set_locals ls(dec_clock s))(rec+n2w 16)%w) ->YcF root start(fun s=>root_credit s ev rec YUF)site f args.
Proof.
intros Code Allowed Foot s p ls rt r t At Credit Enter Run Flow;apply YbMp in Credit.
pose proof(YP _ _ Code _ _ At)as Cs;set(en:=set_locals ls(dec_clock s))in*.
pose proof(Yg3 p en(rec+n2w 16)%w Cs(Foot s p ls rt At Enter Credit) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter)r t Run)as Mem.
assert(G:forall key,List.forallb(entry_ok key Ymw)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yar _ _ Table(p,en)Cs(YAn _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YbMp;destruct Credit as(E&C&K);unfold YpN;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table));split;[exact E|split;[exact C|unfold Yj;rewrite Mem;exact K]].
Qed.
End QjM.
Module QgE.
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
Import Qb4 Qfe QbX Qak QY QN QT.
Open Scope N_scope.
Definition Yq0:prog 64:=Store(Yfs(strlit "cur_cont")24)(Var Local(strlit "snapshot")).
Example snapshot_cut_shape:Yb2X=Seq Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot") [] (Seq Yq0 Skip)).
Proof. reflexivity. Qed.
Local Opaque evaluate Yh.
Lemma YUq {F} (s t:state 64 F)rec:code s=Yh ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(Yb2X,s)=(None,t) ->globals t=globals s/\forall addr,addr<>(rec+n2w 24)%w ->memory t addr=memory s addr.
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_locals dec_clock globals]in E.
change(globals(dec_clock s))with(globals s)in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[v|]eqn:V;[|discriminate E].
destruct(_<=?_)eqn:Size;[|discriminate E].
destruct(_&&_)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as[Shape _];apply bool_decide_spec in Shape;destruct v as[atom|fields|nm fields];try discriminate Shape.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Yq0)in E.
cbn[Yq0 evaluate_body]in E.
match type of E with context[eval ?u(Yfs _ _)]=>rewrite(YdC u _ _ 24 Cur)in E end.
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;injection E as<-.
split;[reflexivity|intros addr Sep];apply(YCn addr(rec+n2w 24)%w[atom] (memaddrs s) (memory s)m);[split;[exact Sep|exact I]|exact Store].
Qed.
Import QaB QZ Qbp Qcf QaN QaK Qah.
End QgE.
Module QgP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak QbB Qaf QU.
Definition YbMr:prog 64:=Seq Yq0 Yce.
Definition YbMs:prog 64:=DecCall(strlit "snapshot")One(strlit "state_snapshot")[]YbMr.
Example root_prepare_tail_shape:prepared=Seq panLang.Skip YbMs.
Proof. reflexivity. Qed.
Definition YbMt(e:exp 64):=match e with Op Add[Var Global k;Const w]=>bool_decide(k=strlit "cur_cont") &&bool_decide(w=n2w 24)|_=>false end.
Definition YbMu(e:exp 64):=match e with Var Local k=>bool_decide(k=strlit "snapshot")|_=>false end.
Definition YbMv(p:prog 64):=match p with panLang.Store a e=>YbMt a&&YbMu e|_=>false end.
Definition YbMw(p:prog 64):=match p with Seq a b=>YbMv a&&Yb61 b|_=>false end.
Definition YbMx(p:prog 64):=match p with DecCall k One f[]b=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&YbMw b|_=>false end.
Definition YbMy(p:prog 64):=match p with Seq panLang.Skip b=>YbMx b|_=>false end.
Example snapshot_origins:YzL Yb61 YbMw YlH/\
YzL YbMw YbMx YlH/\YzL YbMx YbMy YlH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Ltac solve_mark_match H:=repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
Lemma YbMz p:YbMv p=true ->p=Yq0.
Proof.
destruct p;try discriminate;cbn[YbMv];rewrite andb_true_iff;intros(A&B).
unfold YbMt in A;solve_mark_match A;apply andb_true_iff in A as(K&W);apply bool_decide_spec in K,W;subst.
unfold YbMu in B;solve_mark_match B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma YbN0 p:YbMw p=true ->p=YbMr.
Proof. destruct p;try discriminate;cbn[YbMw];rewrite andb_true_iff;intros(A&B);rewrite(YbMz _ A),(Yb65 _ B);reflexivity. Qed.
Lemma YbN1 p:YbMx p=true ->p=YbMs.
Proof.
intro H;unfold YbMx in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K&N) &B).
apply bool_decide_spec in K,N;subst;rewrite(YbN0 _ B);reflexivity.
Qed.
Lemma YbN2 p:YbMy p=true ->p=prepared.
Proof. intro H;unfold YbMy in H;solve_mark_match H;rewrite(YbN1 _ H);reflexivity. Qed.
Local Opaque Yh guestAst evaluate.
End QgP.
Module QaT.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax Qao.
Import Qcl.
Section catalogue.
Variable selected:prog 64->bool.
Fixpoint collect_sites(p:prog 64):list(prog 64):=
(if selected p then[p]else[]) ++match p with|Seq a b|If _ a b=>collect_sites a++collect_sites b|While _ a|Dec _ _ _ a|DecCall _ _ _ _ a|Call(Some(_,Some(_,(_,a))))_ _=>collect_sites a|_=>[]end.
Definition YbN3(d:funname*(list(varname*shape)*(prog 64*shape))):=collect_sites(fst(snd(snd d))).
Definition YeY root:=collect_sites root++List.flat_map YbN3(functions guestAst).
Lemma YbN4 fs f args p rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(args,(p,rt)) ->forall q,List.In q(collect_sites p) ->List.In q(List.flat_map YbN3 fs).
Proof.
intros D q I;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply in_flat_map;exists(f,(args,(p,rt)));split;assumption.
Qed.
Lemma YbN5 f args p rt:FLOOKUP Yh f=Some(args,(p,rt)) ->forall q,List.In q(collect_sites p) ->List.In q(List.flat_map YbN3(functions guestAst)).
Proof. exact(YbN4(functions guestAst)f args p rt). Qed.
Local Opaque guestAst Yh.
Lemma YbN6 {F} root(s:state 64 F)f xs p ls rt:code s=Yh ->entry_call s f xs p ls rt ->forall q,List.In q(collect_sites p) ->List.In q(YeY root).
Proof.
intros C(vs&_&L&_)q I;unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yh f)as[[params[b sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];apply in_or_app;right;exact(YbN5 _ _ _ _ D q I).
Qed.
Lemma YbN7 {F} root(start s:state 64 F)p:code start=Yh ->reached root start p s ->forall q,List.In q(collect_sites p) ->List.In q(YeY root).
Proof.
intros Code R;induction R as[|a u b v At IH Edge].
- intros;apply in_or_app;auto.
- pose proof(YP _ _ Code _ _ At)as Cu;destruct Edge;intros q0 I.
all:try solve[eapply YbN6;[exact Cu|eassumption|exact I]].
all:try solve[exact(IH q0 I)].
all:apply IH;cbn[collect_sites];apply in_or_app;right;try assumption.
all:try solve[apply in_or_app;auto].
destruct(negb _)in I;apply in_or_app;auto.
Qed.
Theorem Yc4 {F} root(start s:state 64 F)p:code start=Yh ->reached root start p s ->selected p=true ->List.In p(YeY root).
Proof.
intros C R S;apply(YbN7 root start s p C R);destruct p;cbn[collect_sites];apply in_or_app;left;rewrite S;left;reflexivity.
Qed.
End catalogue.
End QaT.
Module QbC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah.
Definition after_open_site:=Seq preparation prepared.
Definition YP9:=Seq panLang.Skip after_open_site.
Definition YbN8(p:prog 64):=match p with Seq _ b=>YbMy b|_=>false end.
Definition YbN9(p:prog 64):=match p with Seq panLang.Skip b=>YbN8 b|_=>false end.
Definition YpW(mark:prog 64->bool)(parent:prog 64):=YzL mark(Yi4 mark)YlH/\
YeY(Yi4 mark)QG.entry_call=[parent] /\
excludes_site(YhY mark(Yi4 mark))(fun _=>true)QG.entry_call=true/\ mark QG.entry_call=false.
Example preparation_origins:YpW YbMy after_open_site/\YpW YbN8 YP9/\YpW YbN9 root_open.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yko {F} mark parent(start s:state 64 F)q:YpW mark parent ->code start=Yh ->reached QG.entry_call start q s ->mark q=true ->exists x,reached QG.entry_call start parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&Initial&Off)C At M.
destruct(Yf2 mark _ _ D P QG.entry_call start s q C Initial Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C R Matched)as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Theorem YbNA {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start prepared s ->exists x u en z ret,reached QG.entry_call start root_open x/\
reached QG.entry_call start(Yi guestFn_frame_open)en/\
evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
Ya en(strlit "kind")(n2w 0) /\ (exists msg,Ya en(strlit "msg")msg/\Ya x(strlit "msg")msg) /\Yy en=Yy x/\ Yy u=Yy z/\
reached QG.entry_call start after_open_site u/\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A&B&D).
destruct(Yko _ _ _ _ _ A C R eq_refl)as(u&Ready&Step);unfold after_open_site in Step;inversion Step;subst.
destruct(Yko _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YP9 in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Yko _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YP _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Yfh msg(eq_sym Sh))as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End QbC.
Module QWG.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ Qih.
Theorem YbNB {F} (s t:state 64 F)ev rec tail amount ret:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->Ya s(strlit "amount")amount ->evaluate(Yi guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)+w2n amount=Ygt s((ev,rec)::tail).
Proof.
intros M(Ev&Cur&Ch)Place Amt Run;destruct(Yayc _ _ _ Place)as(Room&Sep).
destruct(YID s t ev ret Ev Run)as(G&Writes).
assert(Outside:forall a,YaxR ev a ->memory t a=memory s a).
{ intros a H;apply Writes;apply(YSY ev a _ H Room);lia. }
assert(Eff:Yaxb s t ev)by(split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|exact Outside]]).
destruct(Yaxf s t ev rec tail Ch Sep Eff)as(Next&Same).
destruct(Yj s ev 64)as[before]eqn:R.
assert(Dom:memaddrs s(ev+n2w 64)%w)by(apply(Ycg _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(Y05 s t ev before amount ret Ev Amt(YeI _ ev 64 before Ev Dom R)Run)as(after&New&Debit).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact Next]]|].
change(YG0 t(ev,rec)+Ygt t tail+w2n amount=YG0 s(ev,rec)+Ygt s tail).
rewrite Same;unfold YG0,Ygh,Ybj;cbn[fst snd];unfold Yj in*.
rewrite(Outside _(proj1 Sep 32 ltac:(cbv[YaxV List.In];tauto))),New,R.
assert(Keep:forall i,i<280 ->i<>64 ->i<>184 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i Bound N64 N184;apply Writes;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(Keep 104 ltac:(lia)ltac:(lia)ltac:(lia)),(Keep 192 ltac:(lia)ltac:(lia)ltac:(lia));lia.
Qed.
Import Qah QcD.
Lemma YbNC {F} a e(s t:state 64 F)tag err:evaluate(Store a e,s)<>(Some(Exception tag err),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|-context[match ?x with _=>_ end]=>destruct x| |-context[if ?b then _ else _]=>destruct b end;discriminate.
Qed.
Lemma YbND {F} (s t:state 64 F)tag err:code s=Yh ->evaluate(Yi guestFn_charge_gas,s)=(Some(Exception tag err),t) ->Yy t=Yy s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[Yi guestFn_charge_gas body evaluate_body]in E.
destruct(eval s _)as[v|]eqn:V in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st)in E;destruct(evaluate(p,entry))as[o u]eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry))as[[res|]v1]eqn:Guard in Run;
[injection Run as -> <-;exact(Yf7 _ Yhb guard eq_refl entry v1 _ C Guard)|]end.
exfalso;do 2(rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>let v2:=fresh "next" in destruct(evaluate(Store a e,st))as[[res|]v2]eqn:Put in Run;
[injection Run as -> <-;exact(YbNC a e st _ _ _ Put)|clear Put]end).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.
End QWG.
