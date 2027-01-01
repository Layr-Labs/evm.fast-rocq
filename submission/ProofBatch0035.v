From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0024 ProofBatch0001 ProofBatch0025 ProofBatch0013 ProofBatch0026 ProofBatch0006 ProofBatch0003 ProofBatch0034 ProofBatch0021 ProofBatch0002 ProofBatch0023 ProofBatch0010 ProofBatch0009 ProofBatch0004 ProofBatch0005 ProofBatch0014 ProofBatch0018 ProofBatch0022 ProofBatch0019 ProofBatch0011 ProofBatch0017 ProofBatch0020 ProofBatch0028.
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
Module Qgf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Quj QZ Q8G QbX Qcs Qam QfD.
Definition YbMe {F} m(s:state 64 F):=m=true ->eval s Yl5=Some(ValWord(n2w 0)).
Lemma YbMf {F} mode f ls(s:state 64 F):YbMa mode f=true ->YbMe mode s ->YbMe(YbMZ f)(set_locals ls(dec_clock s)).
Proof. unfold YbMa,YbMe;destruct(YbMZ f),mode;cbn;congruence||auto. Qed.
Lemma YbMg {F} (start:state 64 F)p s:code start=Yi ->reached QG.entry_call start p s ->exists mode,guard_check mode p=true/\YbMe mode s.
Proof.
intros C Site;induction Site.
- exists false;split;[reflexivity|discriminate].
- destruct IHSite as(m&Q&Ob);pose proof(YN _ _ C _ _ Site)as Cs;destruct H;cbn[guard_check]in Q.
+exists m;apply andb_true_iff in Q;split;[tauto|exact Ob].
+exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+apply andb_true_iff in Q as(A&B);destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists false;split;[exact A|discriminate].
*exists(YbMX g);split;[exact B|intro Yes;apply YbMY in Yes;subst g;apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;assumption].
+exists(YbMZ f);split;[exact(YbMd _ _ _ _ _ _ Cs H)|apply(YbMf m);[apply andb_true_iff in Q;tauto|exact Ob]].
+exists(YbMZ f);split;[exact(YbMd _ _ _ _ _ _ Cs H)|apply(YbMf m);[apply andb_true_iff in Q;tauto|exact Ob]].
+exists false;split;[exact Q|discriminate].
+exists false;split;[reflexivity||exact Q|discriminate].
+exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
Qed.
Theorem YbMh {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start finish_body s ->eval s Yl5=Some(ValWord(n2w 0)).
Proof.
intros C R;destruct(YbMg _ _ _ C R)as([|] &Q&Obs);[exact(Obs eq_refl)|discriminate Q].
Qed.
Theorem YZc {F}(start s:state 64 F)rec:code start=Yi ->reached QG.entry_call start finish_body s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->exists kind,Yl s rec 16=panSem.Word kind/\kind<>n2w 0.
Proof.
intros C At Cur;pose proof(YbMh _ _ C At)as G.
unfold Yl5 in G;cbn[eval]in G.
destruct(eval s(Ybc(strlit "cur_cont")16))as[[[kind]| | ]|]eqn:L;try discriminate G.
exists kind;split;[exact(YlY _ _ _ _(YdQ s _ rec 16 Cur)L)|intros ->;discriminate G].
Qed.
End Qgf.
Module Qkz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap QCu.
Import list.
Import Qcs QF7 QtL QGD.
Inductive launch_chain {F} (start s:state 64 F) (root:word 64):word 64->list(word 64)->Prop:= |launch_root:Yl s root 16=panSem.Word(n2w 0) ->launch_chain start s root root[] |launch_child rec prev kind tail:Yl s rec 8=panSem.Word prev ->Yl s rec 16=panSem.Word kind ->kind<>n2w 0 ->YbMV start s rec ->launch_chain start s root prev tail ->launch_chain start s root rec(rec::tail).
Definition YbMi root(stack:list(word 64))(P:word 64->Prop):=P(root+n2w 16)%w/\forall rec,List.In rec stack ->forall off,List.In off[8;16;48;56] ->P(rec+n2w off)%w.
Lemma YbMj {F}(start s t:state 64 F)root rec stack:launch_chain start s root rec stack ->clock t<=clock s ->YbMi root stack(fun a=>memory t a=memory s a) ->launch_chain start t root rec stack.
Proof.
intros Chain Time;induction Chain;intros(Root&Cells).
- constructor;unfold Yl in*;congruence.
- assert(Keep:forall i,List.In i[8;16;48;56] ->Yl t rec i=Yl s rec i)by(exact(Cells rec(or_introl eq_refl))).
eapply(launch_child _ _ _ rec prev kind);[rewrite Keep by(cbn;auto);assumption|rewrite Keep by(cbn;auto);assumption|assumption| |].
+apply(YbMW _ s _ _ H2 Time);apply Keep;cbn;auto.
+apply IHChain;split;[exact Root|intros r In;exact(Cells r(or_intror In))].
Qed.
End Qkz.
Module QjO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QF7 QtL Qa1 QcL Qap.
Fixpoint no_body_return(p:prog 64):bool:=match p with|Seq a b|If _ a b=>no_body_return a&&no_body_return b|Dec _ _ _ b=>no_body_return b|panLang.Call(Some(None,Some(_,(_,h))))_ _=>no_body_return h|_=>falls_through p end.
Lemma YbMk {F} p:no_body_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[no_body_return];try solve[intros H st fin rv R;exact(YiM _ H _ _ _ R)].
- intros H st fin rv R;destruct(returned_decl _ _ _ _ _ _ _ R)as(x&u&_&B&_);exact(IH p H _ _ _ B).
- intros H st fin rv R;apply Bool.andb_true_iff in H as(A&B);rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection R as ->_;exact(IH p1 A _ _ _ L)|exact(IH p2 B _ _ _ R)].
- intros H st fin rv R;apply Bool.andb_true_iff in H as(A&B);rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval st e)as[[[w]| | ]|];try discriminate R;destruct(negb _);[exact(IH p1 A _ _ _ R)|exact(IH p2 B _ _ _ R)].
- destruct o as[[[dst|][[tag[key h]]|]]|];try solve[intros H st fin rv R;exact(YiM _ H _ _ _ R)].
intros H st fin rv R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(extra.OPT_MMAP _ _)in R;[|discriminate R];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in R;[|discriminate R].
destruct(clock st=?0)in R;[discriminate R|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[o|]z]in R;[destruct o|];try discriminate R;try solve[destruct(negb _)in R;discriminate R].
destruct(bool_decide _)in R;[|discriminate R];destruct(FLOOKUP _ _)in R;[|discriminate R];destruct(_&&_)%bool in R;[|discriminate R];exact(IH h H _ _ _ R).
Qed.
Definition YcH:=match drop_declarations 11(Yh guestFn_finish_child)with Seq q _=>q|_=>panLang.Skip end.
Example creation_prefix_returns:no_body_return YcH=true.
Proof. vm_compute;reflexivity. Qed.
End QjO.
Module QVW.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QtL Qcu QF7 QjO Qtb Quj QbI QcI QJ QaA.
Theorem YbMl {F} (s t:state 64 F)child rec parent previous kind msg ret:code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yju s rec parent previous kind msg -> (forall en:state 64 F,memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->YfJ YcH en(rec+n2w 8)%w) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
destruct(YbMT _ _ _ _ _ _ _ E)as(r&z&R&Body&M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbMT _ _ _ _ _ _ _ Body)as(c&z' &C&Body' &M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbMT _ _ _ _ _ _ _ E)as(val&z&V&T&Mem);lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(YbMT _ _ _ _ _ _ _ Body')as(refund&rz&ReadRefund&RefundBody&RM).
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YGJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbMT _ _ _ _ _ _ _ Body')as(val&z&_&T&Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcH in Body';destruct(YdO YcH rest entry _ _(YbMk _ creation_prefix_returns)Body')as(mid&Pre&After)end.
clear Body';rename After into Body'.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Yl4(strlit "rec")YcH eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Yl4(strlit "parent")YcH eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yl mid rec 8=panSem.Word previous).
{ unfold Yl;rewrite(Yh0 YcH entry(rec+n2w 8)%w Code(ParentSlot entry eq_refl Re K) (YcH,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YaXQ _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YGJ pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6j st last _(eq_trans Cm Code)Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QVW.
Module QpC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Definition YbMm {F}(start s:state 64 F):=exists root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\launch_chain start s root rec stack.
End QpC.
Module Qa9B.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs Qav.
Import QcO QdP FrameIterationWork QeG Qa3.
Definition YbMn:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"main";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"].
Definition YbMo f:=negb(existsb(fun k=>bool_decide(f=k))YbMn).
Example finish_callers_closed:forallb(YaD finish_header YbMo)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example step_excludes_finish:excludes_site finish_header YbMo Yex=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbMp {F}(s t:state 64 F):code s=Yi ->~reached Yex s finish_body t.
Proof. intros C R;discriminate(YaR finish_header YbMo finish_callers_closed Yex s finish_body t C step_excludes_finish R). Qed.
End Qa9B.
Module QM9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QaC Q8G QbX Qcs.
Import QcO FrameIterationWork QbS QeG Qa3 Qbs.
Import Qay Qab Qao.
Definition YzP:=match Ybo with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YIp:=match Ybo with If _ p _=>p|_=>panLang.Skip end.
Lemma YbMq {F}(s u:state 64 F):Ya s(strlit "done")(n2w 0) ->~reached Ybo s finish_body u.
Proof.
intros D R;change(reached(If YzP YIp panLang.Skip)s finish_body u)in R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&t&Edge&More)];[discriminate Bad|];inversion Edge;subst.
assert(Off:eval t YzP=Some(ValWord(n2w 0)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite D;reflexivity).
match goal with H:eval t YzP=Some(ValWord ?w) |- _=>rewrite Off in H;injection H as<- end.
change(reached panLang.Skip t finish_body u)in More;destruct(Ya3 _ _ _ _ More)as[(Bad&_)|(a&v&Step&_)];[discriminate Bad|inversion Step].
Qed.
Lemma YbMr {F}(s mid u:state 64 F):code s=Yi ->evaluate(Yex,YaZ s)=(None,mid) ->reached Ybo mid finish_body u ->Yj mid=Yj s.
Proof.
intros C Select At;destruct(Yaz YA Yex(YaZ s))as(j&J).
destruct(Yaht _ _ _ Select J)as[(_&Same&_)|(pc&z&n&_&Call&N& -> &_)].
- exact Same.
- exfalso;eapply YbMq;[|exact At].
assert(D:Ya z(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ s)pc)z n C Call N);unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcX,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QM9.
Module Qgl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Quj Q8G QbX Qak Qcs Qav.
Import QdP FrameIterationWork QeG Qa3 Qbs.
Import Qa9B Qab Qaj QM9 Qlx QfD.
Definition excludes_finish:=excludes_site finish_header YbMo.
Lemma YbMs {F} p(s t:state 64 F):code s=Yi ->excludes_finish p=true ->~reached p s finish_body t.
Proof. intros C Q R;discriminate(YaR _ _ finish_callers_closed p s finish_body t C Q R). Qed.
Definition YbMt:=match finish_body with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example finish_suffix_excludes:excludes_finish YbMt=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbMu {F}(s t:state 64 F):code s=Yi ->reached finish_body s finish_body t ->t=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_& ->)|(q&u&E&Tail)];[reflexivity|].
change(child_run(Dec(strlit "rec")One(Var Global(strlit "cur_cont"))YbMt)s q u)in E;inversion E;subst;exfalso;lazymatch type of Tail with reached _ ?st _ _=>exact(YbMs YbMt st t C finish_suffix_excludes Tail)end.
Qed.
Definition Yyh:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]:prog 64.
Definition YI4:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err2",Yyh))))(strlit "finish_child")[].
Definition Ygx:=Dec(strlit "err2")One(panLang.Const(n2w 0))YI4.
Definition YWR:=If Yl5 YoO Ygx.
Example choose_child_shape:YIp=Seq panLang.Skip(Seq(panLang.Call(Some(None,None))(strlit "frame_epilogue")[])YWR).
Proof. reflexivity. Qed.
Lemma YbMv {F}(s t:state 64 F):code s=Yi ->reached YI4 s finish_body t ->Yx t=Yx s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YI4 in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C finish_decl L)as ->end.
lazymatch type of Tail with reached finish_body ?entry _ _=>pose proof(YbMu entry t C Tail)as ->end;reflexivity.
- exfalso;lazymatch type of Tail with reached _ ?st _ _=>refine(YbMs Yyh st t _ eq_refl Tail)end.
lazymatch goal with H:evaluate(_,_)=(Some(Exception _ _),?st) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end.
Qed.
Lemma YbMw {F}(s t:state 64 F):code s=Yi ->reached YWR s finish_body t ->Yx t=Yx s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|];unfold YWR in Edge;inversion Edge;subst.
match goal with H:eval _ Yl5=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0)))in Tail end.
- exfalso;exact(YbMs YoO _ _ C eq_refl Tail).
- destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&v&E&More)];[discriminate Bad|];unfold Ygx in E;inversion E;subst.
lazymatch type of More with reached YI4 ?st _ _=>exact(YbMv st t C More)end.
Qed.
End Qgl.
Module Qdz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs.
Import FrameIterationWork QeG Qa3 Qbs.
Import Qab QM9 Qgl Qkz Qlx.
Definition epilogue_call:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].
Lemma YbMx {F}(s u:state 64 F):code s=Yi ->reached Ybo s finish_body u ->exists t,evaluate(epilogue_call,s)=(None,t) /\reached YWR t finish_body u.
Proof.
intros C R;change(reached(If YzP YIp panLang.Skip)s finish_body u)in R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with H:eval _ YzP=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0)))in Tail end.
2:exfalso;exact(YbMs panLang.Skip _ _ C eq_refl Tail).
rewrite choose_child_shape in Tail.
destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&mid&E&More)];[discriminate Bad|];inversion E;subst.
- exfalso;exact(YbMs panLang.Skip _ _ C eq_refl More).
- match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
destruct(Ya3 _ _ _ _ More)as[(Bad&_)|(b&v&E2&Rest)];[discriminate Bad|];inversion E2;subst.
+exfalso;exact(YbMs epilogue_call _ _ C eq_refl Rest).
+eexists;split;eassumption.
Qed.
End Qdz.
Module QKF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs.
Import FrameIterationWork QeG Qa3.
Import Qab QM9 Qgl Qkz Qlx QfD QaZ QbC Qbg Qdz QaC Qm2.
Lemma YbMy {F}(s t:state 64 F):evaluate(YoO,s)=(None,t) ->Ya t(strlit "go")(n2w 0).
Proof.
intros E;destruct(Ya5 _ _ _ _ E)as(x&_&More);destruct(Ya5 _ _ _ _ More)as(y&_&Assign).
destruct(Yc5 _ _ _ _ Assign)as(v& [= <-] & ->);apply YaS.
Qed.
Lemma YbMz {F}(s t:state 64 F):evaluate(YWR,s)=(None,t) -> ~Ya t(strlit "go")(n2w 0) ->exists u,evaluate(YI4,set_var(strlit "err2")(ValWord(n2w 0))s)=(None,u) /\t=YcX s u(strlit "err2").
Proof.
intros E Again;unfold YWR in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yl5)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[exfalso;apply Again;exact(YbMy _ _ E)|].
destruct(Yd3 _ _ _ _ _ _ E)as(x&u& [= <-] &Call&End);exists u;auto.
Qed.
Theorem continuing_cleanup {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) -> ~Ya t(strlit "go")(n2w 0) ->exists mid u,evaluate(epilogue_call,s)=(None,mid) /\evaluate(YI4,set_var(strlit "err2")(ValWord(n2w 0))mid)=(None,u) /\t=YcX mid u(strlit "err2").
Proof.
intros Done E Again;change(evaluate(If YzP YIp panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(On:eval s YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite choose_child_shape in E.
destruct(Ya5 _ _ _ _ E)as(z&Skip&Work);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya5 _ _ _ _ Work)as(mid&Epi&B);destruct(YbMz _ _ B Again)as(u&Call&Eq);exists mid,u;auto.
Qed.
End QKF.
Module QkJ.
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
Import Qbe QT QU Qap QaC QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qay Qa7 Qum QbM.
Import QaF QcO Qab QbS.
Import FrameIterationWork.
Definition Yku {F}(s u:state 64 F)pc:=YcX s(YcX(YaZ s)(YcX(set_var(strlit "pc")pc(YaZ s))u(strlit "err"))(strlit "pc"))(strlit "done").
Theorem YbN0 {F}(s t:state 64 F):code s=Yi ->evaluate(YR,s)=(None,t) -> ((exists mid fin,evaluate(Yex,YaZ s)=(None,mid) /\Ya mid(strlit "done")(n2w 1) /\Yj mid=Yj s/\ evaluate(Ybo,mid)=(None,fin) /\t=YcX s fin(strlit "done")) \/ (exists pc u,eval s(Ybc(strlit "ev")0)=Some pc/\evaluate(Yz,Ybp(YaZ s)pc)=(None,u) /\ t=Yku s u pc)).
Proof.
intros C E;destruct(Yaz YA YR s)as(k&W).
destruct(Yahs _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YMn _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(Yaht _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- left;exists mid,fin;auto 8.
- right;destruct(YVI _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ s)pc)u n C Call N).
unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcX,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(Yahx last fin h Dl Finish H)as(-> & ->).
exists pc,u;split;[exact Pc|split;[exact Call|reflexivity]].
Qed.
End QkJ.
Module QAF.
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
Import Qbe QT QU Qap QaC QN Qam Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
Import QaF QcO Qab QbS.
Import FrameIterationWork.
Import QJ QbC Qbg.
Lemma YbN1 {F} root(start s t:state 64 F)g q:reached root start(If g Yahq q)s ->evaluate(If g Yahq q,s)=(None,t) ->t=set_var(strlit "done")(ValWord(n2w 1))s \/reached root start q s/\evaluate(q,s)=(None,t).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
pose proof(branch_run(F:=F)g Yahq q s w G)as B;destruct(negb _)in B,Run.
- destruct(Yc5 _ _ _ _ Run)as(x& [= <-] & ->);left;reflexivity.
- right;split;[eapply reached_child;eassumption|exact Run].
Qed.
Lemma YbN2 {F} root(start s t:state 64 F)k sh e q:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(None,t) ->exists x u,eval s e=Some x/\reached root start q(set_var k x s) /\evaluate(q,set_var k x s)=(None,u) /\t=YcX s u k.
Proof.
intros At E;pose proof E as R;destruct(Yd3 _ _ _ _ _ _ E)as(x&u&X&Body& ->).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite X in R;destruct(bool_decide _)eqn:Sh in R;[apply bool_decide_spec in Sh|discriminate R].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem YbN3 {F} root(start s t:state 64 F):reached root start Yex s ->evaluate(Yex,s)=(None,t) -> (Ya t(strlit "done")(n2w 1) /\Yj t=Yj s) \/exists pc u,eval s(Ybc(strlit "ev")0)=Some pc/\reached root start Yz(Ybp s pc) /\ evaluate(Yz,Ybp s pc)=(None,u) /\t=YcX s(YcX(set_var(strlit "pc")pc s)u(strlit "err"))(strlit "pc").
Proof.
intros At Run;destruct(YbN1 _ _ _ _ _ _ At Run)as[->|(A&T)];[left;split;[apply YaS|reflexivity]|].
destruct(YbN1 _ _ _ _ _ _ A T)as[->|(B&V)];[left;split;[apply YaS|reflexivity]|].
destruct(YbN2 _ _ _ _ _ _ _ _ B V)as(pc&z&Pc&D&Q& ->).
destruct(YbN1 _ _ _ _ _ _ D Q)as[->|(H&Next)].
{ left;split;[|reflexivity];unfold Ya,YcX;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(YbN2 _ _ _ _ _ _ _ _ H Next)as(x&u& [= <-] &Reach&Call& ->).
right;exists pc,u;auto.
Qed.
End QAF.
Module QRm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs.
Import FrameIterationWork QeG Qa3.
Import Qab QM9 Qgl Qkz Qlx QaZ Qdz QaC Qm2 QKF QAF.
Lemma YbN4 {F} root(start s t:state 64 F)g p q:reached root start(If g p q)s ->evaluate(If g p q,s)=(None,t) -> (reached root start p s/\evaluate(p,s)=(None,t)) \/(reached root start q s/\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run g p q s w G)as Step;destruct(negb _)in Step,E;[left|right];split;try exact E;eapply reached_child;eassumption.
Qed.
Theorem YbN5 {F} root(start s t:state 64 F):reached root start Ybo s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->exists mid u,let call:=set_var(strlit "err2")(ValWord(n2w 0))mid in evaluate(epilogue_call,s)=(None,mid) /\ reached root start YI4 call/\evaluate(YI4,call)=(None,u) /\t=YcX mid u(strlit "err2").
Proof.
intros At Done E Again.
assert(On:eval s YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
pose proof(branch_run YzP YIp panLang.Skip s _ On)as Arm.
change(child_run Ybo s YIp s)in Arm.
assert(W:reached root start YIp s)by(eapply reached_child;eassumption).
change(evaluate(If YzP YIp panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite On in E;change(evaluate(YIp,s)=(None,t))in E.
rewrite choose_child_shape in W,E;destruct(Ya5 _ _ _ _ E)as(z&Skip&Work);pose proof Skip as S;rewrite evaluate_eqn in S;injection S as<-.
assert(N:reached root start(Seq epilogue_call YWR)s)by(eapply reached_child;[exact W|eapply seq_right_run;exact Skip]).
destruct(Ya5 _ _ _ _ Work)as(mid&Epi&Do).
assert(K:reached root start YWR mid)by(eapply reached_child;[exact N|eapply seq_right_run;exact Epi]).
destruct(YbN4 _ _ _ _ _ _ _ K Do)as[(_&R)|(Visit&Body)];[exfalso;apply Again;exact(YbMy _ _ R)|].
destruct(YbN2 _ _ _ _ _ _ _ _ Visit Body)as(x&u& [= <-] &Hit&Invoke&End).
exists mid,u;auto.
Qed.
End QRm.
Module Qt4.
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
Import Qbe QT QU Qap QaC QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qay Qa7 Qum QbM.
Import QaF QcO Qab QbS QaZ.
Import FrameIterationWork.
Import QkJ QJ QAF.
Theorem YbN6 {F} root(start s t:state 64 F):code s=Yi ->reached root start YR s ->evaluate(YR,s)=(None,t) -> (exists mid fin,reached root start Ybo mid/\evaluate(Yex,YaZ s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\Yj mid=Yj s/\evaluate(Ybo,mid)=(None,fin) /\t=YcX s fin(strlit "done")) \/ (exists pc u,let call:=Ybp(YaZ s)pc in reached root start Yz call/\ evaluate(Yz,call)=(None,u) /\t=Yku s u pc).
Proof.
intros C At E;destruct(YbN2 _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya5 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start Yex(YaZ s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbN3 _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(Yaz YA Yz(Ybp(YaZ s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ s)pc)u n C Call N);unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcX,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(Yaz YA Ybo last)as(j&J);destruct(Yahx _ _ _ Dl Right J)as(-> &_).
exists pc,u;auto.
Qed.
End Qt4.
Module QaV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Qab.
Definition Yah(r:option(result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
End QaV.
Module Qa9C.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import FrameIterationWork Qbc Qcu Qag QbI QcI Qkz.
Definition YbN7(op:N):=existsb(N.eqb op)[240;241;242;244;245;250].
Definition YbN8(p:prog 64):=match p with Raise _ _=>true|_=>false end.
Definition YbN9 n:=let op:=N.of_nat n in match Ygr(n2w op)dispatcher with|Some(_,Some p)=>YbN7 op|| (keeps_key(strlit "cur_cont")YnL p&&YqZ p) |_=>false end.
Example reflected_launch_routes:forallb YbN9 YBU=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbNA {F}(s:state 64 F)op:op<256 ->Ya s(strlit "op")(n2w op) ->exists n p,Ygr(n2w op)dispatcher=Some(n,Some p) /\evaluate(dispatcher,s)=evaluate(p,s) /\ (YbN7 op=true \/keeps_key(strlit "cur_cont")YnL p=true/\YqZ p=true).
Proof.
intros Bound Local;assert(In:List.In(N.to_nat op)YBU)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))reflected_launch_routes _ In)as Q;unfold YbN9 in Q;rewrite N2Nat.id in Q.
destruct(Ygr(n2w op)dispatcher)as[[n[p|]]|]eqn:Route;try discriminate Q.
destruct(Yl2 _ _ _ Route s Local)as(_&Eq&_).
exists n,p;split;[reflexivity|split;[exact Eq|]];apply orb_true_iff in Q;destruct Q as[A|B];[left;exact A|right;apply andb_true_iff;exact B].
Qed.
Definition YbNB {F}(start s:state 64 F)p:=forall root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->launch_chain start s root rec stack ->YbMi root stack(YfJ p s).
End Qa9C.
Module Qa9D.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Example dispatch_declaration:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)).
Proof. vm_compute;reflexivity. Qed.
End Qa9D.
Module QDZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbc QJ QU.
Open Scope N_scope.
Theorem YH3 {F} op p n leaf root(start s:state 64 F):Ygr op p=Some(n,Some leaf) ->Ya s(strlit "op")op ->reached root start p s ->reached root start leaf s.
Proof.
revert n;induction p;intros n R Word At;cbn[Ygr]in R;try discriminate R.
- destruct(YaEK p1 p2);[injection R as _<-;exact At|].
destruct(Ygr op p1)as[[k[q|]]|]eqn:A;try discriminate R.
+injection R as _<-;eapply IHp1;[reflexivity|exact Word|eapply reached_child;[exact At|constructor]].
+destruct(Ygr op p2)as[[j[q|]]|]eqn:B;try discriminate R.
injection R as _<-;eapply IHp2;[reflexivity|exact Word|].
eapply reached_child;[exact At|apply seq_right_run;exact(proj1(Yl2 _ _ _ A s Word))].
- destruct(dispatch_guard op e)as[b|]eqn:G;[|discriminate R].
pose proof(YaEI _ _ _ _ Word G)as V.
pose proof(branch_run e p1 p2 s _ V)as Branch.
destruct b;cbn in Branch;match type of R with context[Ygr op ?body] =>destruct(Ygr op body)as[[j[q|]]|]eqn:A;try discriminate R;injection R as _<-;first[eapply IHp1;[reflexivity|exact Word|]|eapply IHp2;[reflexivity|exact Word|]];eapply reached_child;[exact At|exact Branch]end.
- injection R as _<-;exact At.
- injection R as _<-;exact At.
Qed.
End QDZ.
Module Qbo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import QaV Qkz.
Import FrameIterationWork.
Definition YaX r:=match r with None=>True|_=>Yah r end.
End Qbo.
Module QGV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import QaV Qkz.
Import QpC FrameIterationWork.
Definition YbNC {F}(start:state 64 F)site f args:=forall s p ls rt r t,reached QG.entry_call start site s ->YbMm start s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YbMm start t.
Definition local_destination(dst:option(varkind*varname)):=match dst with Some(Global,_)=>false|_=>true end.
End QGV.
Module QbK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ Qaj QaV Qbo QGV.
Open Scope N_scope.
Local Opaque evaluate.
Section preservation.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable invariant:state 64 F->Prop.
Hypothesis same:forall s t,Yx t=Yx s ->invariant s ->invariant t.
Definition Yez(p:prog 64):=forall s r t,reached root start p s ->invariant s ->evaluate(p,s)=(r,t) ->YaX r ->invariant t.
Lemma YbND a b:Yez a ->Yez b ->Yez(Seq a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Left:reached root start a s)by(eapply reached_child;[exact At|constructor]).
destruct(evaluate(a,s))as[[x|]u]eqn:L in E.
- injection E as<- <-;exact(A _ _ _ Left Live L Flow).
- exact(B _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)) (A _ _ _ Left Live L I)E Flow).
Qed.
Lemma YbNE e a b:Yez a ->Yez b ->Yez(If e a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| | ]|]eqn:V in E;try solve[injection E as<- <-;contradiction].
pose proof(branch_run e a b s w V)as Path;destruct(negb _)in E,Path;first[exact(A _ _ _(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(B _ _ _(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma YbNF x sh e p:Yez p ->Yez(Dec x sh e p).
Proof.
intros P s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V in E;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in E;[apply bool_decide_spec in Shape|injection E as<- <-;contradiction].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Run in E;injection E as<- <-.
assert(Child:reached root start p en)by(eapply reached_child;[exact At|eapply dec_run;eassumption]).
pose proof(P _ _ _ Child(same s en eq_refl Live)Run Flow)as L.
match goal with|-invariant ?z=>exact(same u z eq_refl L)end.
Qed.
Definition YcR site f args:=forall s p ls rt r t,reached root start site s ->invariant s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yah r ->invariant t.
Lemma YbNG x sh f args p:YcR(DecCall x sh f args p)f args ->Yez p ->Yez(DecCall x sh f args p).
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
Lemma YbNH dst f args:local_destination dst=true ->YcR(panLang.Call(Some(dst,None))f args)f args ->Yez(panLang.Call(Some(dst,None))f args).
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
End QbK.
Module QHa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Definition YbNI:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition driver_sequence:=Seq Yce YbNI.
End QHa.
Module Qb0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap QCu.
Import list.
Import Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem QSF.
Import words.
Import Qa3 FrameIterationWork Qww QAw QZ QJ QaP Qf0.
Import Qa2.
Definition Yoy {F}(s:state 64 F):=exists ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yl s rec 16=panSem.Word(n2w 0).
Definition YYi:N:=2^65.
Lemma YbNJ {F}(s:state 64 F):Yoy s ->exists n,Yfx s n/\n<=YYi.
Proof.
intros(ev&rec&E&R&K);exists(Yhk s[(ev,rec)]);split.
- exists ev,rec,[(ev,rec)];repeat split;try assumption;constructor;exact K.
- change(Ybw s ev 64+Ybw s ev 192+1+YgL s ev rec+0<=YYi).
assert(Max:forall off,Ybw s ev off<2^64).
{ intros off;unfold Ybw;destruct(Yl s ev off)as[w];exact(w2n_lt w). }
specialize(Max 64)as Gas;specialize(Max 192)as Spill;unfold YgL,YYi;destruct(_&&_)%bool;lia.
Qed.
End Qb0.
Module Qbf.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.
Import Qaj.
Fixpoint arithmetic_read_only allow(p:prog 64):=match p with|Primitive _ _ _|panLang.Break|panLang.Continue=>true|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f|Call _ _ _=>false|Seq p q|If _ p q=>arithmetic_read_only allow p&&arithmetic_read_only allow q|While _ p|Dec _ _ _ p=>arithmetic_read_only allow p|DecCall _ _ f _ p=>allow f&&arithmetic_read_only allow p|_=>YmY allow p end.
Local Opaque Yi evaluate.
Theorem YdJ {F} allow(env:@read_env F allow)p:arithmetic_read_only allow p=true ->@Y59 F p.
Proof.
induction p;cbn[arithmetic_read_only];try solve[apply(YgH allow env)].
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
- intro Q;apply Ya8g,IHp,Q.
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
Fixpoint arithmetic_reader(fuel:nat)f:=match fuel with|O=>false|S n=>match FLOOKUP Yi f with Some(_, (p,_))=>arithmetic_read_only(arithmetic_reader n)p|None=>false end end.
Theorem Yb3 {F} fuel:@read_env F(arithmetic_reader fuel).
Proof.
induction fuel as[|n IH];intros f Q;[discriminate Q|];cbn[arithmetic_reader]in Q.
destruct(FLOOKUP Yi f)as[[args[b rt]]|]eqn:D in Q;[|discriminate Q].
intros vs pc ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdJ _ IH b Q).
Qed.
End Qbf.
Module Qd0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import QbK QjB Qf0.
Fixpoint ordinary_with_bytes(p:prog 64):bool:=match p with|StoreByte _ _=>true|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_with_bytes q|Seq x y|If _ x y=>ordinary_with_bytes x&&ordinary_with_bytes y|_=>ordinary_or_raise p end.
Lemma YfU {F} p:ordinary_with_bytes p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBY r.
Proof.
induction p;cbn[ordinary_with_bytes];intros H st t r E;try solve[exact(Ys8 _ H _ _ _ E)].
all:try solve[eapply(Yb9g _ _(IHp H));exact E].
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
Theorem YbNK {F} root(start:state 64 F)(P:state 64 F->Prop)g p: (forall s t,Yx t=Yx s ->P s ->P t) ->ordinary_with_bytes p=true ->Yez root start P p ->Yez root start P(While g p).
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
- pose proof(YfU p Safe _ _ _ B)as Ord;destruct v;try contradiction;injection E as<- <-;exact(Body _ _ _ Visit Fund B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in*;lia).
apply(IH(clock u)L u eq_refl r t(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl))) (Body _ _ _ Visit Fund B Logic.I)E Flow).
Qed.
End Qd0.
Module Qdx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbK QGV Qaj QJ Qaq QT Qd0.
Fixpoint Yfm(leaf:prog 64->bool)(callee:funname->bool)(p:prog 64):bool:=if leaf p then true else match p with|Seq a b|If _ a b=>Yfm leaf callee a&&Yfm leaf callee b|While _ b=>ordinary_with_bytes b&&Yfm leaf callee b|Dec _ _ _ b=>Yfm leaf callee b|DecCall _ _ f _ b=>callee f&&Yfm leaf callee b|Call(Some(dst,None))f _=>local_destination dst&&callee f|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->Yez root start P p.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->YcR root start P p f args.
Theorem YAr p:Yfm leaf callee p=true ->Yez root start P p.
Proof.
induction p;cbn[Yfm];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intro;exact(leaves q H)|]end;try discriminate.
- intro Q;apply YbNF;[exact same|auto].
- rewrite andb_true_iff;intros(A&B);apply YbND;auto.
- rewrite andb_true_iff;intros(A&B);apply YbNE;auto.
- rewrite andb_true_iff;intros(K&B);apply YbNK;[exact same|exact K|auto].
- lazymatch goal with|-context[match ?kind with _=>_ end]=>destruct kind as[[dst[handler|]]|]end;try discriminate.
rewrite andb_true_iff;intros(L&K);apply YbNH;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q);apply YbNG;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.
End Qdx.
Module QAP.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QdI Qaj Qab.
Local Opaque evaluate.
Import QvI QaH Qaf.
Import SourceSemantics.
Import Qbf QvI Qdx QbK Qaq.
Definition YbNL:list funname:=[strlit "move_ether";strlit "emit_transfer_log";strlit "run_precompile"].
Definition YIC f:=existsb(fun k=>bool_decide(f=k))YbNL.
Definition prologue_reads f:=if YIC f then false else arithmetic_reader 3 f.
Local Opaque Yi arithmetic_reader YIC.
Lemma YbNM {F}:@read_env F prologue_reads.
Proof. intros f R;unfold prologue_reads in R;destruct(YIC f)eqn:E in R.
- discriminate R.
- exact(@Yb3 F 3 f R). Qed.
Local Transparent arithmetic_reader YIC Yi.
Definition YbNN:=Yfm(arithmetic_read_only prologue_reads)(fun f=>prologue_reads f||YIC f).
Example reflected_prologue:YbNN prologue=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque arithmetic_reader prologue_reads YIC Yi.
Definition YbNO {F}(entry:state 64 F)ev rec cap:=forall site f args,YIC f=true ->YJ site f args ->YcR prologue entry(fun s=>root_credit s ev rec cap)site f args.
Theorem YbNP {F}(entry z:state 64 F)ev rec cap r:code entry=Yi ->root_credit entry ev rec cap ->YbNO entry ev rec cap ->evaluate(prologue,entry)=(r,z) ->Yb6d r ->root_credit z ev rec cap.
Proof.
intros Code Fund Actions Body End.
set(P:=fun s:state 64 F=>root_credit s ev rec cap).
assert(Frame:forall s t,Yx t=Yx s ->P s ->P t)by(intros;unfold P in*;eapply YAY;eassumption).
assert(Quote:Yez prologue entry P prologue).
{ refine(YAr prologue entry P Frame(arithmetic_read_only prologue_reads)(fun f=>prologue_reads f||YIC f)_ _ prologue reflected_prologue).
- intros p Q s rr t At Credit Run Flow;apply(Frame s t);[|exact Credit].
exact(YdJ prologue_reads(@YbNM F)p Q s t rr(YN _ _ Code _ _ At)Run).
- intros site f args K Here;apply orb_true_iff in K as[Read|Mut];[|exact(Actions site f args Mut Here)].
intros s p ls rt rr t At Credit Enter Run Flow;destruct Enter as(vs&Args&Look&Tick).
pose proof(YN _ _ Code _ _ At)as Cs;rewrite Cs in Look.
apply(Frame s t);[|exact Credit];exact(YbNM f Read vs p ls rt Look(set_locals ls(dec_clock s))t rr Cs Run). }
apply(Quote entry r z(reached_root _ _)Fund Body);destruct r;[exact End|contradiction].
Qed.
End QAP.
Module QiH.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qab.
Local Opaque evaluate.
Import QvI QaH Qaf QG.
Import SourceSemantics.
Import Qag Qcu QbI QcI QbK Qb0 QvI.
Definition Yre {F}(s:state 64 F)ev rec:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yl s rec 16=panSem.Word(n2w 0).
Lemma YbNQ {F}(s:state 64 F)ev rec:Yre s ev rec<->root_credit s ev rec YYi.
Proof.
split.
- intros(E&C&K);split;[split;[exact E|split;[exact C|constructor;exact K]]|].
assert(Max:forall off,Ybw s ev off<2^64)by(intros off;unfold Ybw;destruct(Yl s ev off)as[w];exact(w2n_lt w)).
pose proof(Max 64);pose proof(Max 192);unfold YYi,spendable;lia.
- intros((E&C&Ch) &Gas);split;[exact E|split;[exact C|]].
inversion Ch as[ec rc K|ec rc par pr kind msg fs NZ L Older];subst;[exact K|inversion Older].
Qed.
Lemma YbNR {F} root(start:state 64 F)site f args ev rec:code start=Yi ->YnL f=true -> (forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->Yre s ev rec ->YfJ p(set_locals ls(dec_clock s))(rec+n2w 16)%w) ->YcR root start(fun s=>root_credit s ev rec YYi)site f args.
Proof.
intros Code Allowed Foot s p ls rt r t At Credit Enter Run Flow;apply YbNQ in Credit.
pose proof(YN _ _ Code _ _ At)as Cs;set(en:=set_locals ls(dec_clock s))in*.
pose proof(Yh0 p en(rec+n2w 16)%w Cs(Foot s p ls rt At Enter Credit) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter)r t Run)as Mem.
assert(G:forall key,List.forallb(entry_ok key YnL)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yao _ _ Table(p,en)Cs(YCw _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YbNQ;destruct Credit as(E&C&K);unfold Yre;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table));split;[exact E|split;[exact C|unfold Yl;rewrite Mem;exact K]].
Qed.
End QiH.
Module Qib.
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
Import Qck QcI Qam QN QT.
Open Scope N_scope.
Definition Yrm:prog 64:=Store(YfP(strlit "cur_cont")24)(Var Local(strlit "snapshot")).
Example snapshot_cut_shape:Yb34=Seq Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot") [] (Seq Yrm Skip)).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YXY {F} (s t:state 64 F)rec:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(Yb34,s)=(None,t) ->globals t=globals s/\forall addr,addr<>(rec+n2w 24)%w ->memory t addr=memory s addr.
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
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Yrm)in E.
cbn[Yrm evaluate_body]in E.
match type of E with context[eval ?u(YfP _ _)]=>rewrite(YdQ u _ _ 24 Cur)in E end.
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;injection E as<-.
split;[reflexivity|intros addr Sep];apply(YEB addr(rec+n2w 24)%w[atom] (memaddrs s) (memory s)m);[split;[exact Sep|exact I]|exact Store].
Qed.
Import QaM QaH.
End Qib.
Module QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qck QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qdk Qib QbX.
Definition YbNS:prog 64:=Seq Yrm Ycj.
Definition YbNT:prog 64:=DecCall(strlit "snapshot")One(strlit "state_snapshot")[]YbNS.
Example root_prepare_tail_shape:prepared=Seq panLang.Skip YbNT.
Proof. reflexivity. Qed.
Definition YbNU(e:exp 64):=match e with Op Add[Var Global k;Const w]=>bool_decide(k=strlit "cur_cont") &&bool_decide(w=n2w 24)|_=>false end.
Definition YbNV(e:exp 64):=match e with Var Local k=>bool_decide(k=strlit "snapshot")|_=>false end.
Definition YbNW(p:prog 64):=match p with panLang.Store a e=>YbNU a&&YbNV e|_=>false end.
Definition YbNX(p:prog 64):=match p with Seq a b=>YbNW a&&Yb6W b|_=>false end.
Definition YbNY(p:prog 64):=match p with DecCall k One f[]b=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&YbNX b|_=>false end.
Definition YbNZ(p:prog 64):=match p with Seq panLang.Skip b=>YbNY b|_=>false end.
Example snapshot_origins:YBi Yb6W YbNX Ymx/\ YBi YbNX YbNY Ymx/\YBi YbNY YbNZ Ymx.
Proof. vm_compute;repeat split;reflexivity. Qed.
Ltac solve_mark_match H:=repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
Lemma YbNa p:YbNW p=true ->p=Yrm.
Proof.
destruct p;try discriminate;cbn[YbNW];rewrite andb_true_iff;intros(A&B).
unfold YbNU in A;solve_mark_match A;apply andb_true_iff in A as(K&W);apply bool_decide_spec in K,W;subst.
unfold YbNV in B;solve_mark_match B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma YbNb p:YbNX p=true ->p=YbNS.
Proof. destruct p;try discriminate;cbn[YbNX];rewrite andb_true_iff;intros(A&B);rewrite(YbNa _ A),(Yb6a _ B);reflexivity. Qed.
Lemma YbNc p:YbNY p=true ->p=YbNT.
Proof.
intro H;unfold YbNY in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K&N) &B).
apply bool_decide_spec in K,N;subst;rewrite(YbNb _ B);reflexivity.
Qed.
Lemma YbNd p:YbNZ p=true ->p=prepared.
Proof. intro H;unfold YbNZ in H;solve_mark_match H;rewrite(YbNc _ H);reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
End QiB.
Module QaW.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Section catalogue.
Variable selected:prog 64->bool.
Fixpoint collect_sites(p:prog 64):list(prog 64):= (if selected p then[p]else[]) ++match p with|Seq a b|If _ a b=>collect_sites a++collect_sites b|While _ a|Dec _ _ _ a|DecCall _ _ _ _ a|Call(Some(_,Some(_,(_,a))))_ _=>collect_sites a|_=>[]end.
Definition YbNe(d:funname*(list(varname*shape)*(prog 64*shape))):=collect_sites(fst(snd(snd d))).
Definition Ye1 root:=collect_sites root++List.flat_map YbNe(functions guestAst).
Lemma YbNf fs f args p rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(args,(p,rt)) ->forall q,List.In q(collect_sites p) ->List.In q(List.flat_map YbNe fs).
Proof.
intros D q I;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply in_flat_map;exists(f,(args,(p,rt)));split;assumption.
Qed.
Lemma YbNg f args p rt:FLOOKUP Yi f=Some(args,(p,rt)) ->forall q,List.In q(collect_sites p) ->List.In q(List.flat_map YbNe(functions guestAst)).
Proof. exact(YbNf(functions guestAst)f args p rt). Qed.
Local Opaque guestAst Yi.
Lemma YbNh {F} root(s:state 64 F)f xs p ls rt:code s=Yi ->entry_call s f xs p ls rt ->forall q,List.In q(collect_sites p) ->List.In q(Ye1 root).
Proof.
intros C(vs&_&L&_)q I;unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[params[b sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];apply in_or_app;right;exact(YbNg _ _ _ _ D q I).
Qed.
Lemma YbNi {F} root(start s:state 64 F)p:code start=Yi ->reached root start p s ->forall q,List.In q(collect_sites p) ->List.In q(Ye1 root).
Proof.
intros Code R;induction R as[|a u b v At IH Edge].
- intros;apply in_or_app;auto.
- pose proof(YN _ _ Code _ _ At)as Cu;destruct Edge;intros q0 I.
all:try solve[eapply YbNh;[exact Cu|eassumption|exact I]].
all:try solve[exact(IH q0 I)].
all:apply IH;cbn[collect_sites];apply in_or_app;right;try assumption.
all:try solve[apply in_or_app;auto].
destruct(negb _)in I;apply in_or_app;auto.
Qed.
Theorem Yc7 {F} root(start s:state 64 F)p:code start=Yi ->reached root start p s ->selected p=true ->List.In p(Ye1 root).
Proof.
intros C R S;apply(YbNi root start s p C R);destruct p;cbn[collect_sites];apply in_or_app;left;rewrite S;left;reflexivity.
Qed.
End catalogue.
End QaW.
Module QbW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QcT QaH QG Qak Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qdk Qaf QU QiB QaW QgE QbX Qda QaM Qaj.
Definition after_open_site:=Seq preparation prepared.
Definition YQY:=Seq panLang.Skip after_open_site.
Definition YbNj(p:prog 64):=match p with Seq _ b=>YbNZ b|_=>false end.
Definition YbNk(p:prog 64):=match p with Seq panLang.Skip b=>YbNj b|_=>false end.
Definition Yq5(mark:prog 64->bool)(parent:prog 64):=YBi mark(YjT mark)Ymx/\ Ye1(YjT mark)QG.entry_call=[parent] /\ excludes_site(Yiw mark(YjT mark))(fun _=>true)QG.entry_call=true/\ mark QG.entry_call=false.
Example preparation_origins:Yq5 YbNZ after_open_site/\Yq5 YbNj YQY/\Yq5 YbNk root_open.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkM {F} mark parent(start s:state 64 F)q:Yq5 mark parent ->code start=Yi ->reached QG.entry_call start q s ->mark q=true ->exists x,reached QG.entry_call start parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&Initial&Off)C At M.
destruct(Ygm mark _ _ D P QG.entry_call start s q C Initial Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C R Matched)as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Theorem YbNl {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start prepared s ->exists x u en z ret,reached QG.entry_call start root_open x/\ reached QG.entry_call start(Yh guestFn_frame_open)en/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\ Ya en(strlit "kind")(n2w 0) /\ (exists msg,Ya en(strlit "msg")msg/\Ya x(strlit "msg")msg) /\Yx en=Yx x/\ Yx u=Yx z/\ reached QG.entry_call start after_open_site u/\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A&B&D).
destruct(YkM _ _ _ _ _ A C R eq_refl)as(u&Ready&Step);unfold after_open_site in Step;inversion Step;subst.
destruct(YkM _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YQY in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(YkM _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YN _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(YfI msg(eq_sym Sh))as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End QbW.
