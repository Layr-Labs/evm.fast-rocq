From Candidate Require Import ProofBatch0003 ProofBatch0007 ProofBatch0000 ProofBatch0036 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0012 ProofBatch0027 ProofBatch0026 ProofBatch0045 ProofBatch0037 ProofBatch0033 ProofBatch0013 ProofBatch0004 ProofBatch0001 ProofBatch0019 ProofBatch0020 ProofBatch0014 ProofBatch0046 ProofBatch0055 ProofBatch0018 ProofBatch0023 ProofBatch0022 ProofBatch0016 ProofBatch0024 ProofBatch0015 ProofBatch0054 ProofBatch0041 ProofBatch0063 ProofBatch0056 ProofBatch0081 ProofBatch0078 ProofBatch0057 ProofBatch0085 ProofBatch0083 ProofBatch0047 ProofBatch0030 ProofBatch0011 ProofBatch0058 ProofBatch0042 ProofBatch0035 ProofBatch0062 ProofBatch0028 ProofBatch0049 ProofBatch0038 ProofBatch0034 ProofBatch0043 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0061 ProofBatch0060 ProofBatch0066 ProofBatch0084 ProofBatch0082 ProofBatch0077 ProofBatch0080 ProofBatch0008 ProofBatch0010 ProofBatch0067 ProofBatch0073 ProofBatch0074 ProofBatch0076 ProofBatch0059 ProofBatch0079 ProofBatch0072 ProofBatch0070 ProofBatch0025 ProofBatch0065 ProofBatch0071 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0064 ProofBatch0068 ProofBatch0069 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Stdlib Require ZArith.
From Galette.HOL.src.combin Require combin.

Module Qdq5.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Local Opaque evaluate Yi.
Import Qdq4 QRJ Qjn QtS QeV QanE QjN Qbg.
Lemma YjaK {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(snd Yw8,s)=(Some(Exception evm_tag err),t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run.
destruct(YCt _ _ _ QAx.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v & last & Path & Here & Bind)].
{ destruct(evaluate_invariants _ _ _ _ Early)as(D & _ & B & _).
exact(YaHP s t ev rec bs pl rows n bo arr tx log builder msg fence first
(Yf6 _(@YaPm F)_ child_prefix_is_read_only s t _(proj1 M)Early)D B I). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(Yf6 _(@YaPm F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep.
pose proof(YaHP s v ev rec bs pl rows n bo arr tx log builder msg fence first
(eq_trans(eq_sym Data)Keep)(YbN _ _ _ _ Here)(Qbg.reached_byte_order _ _ _ _ Here)I)as Iv.
assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybm in Bind,Here;rewrite YapU in Bind,Here.
assert(Avoid:@Y7o F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YIp x vs p ls rt Look)as(-> & _).
exact(Yjh(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Ya4j true _ _ _ _(strlit "cm")One(strlit "child_message")YaFH launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(YIp(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct(Yi9o(set_locals ls(dec_clock v))mid ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first Cv Fr
(Yjw v(set_locals ls(dec_clock v))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Iv)Typed Body)as([m ->] & Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlG _ _ _ _ Launch);exact(proj1 M)).
pose proof(YcVR site fin m err Cs Cm Tail)as Same.
apply(Yjw fin t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans Exit End)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
exact(YaHP site fin ev rec bs pl rows n bo arr tx log builder msg fence first Same D B
(Yjw mid site ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)).
Qed.
End Qdq5.

Module Qayv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Ql3.
Import QWz Qb21 Qb22 Qv6 Qqk QaB Qm4.
Import Qamt Qaim Qbg Qj3.
Import Qajf Qdq3 Qdq5 QeV Qqs.
Theorem YjaI {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(Ybz9 s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YdAm s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
apply(Yjw last t ev rec bs pl rows n bo arr tx log builder msg fence first End).
destruct Cases as[->| ->].
- exact(YjaL u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
- exact(YjaK u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
Qed.
End Qayv.

Module QcYj.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaV Qbr QCx.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qao Qat.
Import QU QCS QaP Qbd.
Import QWx QeV.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop)(key:mlstring)(w:word 64).
Variable transfer:forall x y,Yl y=Yl x ->P x ->P y.
Variable exit_frame:forall x y,Yl y=Yl x ->Q x ->Q y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->
forall x t,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->Yaw4 root start P key w site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->Ya x key w ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->YJ site f args ->
forall x b ls rt err t,reached root start site x ->P x ->Ya x key w ->
QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem YjSc p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->
forall x t err,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn[fallthrough_check keeps_operand_on_descent];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t err R Px Key E;exact(leaves q H x t err R Px Key E)|]end;try discriminate.
- intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply Yav;[apply YbqI;exact No|exact Key]|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;
apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
{ injection E as -> <-;exact(IHp1 A KA x z err(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Px Key L). }
apply(IHp2 B KB z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold Ya;rewrite(Ybl key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check(conj eq_refl eq_refl)x b ls rt err z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow(conj eq_refl eq_refl)x b ls rt err z R Px Key)end;[exists vs;auto|exact B]. }
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u err At);[apply(transfer z en eq_refl)|apply Yav;[apply YbqI;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QcYj.

Module QcFW.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import Qbz Qjb Qax Qmj Qbi.
Import QrS QaQZ QWx.
Import QNx Qbe.
Import QaE QQ QacB Qet QbQ QjF Qa7 QaJ QaF Qce.
Import Qar3 QGP Qasu Qby0 Q7S QUB.
Import QcDY QbF3 Qahc.
Import QcDZ Qagg.
Import Q71 Qatt.
Import Qcig QeV QWu.
Lemma YeZJ {F}(x t:state 64 F)f args b ls rt err:
mapped x ->remaining_setup_call f=true ->QJ.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->
Yx t=Yx x.
Proof.
intros M Allow Entry Run.
pose proof Entry as(vs & _ & L & _).
set(en:=set_locals ls(dec_clock x))in *.
assert(Quiet:Yeu f=true ->False).
{ intro Q;exact(Yjh(b,en) (proj1 M) (Yrw x f args b ls rt(proj1 M)Entry Q)_ _ Run err eq_refl). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude].
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 M)in L;exact(YbP 12 f Read vs b ls rt L en t _(proj1 M)Run). }
unfold Ye61 in Named;apply Ymf in Named;destruct Named as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
try discriminate Exclude;try discriminate NotExt;try solve[exfalso;apply Quiet;vm_compute;reflexivity].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
exact(Yafp en t _ err(proj1 M)Run).
Qed.
Lemma Yg5W {F}(x t:state 64 F)q err:
mapped x ->buffer_setup_leaf q=true ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Yx t=Yx x.
Proof.
intros M Allow Run;apply orb_true_iff in Allow as[Store|Read].
- destruct q;try discriminate Store;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?v with _=>_ end]=>destruct v;try discriminate Run end.
- exact(Ydf _(YbP 5)q Read x t _(proj1 M)Run).
Qed.
End QcFW.

Module Qax1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL Qet QbQ.
Import Qiw Qaul Qatt.
Import QV8 QcFU.
Import QcFV Qcig QauG Qb25.
Import QcYj QcFW QeV.
Theorem Yi90 {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(YnY op)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=244 \/op=250) ->YG ev ->w2n rec+104<=w2n ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=Ygx op in let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yab s ev ->Ya s name(ev+n2w 240)%w ->
(forall x y ex,reached(Yn0 op)s(price_and_warm name(Yagz op))x ->
P x /\Yab x ev ->Ya x name(ev+n2w 240)%w ->
evaluate(price_and_warm name(Yagz op),x)=(Some(Exception evm_tag ex),y) ->
P y /\Yab y ev) ->
evaluate(Yn0 op,s)=(Some(Exception evm_tag err),t) ->
P t /\Yab t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Price Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YbDz scope dispatch(Yn0 op)s).
{ intros q x f args b ls rt At Here Enter;eapply Yn;[exact Parent|exact(Y4Z Yhe(YnY op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\Yab u ev).
assert(Same:forall x y:state 64 _,Yl y=Yl x ->J x ->J y).
{ intros x y E(Px & B);split;[apply(YaBK x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yej x y ev(f_equal(@Yx _)E)B)]. }
pose proof(YezW op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yez0 op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
assert(Data:forall(x y:state 64 _)p r,J x ->evaluate(p,x)=(r,y) ->Yx y=Yx x ->J y).
{ intros a b p r(Pa & Ba)E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
split;[exact(YaBK a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(Yej a b ev Eq Ba)]. }
refine(YjSc(Yn0 op)s J J(Ygx op)(ev+n2w 240)%w Same Same
(buffer_warm_leaf op)remaining_setup_call _ _ _ _ _ Checked Keeps s t err(reached_root _ _) (conj Ps Buf)Key Run).
- apply(YctQ(Yn0 op)s J(Ygx op)(ev+n2w 240)%w Same(buffer_warm_leaf op)remaining_setup_call).
+ intros q Allow x y R(Px & B)Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
* exact(Leaf q M Fr Root Geo L x y R(conj Px B)E).
* subst q;split;[exact(Yc0a x y(Ygx op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root Px Word E)|exact(Ygwc x y(Ygx op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root(proj1 Px)Word E B)].
* subst q;destruct(proj2 Px)as(Ix & Handles).
pose proof(Ycoo op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YgLV input ctxt s0 k sys dispatch(Yn0 op)s x y lower(Ygx op)(Yce2 op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq).
apply(Same last y Eq);exact(YcmN(Yn0 op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call _ Tail u last At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
+ intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros q Allow x y ex R Jx Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+ exact(Data x y _ _ Jx E(Yg5W x y q ex(path_mapped _ _ _ _ M R)L E)).
+ subst q;exfalso;exact(Yjh(YaCG(Ygx op),x) (YN _ _(proj1 M)_ _ R)
ltac:(vm_compute;reflexivity)_ _ E ex eq_refl).
+ subst q;exact(Price x y ex R Jx Word E).
- intros site f args Allow Here x b ls rt ex y R Jx Word Enter E.
exact(Data(set_locals ls(dec_clock x))y _ _(Same x(set_locals ls(dec_clock x))eq_refl Jx)E
(YeZJ x y f args b ls rt ex(path_mapped _ _ _ _ M R)Allow Enter E)).
Qed.
End Qax1.

Module QcFX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaaf.
Import QcsF QaAR Qahe QaS.
Import Qiw Qol.
Import QV8 QbJO.
Import Qbk9 Qpp QtS QeV Qb1R QXl QcFW Qcig.
Lemma YhhJ {F} k sh fn args p(s t:state 64 F)err:
evaluate(DecCall k sh fn args p,s)=(Some(Exception evm_tag err),t) ->clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
Lemma YeS0 {F} f:f=strlit "calculate_delegation_cost" \/ f=strlit "ext_code_of" ->@Y7o F f.
Proof.
intros H vs p ls rt Look x y ex Code Bad.
assert(Quiet:evm_free Yeu p=true).
{ destruct H as[->| ->].
- assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fd in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];vm_compute;reflexivity.
- assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];vm_compute;reflexivity. }
exact(Yjh(p,x)Code Quiet _ _ Bad ex eq_refl).
Qed.
Lemma YiVi {F}(s t:state 64 F)err:
mapped s ->evaluate(YRL,s)=(Some(Exception evm_tag err),t) ->Yx t=Yx s.
Proof.
intros M Run;unfold YRL in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;discriminate Run].
assert(Avoid:@YCz F QXl.delegated_warm).
{ intros a b ex Code E;exact(Yjh(QXl.delegated_warm,a)Code eq_refl _ _ E ex eq_refl). }
pose proof(Yb7A _ _ s t err(proj1 M)Avoid Run)as E.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))],s)=(Some(Exception evm_tag err),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate E.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
exact(YeZJ s z(strlit "charge_gas") [RField 2(Var Local(strlit "dl"))]b ls rt err M eq_refl
(ex_intro _ vs(conj A(conj L Tick)))B).
Qed.
End QcFX.

Module Qdq6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaaf.
Import QcsF QaAR Qahe QaS.
Import Qiw Qol.
Import QV8 QbJO.
Import Qbk9 QcFX QauG QeV.
Theorem YlxO {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YbDz scope dispatch anchor origin ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name rest,s)=(Some(Exception evm_tag err),t) ->
(Yaax t ev rec root bs pl rows n bo arr tx log builder msg fence first /\
(Yab s ev ->Yab t ev)) \/
exists u last key,reached anchor origin rest u /\P u /\(Yab s ev ->Yab u ev) /\Ready u /\ordered_message_handles u bs msg /\Ya u(strlit "code_address")key /\YdQ u bs tx key /\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
- exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(YbGl _ _ _ _ _ _ _ _ _ _(proj1 Ms) (YeS0 _(or_introl eq_refl))At Run)as(vs & b & ls & rt & val & z & last & Args & L & CallAt & Call & BodyAt & Body & Exit).
set(en:=set_locals ls(dec_clock s))in *.
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd L)as ->.
assert(RealPrice:reached scope dispatch Yiu en).
{ apply(Origins _ _(strlit "calculate_delegation_cost") [Var Local name]Yiu ls rt At(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YhhJ _ _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Aen:Ya en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\(Yab s ev ->Yab z ev) /\ordered_message_handles z bs msg /\YaG(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
assert(R:reached anchor origin(Yh guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(Yb7I input ctxt s0 k sys dispatch(set_locals l(dec_clock en))y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(Yh2 s(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Root ltac:(destruct Geo as[->|G];lia) (Same s(set_locals l(dec_clock en))eq_refl Live)Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(Yenh en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(YaUD en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Pz.
pose proof(Ya3E en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed.
destruct(YeAS input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(Yh2 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz & Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[YbWk|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in * end.
destruct(evaluate(Seq YRL rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq YRL rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(YRL,g))as[[res|]u]eqn:Gate in Tail.
{ injection Tail as -> <-;left.
pose proof(YiVi g u err(path_mapped _ _ _ _ M G)Gate)as Mg.
destruct(evaluate_invariants _ _ _ _ Gate)as(Dg & _ & Bg & _).
assert(Eout:Yl t=Yl u)by exact Exit.
assert(Data:Yx t=Yx z)by(exact(eq_trans(f_equal(@Yx _)Eout)Mg)).
split.
- exact(YaBK z t ev rec root bs pl rows n bo arr tx log builder msg fence first
Data(eq_trans(f_equal(@memaddrs _ _)Eout)Dg) (eq_trans(f_equal(@be _ _)Eout)Bg)
(conj Pz(conj Iz Hz))).
- intros Buf;apply(Yej z t ev Data).
apply(Yeng en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)]. }
right.
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as <-;apply YaS. }
destruct(Yb6V g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (Yh2 z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (YaJt z g _ _ _ Pr eq_refl eq_refl eq_refl) (YTC z g ev val eq_refl Placed)Dl Project Gate)as(Iu & (flag & key & fee & Form & Ku) & Loc).
assert(Kg:Ya g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as <-;apply YaS. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(YeS4 g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YTC z g ev val eq_refl Placed)Dl Project Gate).
- split.
+ intros Buf;apply(YgGv g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YTC z g ev val eq_refl Placed)Dl Project Gate).
apply(Yeng en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+ split;[exact Iu|split;[|split;[unfold Ya;now rewrite Loc|exact(conj Ku(conj Tail Exit))]]].
exact(YeS3 g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz)Hz(YTC z g ev val eq_refl Placed)Dl Project Gate).
Qed.
End Qdq6.

Module Qdq7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH1.
Import Q71 Qaaf.
Import Qiw Qol.
Import QV8 QbJO QcYf.
Import Qbk9 QcFX QauG QeV Qdq6.
Theorem YlxP {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YbDz scope dispatch anchor origin ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name(YapV rest))s ->P s ->Ready s ->Ya s name orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name(YapV rest),s)=(Some(Exception evm_tag err),t) ->
(Yaax t ev rec root bs pl rows n bo arr tx log builder msg fence first /\
(Yab s ev ->Yab t ev)) \/
exists u last,reached anchor origin rest u /\P u /\(Yab s ev ->Yab u ev) /\Ready u /\ordered_message_handles u bs msg /\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(YlxO input ctxt s0 k sys dispatch anchor origin s t err lower name(YapV rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)
as[Early|(u & last & key & Bind & Pu & Bu & Iu & Hu & Key & Mode & Body & Exit)];[left;exact Early|right].
unfold YapV in Bind,Body.
destruct(YbGl _ _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Bind)) (YeS0 _(or_intror eq_refl))Bind Body)as(vs & b & ls & rt & val & z & fin & Args & L & At & Call & RestAt & Tail & E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _(strlit "ext_code_of")[Var Local(strlit "code_address")]b ls rt Bind(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YhhJ _ _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yb7I input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor(Yh2 u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YCQ u en _ _ _ Mode eq_refl eq_refl eq_refl)Fr Root ltac:(destruct Geo as[->|G];lia) (Ynw u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu)Hu Call)as(Pz & Hz & Bz).
pose proof(YbsW input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active Real)U Saved Time Floor(Yh2 u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YCQ u en _ _ _ Mode eq_refl eq_refl eq_refl)Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in * end.
exists v,fin;split;[exact RestAt|split;[exact(Ynw z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(Yh2 z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End Qdq7.

Module Qdq8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaV Qbr QCx.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qao Qat.
Import QU QCS QaP Qbd.
Import QWx QeV.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop).
Variable transfer:forall x y,Yl y=Yl x ->P x ->P y.
Variable exit_frame:forall x y,Yl y=Yl x ->Q x ->Q y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->
forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->Ybx0 root start P site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->YJ site f args ->
forall x b ls rt err t,reached root start site x ->P x ->
QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem YiIV p:fallthrough_check leaf allow p=true ->
forall x t err,reached root start p x ->P x ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn[fallthrough_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ x t err R Px E;exact(leaves q H x t err R Px E)|]end;try discriminate.
- intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];eapply(IHp Check en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E.
{ injection E as -> <-;exact(IHp1 A x z err(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Px L). }
apply(IHp2 B z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t err(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t err(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check(conj eq_refl eq_refl)x b ls rt err z R Px)end;[exists vs;auto|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow(conj eq_refl eq_refl)x b ls rt err z R Px)end;[exists vs;auto|exact B]. }
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply(IHp Check en u err At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End Qdq8.

Module Qayw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL Qet QbQ.
Import Qiw Qaul Qatt.
Import QV8 QcFU.
Import QcFV Qcig QauG Qb25.
Import QcYj QcFW QeV.
Import Qax1 Qdq7 Qdq8.
Theorem Yf9O {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(YnY op)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=244 \/op=250) ->YG ev ->w2n rec+104<=w2n ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=Ygx op in let P:=fun u=>Yaax u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yab s ev ->Ya s name(ev+n2w 240)%w ->
evaluate(Yn0 op,s)=(Some(Exception evm_tag err),t) ->
P t /\Yab t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YbDz scope dispatch(Yn0 op)s).
{ intros q x f args b ls rt At Here Enter;eapply Yn;[exact Parent|exact(Y4Z Yhe(YnY op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\Yab u ev).
assert(Same:forall x y:state 64 _,Yl y=Yl x ->J x ->J y).
{ intros x y E(Px & B);split;[apply(YaBK x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yej x y ev(f_equal(@Yx _)E)B)]. }
pose proof(YezW op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yez0 op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
assert(Data:forall(x y:state 64 _)p r,J x ->evaluate(p,x)=(r,y) ->Yx y=Yx x ->J y).
{ intros a b p r(Pa & Ba)E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
split;[exact(YaBK a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(Yej a b ev Eq Ba)]. }
refine(Yi90 input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo Ps Buf Key _ Run).
intros x y ex R(Px & B)Word E;destruct(proj2 Px)as(Ix & Handles).
pose proof(Ycoo op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YlxP input ctxt s0 k sys dispatch(Yn0 op)s x y ex lower(Ygx op)(Yce2 op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as[(Done & Frame)|(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq)];[exact(conj Done(Frame B))|].
apply(Same last y Eq).
refine(YiIV(Yn0 op)s J J Same Same buffer_setup_leaf remaining_setup_call
(YcmN(Yn0 op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call)
Call _ _ _ Tail u last ex At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
- intros q Allow a b rv Reach Ja Eval.
exact(Data a b _ _ Ja Eval(Yg5W a b q rv(path_mapped _ _ _ _ M Reach)Allow Eval)).
- intros site f args Allow Here a body ls rt rv b Reach Ja Enter Eval.
exact(Data(set_locals ls(dec_clock a))b _ _(Same a(set_locals ls(dec_clock a))eq_refl Ja)Eval
(YeZJ a b f args body ls rt rv(path_mapped _ _ _ _ M Reach)Allow Enter Eval)).
Qed.
End Qayw.

Module QwI.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QN QQ QJ QaK QdC QcB QcL Qaw Qax Qiq Qf9 QbL Qbi QT.
Open Scope N_scope.
Import Qai QaeM.
Theorem Yy5 {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->lower<=clock s ->Y7 s.
Proof.
intros M B U Pairs Site Bound.
refine(YkX Yeo2 start s Yz lower dispatch_external dispatch_after_init eq_refl eq_refl _ _ _ M B U Pairs eq_refl Site Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QwI.

Module Qayx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qac Qa1 QaK Qbj Qa5 QaQ QbE Qcy QrO QaZ Qdy QbG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbwf QaN Qku Qai QdC Qcf Qb8 Qpf.
Lemma YfQz {F}(start s:state 64 F)lower ev rec:
code start=Yi ->YLa start ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->lower<=clock s ->Ya0 s ev rec ->
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec.
Proof.
intros C Banks U P At Cut(_ & Cur & _).
destruct(Ye9 _ _ _ _ start s dispatch_iteration_route C At)as(iter & I & R).
destruct(YFV start iter C I)as(head & pre & H & Path & On & Iter);subst iter.
assert(Route:forall ds p(x:state 64 F)q y,follows_route ds p x q y ->clock y<=clock x).
{ induction ds as[|d rest IH];intros p x q y Run;[destruct Run as[_ ->];lia|].
destruct Run as(b & u & _ & Edge & Tail);pose proof(YA8 _ _ _ _ Edge);pose proof(IH _ _ _ _ Tail);lia. }
assert(Tick:lower+1<=clock pre).
{ pose proof(Route _ _ _ _ _ R)as Time;change(clock s<=clock pre-1)in Time.
destruct(YeF pre On)as(w & _ & _ & Nz);lia. }
destruct(Ya6w QG.entry_call start lower(lower+1)ltac:(lia)U P)as(U1 & P1).
destruct(Banks lower U1 P1 head pre H Path On Tick)
as(child & ptr & tail & root & stack & ((_ & Prev & _) & (base & cap & top & _ & _ & Top & Bound & _) & _) & _).
pose proof(f_equal(@globals 64 F) (dispatch_route_frame _ _ R):globals s=globals pre)as G.
rewrite G,Prev in Cur;injection Cur as <-.
exists top;rewrite G;exact(conj Top Bound).
Qed.
End Qayx.

Module QawQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qac Qa1 QaK Qbj Qa5 QaQ QbE Qcy QrO QaZ Qdy QbG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaa Qaf QT Qbwf QsD QalC QZd Qam Qch QcR.
Local Abbreviation system_body := (Yh guestFn_process_unchecked_system_transaction).
Theorem Ylty {F}(start sys x:state 64 F):
code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Ycc x ->
exists head,reached system_body sys driver head /\driver_prefix head x.
Proof.
intros C Base At;assert(All:forall p s,reached system_body sys p s ->
(p=driver_sequence ->exists head,reached system_body sys driver head /\s=YcY head) /\
(p=Ycc ->exists head,reached system_body sys driver head /\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(YbcP YcaF start s t p driver_sequence(proj2 internal_driver_sites)C(Yn _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 1))=Some v)in H;injection H as <-;reflexivity end.
- pose proof(YbcP Yb3a start s t p Ycc(proj1 internal_driver_sites)C(Yn _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+ destruct(seq_child_cases _ _ _ _ _ Edge)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head & H & ->);exists head;split;[exact H|constructor].
+ destruct(proj2 IH eq_refl)as(head & H & Seen);exists head;split;[exact H|exact(YeK9 head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.

Theorem YfcT {F}(start sys x:state 64 F):
code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys YU x ->
exists head pre,reached system_body sys driver head /\driver_prefix head pre /\Yal Yap pre=true /\x=dec_clock pre.
Proof.
intros C Base At;inversion At as[|p s q u Here Edge];subst.
pose proof(YbcP YcQ2 start s x p YU(proj2 iteration_parent)C(Yn _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(Ylty start sys s C Base Here)as(head & Begin & Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold Yal;match goal with G:eval s Yap=Some(ValWord ?w),NZ:?w<>_,Cl:clock s<>_ |- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.

Theorem Yls9 {F}(start sys head a:state 64 F):
code start=Yi ->reached QG.entry_call start system_body sys ->
reached system_body sys driver head ->reached driver head Yz a ->
exists pre,driver_prefix head pre /\Yal Yap pre=true /\Yl a=Yl(dec_clock pre).
Proof.
intros C Base Hd At.
destruct(YasZ _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity)C Base(Yn _ _ _ _ _ _ Hd At))as(iter & I & R).
destruct(YfcT start sys iter C Base I)as(h & pre & Visit & Past & On & Eq).
assert(h=head)by(exact(YVj sys h head(YN _ _ C _ _ Base)Visit Hd)).
subst h iter;exists pre;exact(conj Past(conj On(dispatch_route_frame _ _ R))).
Qed.
End QawQ.

Module Qay5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR.
Import QzG QaM Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 QbE Qsr Qoq Qkl.
Import Qaw6.
Import QaaR QawP Qm4 Qaf Qaa QbZ.
Import Qaxr Qaxs QTa Qy8 Qgx Qbu.
Import QaxZ Qax0 Qaw5 QoB QyH.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau Qcj Qaw QjL.
Import Qku Qayx.
Lemma YjaM input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
(w2n op=244 \/w2n op=250) ->
Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(YnY(w2n op))en ->
Ya en(Ygx(w2n op))(ev+n2w 240)%w ->
YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yab en ev ->Yee en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YnY(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
Yd0 last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfd9(w2n op)en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- destruct(Yf9O input ctxt s0 k sys head(w2n op)en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Early)
as(((_ & _ & S & _) & I) & _);exact(conj S I).
- destruct(YcTZ input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)
as((Pre & Ipre) & Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(YbN _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(Ynw pre g ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data)Dom Byte Pre)as(_ & _ & Stack & _).
pose proof(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data)Dom Byte)as Ig.
exact(Yjw mid last ev rec bs pl rows n bo arr tx log builder msg fence first End
(YjaI g mid ev rec exn bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Me Reach) (proj1 Geo)(conj Stack Ig)Throw)).
Qed.
Theorem YjaJ input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
(w2n op=244 \/w2n op=250) ->
Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yh(Yaz(w2n op)))en ->
YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yab en ev ->Yee en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh(Yaz(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
Yd0 last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(YhhK(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- exact(conj S I).
- apply(Yjw z last ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(YjaM input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Geo Fr Place(Yn _ _ _ _ _ _ Site Reach)Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval).
Qed.
End Qay5.

Module QazI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR.
Import QzG QaM Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 QbE Qsr Qoq Qkl.
Import Qaw6.
Import QaaR QawP Qm4 Qaf Qaa QbZ.
Import Qaxr Qaxs QTa Qy8 Qgx Qbu.
Import QaxZ Qax0 Qaw5 QoB QyH.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau Qcj Qaw QjL.
Import Qku Qayx.
Import QawQ QiD QHo.
Import Qayr.
Import Qay5 QaE.
Theorem YlVt input ctxt s0 k sys head a b(op:word 8)lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YLa start ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->
Yee a bs pl rows n bo arr tx log builder msg fence first ->
Ydeo bs pl rows n bo arr tx log builder msg fence first a ->
Yav6 b bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix
((ev & rec & acc & store & Fr & Lo & Gap & Stack & Memory) & v & r & _ & _ & (V & _) & Buf).
pose proof(proj1 Stack)as Ev;unfold YD in V,Ev;rewrite Ev in V;injection V as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound(evaluate_clock _ _ _ _ Step))as Time.
pose proof(Yy5 start a lower M(Qau.Yad _ _ _ D)U P Site Time)as Arena.
destruct(YfQz start a lower ev rec(proj1 M)Banks U P Site Time Stack)as(top & Top & Below).
assert(Ready:YfD a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
rewrite Sp in Top;injection Top as <-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:Yi9 ev rec[])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(Yf9I input ctxt s0 k sys head(w2n op)a b lower ev rec[]ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr(or_introl eq_refl)Fetch Ix Ready Buf Step)as[Done|[exn[z Fail]]];[exact Done|].
pose proof(Yis Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YbDw Yz a(YaY a(n2w(w2n op)))z(w2n op)exn Call
(proj1 Ma)eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(YjaJ input ctxt s0 k sys head op lower ev rec[]ev en last exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Sep Fr(or_introl eq_refl) (Yn _ _ _ _ _ _ At Hen)
(Ynw a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data
(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready)
(Yej a en ev Data Buf)
(YJR a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)
Body)as Thrown.
destruct(YaQ YI Yz a)as(j & W).
destruct(YgY a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(YezT a z b exn bs pl rows n bo arr tx log builder msg fence first
(YP _(YaY a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
destruct(Yjw last z ev rec bs pl rows n bo arr tx log builder msg fence first
End Thrown)as(Sz & Iz).
split;[exact Iz|exists ev,rec;auto].
Qed.
End QazI.

Module QcYk.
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
Import Qam QU QJ QT QN QaC QQ Qac QCW QTS Qwn Qdr Qbp QaK Qa1 Qgx QBO Qaa QdE Qca.
Local Opaque evaluate Yi.
Import QNK Qm4 Q9w QzF QeO Qcf.

 
Import QiD Qeg Qamn.
Lemma YlJK {F}(s z t:state 64 F)exn bs pl rows n bo arr tx log builder msg fence first:
mapped z ->YlD bs pl rows n bo arr tx log builder msg fence first z ->
evaluate(Yve,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
YlD bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros M(ev & rec & a & b & Fr & Low & Gap & L)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(Yg9 caught t exn(proj1 M)eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Yix z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)as((Ev & Cur & Empty & Placed) & G).
pose proof(YUx entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(Yduh entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b M G Empty Ev Fr Cur Low Gap Arg Body)as Mem.
apply(Yqp bs pl rows n bo arr tx log builder msg fence first u t End).
exists ev,rec,a,b;exact(conj Fr(conj Low(conj Gap(conj St Mem)))).
Qed.
End QcYk.

Module Qdq9.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Open Scope N_scope.
Import finite_map.
Import QN QkZ QJ Qa8 Qbl.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QG2 QjN Qat Qac QcQ QU.
Import QCD QTA QeT QbCw QJw.
Import QoB.
Import Qci QjR Qag.
Import Qab Qap Qm4 Qer QeL Qd6 Qbr Qaa.

Import Qeg.
Import QoH QBE Qet.
Theorem YhQf {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(Yj9 p)=fst(Yj9(YnY op)) ->
prefix_target Yhe[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag,evaluate(YdN p,s)=(None,pre) /\Yx pre=Yx en /\
reached p s(Yh guestFn_generic_call)en /\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
YlW en /\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(forall ev rec,YG ev ->Yik mid ev rec ->Yik t ev rec).
Proof.
intros Kind Actual Cut M Run.
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:YlW(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(YlG _ _ _ _ Site)).
rewrite Actual in Args;pose proof(Yam9 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlG _ _ _ _ Site),(proj1 M)in Fn;apply YajO in Fn;subst b.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(YL1 fin t ev rec End).
exact(Yr8 after_started post fin ev rec 1 _ started_tail_checked Mp Fr(YL1 mid post ev rec eq_refl Im)Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End Qdq9.

Module QcYl.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import Qy8 Qpd.
Import QbQ.
Import Qgf QcX5.
Import QyH.
Import QCD Qaot Qm4.
Import QcYe QNK Qaw5 Qai Qan Qa6 QAM Qcf.
Import Qeg QiD.
Import Qdq9 Qafx QBE QoH QHo Qet.
Definition YeU8 {F}(start:state 64 F)bs pl rows n bo arr tx log builder rootmsg fence first :=
forall f caller s t ev rec tail a b,reached QG.entry_call start(Yh f)caller ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached(Yh f)caller Ybm s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->
Yee s bs pl rows n bo arr tx log builder rootmsg fence first ->YcZ s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YlW s ->
w2n YF<=w2n bs ->
Yab s ev ->YE4 t.
Theorem YhQq {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(Yh(Yaz op))s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=244 \/op=250) ->Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
Yee s bs pl rows n bo arr tx log builder msg fence first ->
P s ->Yab s ev ->evaluate(Yh(Yaz op),s)=(Some(panSem.Return ret),t) ->
YeU8 start bs pl rows n bo arr tx log builder msg fence first ->YE4 t.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run Launch.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars & Ar & Stack & Links & a & b & G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YhiF op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto)Ms Ars Ar Geo Fr SeparatedRanges Stack(conj Buf Entries)Links G Run)
as(u & last & Suffix & Body & End & Key & Bu & ArsU & ArU & StU & LinkU & GU).
assert(Cut:prefix_target Yhe[] (YnY op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(YnY op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YhQf op _ u last ret Op eq_refl Cut(path_mapped _ _ _ _ Ms Suffix)Body)as(pre & en & mid & flag & Prefix & Data & Inner & Call & Args & Exit & SuffixTransfer).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu & Iu).
destruct(YcTZ input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Handler Suffix)U Saved Time Floor Order Op(proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges(conj AtU Iu)Bu Key Prefix)as((Pre & Ipre) & Bpre).
assert(En:ready en).
{ apply(Ynw pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(YbN _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:Yee en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(YbN _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE & ArE & StE & LinkE & ac & sk & GE).
pose proof(Yej pre en ev(eq_sym Data)Bpre)as Ben.
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2:{ destruct(Ya8c en mid ev rec flag
(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ben)Call Zero)as(_ & Lm).
exists ev,rec;split;[exact(proj1 Geo)|split;[exact(proj1(proj2 Geo))|]].
exact(YL1 last t ev rec End(SuffixTransfer ev rec(proj1 Geo)Lm)). }
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
apply(YapT mid t Eq).
exact(Launch _ s en mid ev rec tail ac sk Site Kind(Yn _ _ _ _ _ _ Suffix Inner) (proj1 StE)ArsE ArE Geo Ien
(Ya5R en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE(proj1 Geo)LinkE)
Call Args Floor Ben).
Qed.
End QcYl.

Module Qdra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet Qkl.

Import QcYh.
Import QiD.
Import QcYl QHo.
Theorem YhQp input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys driver head ->reached driver head Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=244 \/op=250) ->Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s Yan=Some(ValWord(n2w op)) ->Yee s bs pl rows n bo arr tx log builder msg fence first ->
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yab s ev ->evaluate(Yz,s)=(None,t) ->
YeU8 start bs pl rows n bo arr tx log builder msg fence first ->YE4 t \/
(exists exn z,evaluate(dispatcher,YaY s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call Launch.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Cs _ _(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Drive Site)))).
pose proof(Yis driver head s t(n2w op)C Site Fetch Call)as Ds.
destruct(YaQ YI Yz s)as(j & W).
destruct(YgY s t(n2w op)j C Fetch Call W)as(z & cost & Price & [(rv & Run & -> & _)|(exn & h & Fail & _)]).
2:{ right;exists exn,z;exact Fail. }
destruct(YbVj driver head(YaY s(n2w op))z op rv Op C eq_refl Ds Run)as(en & last & ret & Hen & Entry & Body & End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx s)as Data.
pose proof(YhQq input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo(YJR s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (Ynw s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Live)(Yej s en ev Data Buf)Body Launch)as Good.
assert(Same:Yl(set_locals(locals s)z)=Yl last)by exact End.
left;exact(YapT last _ Same Good).
Qed.
End Qdra.

Module Qdrb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Ql3.
Import QWz Qb21 Qb22 Qqs Qv6 Qqk QaB Qm4.
Import QagM Qaim Qajf QeV.
Local Example refund_quiet:evm_free Yeu Yo2=true.
Proof. vm_compute;reflexivity. Qed.
Import QoH QBE Qet.
Lemma YhQw {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->Yik s ev rec ->
evaluate(YOy,s)=(Some(Exception evm_tag rv),t) ->Yik t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YEM(Yt5 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t rv(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t rv(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))refund_quiet End)as(w & Cond & Push).
pose proof(YaMD s u ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr I A)as Iu.
pose proof(YaMD u v ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(YdkS v w ev rec Mv Fr Iv Cond)as Iw.
exact(Yr8 YHU w t ev rec 2 _ reject_push_effect(YP _ _ _ _ Cond Mv)Fr Iw Push eq_refl).
Qed.
End Qdrb.

Module Qdrc.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Local Opaque evaluate Yi.
Import Qaou Qeg QRJ Qjn QtS QeV QanE QjN Qbg.
Import QoH QBE Qet.
Lemma YhQv {F}(s t:state 64 F)ev rec err:
mapped s ->YG ev ->Yik s ev rec ->
evaluate(snd Yw8,s)=(Some(Exception evm_tag err),t) ->
Yik t ev rec.
Proof.
intros M Fr I Run.
destruct(YCt _ _ _ QAx.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v & last & Path & Here & Bind)].
{ exact(YrU s t ev rec
(Yf6 _(@YaPm F)_ child_prefix_is_read_only s t _(proj1 M)Early)I). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(Yf6 _(@YaPm F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep.
pose proof(YrU s v ev rec
(eq_trans(eq_sym Data)Keep)I)as Iv.
assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybm in Bind,Here;rewrite YapU in Bind,Here.
assert(Avoid:@Y7o F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YIp x vs p ls rt Look)as(-> & _).
exact(Yjh(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Ya4j true _ _ _ _(strlit "cm")One(strlit "child_message")YaFH launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(YIp(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct(YhQg(set_locals ls(dec_clock v))mid ev rec gas bank val Cv Fr
(YL1 v(set_locals ls(dec_clock v))ev rec eq_refl Iv)Typed Body)as([m ->] & Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlG _ _ _ _ Launch);exact(proj1 M)).
pose proof(YcVR site fin m err Cs Cm Tail)as Same.
apply(YL1 fin t ev rec(eq_trans Exit End)).
exact(YrU site fin ev rec Same
(YL1 mid site ev rec eq_refl Im)).
Qed.
End Qdrc.

Module QaTK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Ql3.
Import QWz Qb21 Qb22 Qv6 Qqk QaB Qm4.
Import Qamt Qaim Qbg Qj3.
Import QagM Qajf Qdrb Qdrc QeV Qqs.
Import QoH QBE Qet.
Theorem Ycg5 {F}(s t:state 64 F)ev rec err:
mapped s ->YG ev ->Yik s ev rec ->
evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->
Yik t ev rec.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(Ybz9 s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yik u ev rec).
{ apply(Ycg4 s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
apply(YL1 last t ev rec End).
destruct Cases as[->| ->].
- exact(YhQw u last ev rec err Mu Fr Iu Branch).
- exact(YhQv u last ev rec err Mu Fr Iu Branch).
Qed.
End QaTK.

Module Qdrd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QQX Qcf.
Import Qma Qeg.
Import Qgx QjR Qci Qbu QaM QjN.
Import Qh1 QnL QeN QO3 QQ QQy QTa Qrq Qak QaF.
Import QSV Qat QeK.
Import Qb1 QWY Qbd.
Import Qy8 Qbca QbQ.
Import Qgf.
Import QcYi Qm4 QyH.
Import QoH QBE.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem Yk22 {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->YG ev ->
(Yab s ev /\Yee s bs pl rows count bo arr tx log builder msg fence first) ->Yg2 s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yik t ev rec \/
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last /\
(Yab u ev /\Yee u bs pl rows count bo arr tx log builder msg fence first) /\Yg2 u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\YoX s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YU9 Scan s t:=right;injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YU9 Scan s t.
- destruct p;try solve[YU9 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Yrh f)as[cost|]eqn:Price;[|YU9 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(YhhL _ _ _ _ _ _ _ _ _ _ _ Price(proj1 M)Site Run)
as[Same|(mid & last & Bind & At & Body & End)].
{ left;exact(YrU s t ev rec Same(conj(proj1 Live)(proj1 Buf))). }
destruct(YV9 s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs & body & ls & rt & val & z & _ & _ & Call & ->);exact(YP _ _ _ _ Call M)).
pose proof(Ya2o operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YaXs s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(YYa s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as[Early|(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To)].
{ left;exact(YL1 last t ev rec End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem YlxL {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YG ev ->(Yab s ev /\Yee s bs pl rows n bo arr tx log builder msg fence first) ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh(Yaz op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yik t ev rec \/
exists u last,reached(Yh(Yaz op))s(YnY op)u /\
evaluate(YnY op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last /\
(Yab u ev /\Yee u bs pl rows n bo arr tx log builder msg fence first) /\Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a b /\YoX s u ev /\globals u=globals s /\Ya u(Ygx op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold YnY,YdGH.
destruct(scan_message_operands 8(Yh(Yaz op)))as[q price]eqn:Cut;cbn.
destruct(Yk22(Ygx op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as[Early|(u & last & R & E & Frame & Bu & G & Hi & Gl & Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End Qdrd.

Module Qdre.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag Qlo.
Import QFh QjR Qgx.
Import Qy8.
Import QcFM QbQ.
Import Qgf QcFN.
Import Qdrd Qm4.
Import QoH QBE.
Theorem YlxM {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->Y7 s ->child_arena s rec ->Yi9 ev rec tail ->YG root ->
(root=ev \/w2n ev+280<=w2n root) ->Ya0 s ev rec ->(Yab s ev /\Yee s bs pl rows n bo arr tx log builder msg fence first) ->Ybf s ev msg ->
YcZ s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(Yh(Yaz op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yik t ev rec \/
exists u last,reached(Yh(Yaz op))s(YnY op)u /\
evaluate(YnY op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last /\
Ya u(Ygx op)(ev+n2w 240)%w /\(Yab u ev /\Yee u bs pl rows n bo arr tx log builder msg fence first) /\Y7 u /\child_arena u rec /\Ya0 u ev rec /\Ybf u ev msg /\
YcZ u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(Ya5R s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(YlxL op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)
as[Done|(u & last & R & Body & Eq & Bu & (St & New) & High & Gl & Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h & f & top & Ptr & Ord);exists h,f,top;split;[unfold YaL in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdfS s u ev root High Fr Above)as(KeepA & KeepB).
assert(Share:Ybf u root msg).
{ destruct G as(_ & (floor & A & B & _) & _);destruct New as(_ & (hp & Pa & Pb & _) & (At & Bt));unfold Ybf;split;congruence. }
exact(Ya5R u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End Qdre.

Module Qdrf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QBJ QdN QgW QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR.
Import QzG QaM Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 QbE Qsr Qoq Qkl.
Import Qaw6.
Import QaaR QawP Qm4 Qaf Qaa QbZ.
Import Qaxr Qaxs QTa Qy8 Qgx Qbu.
Import QaxZ Qax0 Qaw5 QoB QyH.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau Qcj Qaw QjL.
Import Qku Qayx.
Import Qeg QoH QBE QaTK Qdre QAM.
Lemma YhQx input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
(w2n op=244 \/w2n op=250) ->
Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(YnY(w2n op))en ->
Ya en(Ygx(w2n op))(ev+n2w 240)%w ->
YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yab en ev ->Yee en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YnY(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
Yik last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
destruct(Yfd9(w2n op)en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- destruct(Yf9O input ctxt s0 k sys head(w2n op)en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Early)
as(((_ & _ & S & _) & I) & Bt).
exact(conj S Bt).
- destruct(YcTZ input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)
as((Pre & Ipre) & Bpre).
destruct Pre as(_ & _ & Stack & _).
apply(YL1 mid last ev rec End).
exact(Ycg5 g mid ev rec exn
(path_mapped _ _ _ _ Me Reach) (proj1 Geo)
(YrU pre g ev rec(eq_sym Data) (conj Stack Bpre))Throw).
Qed.
Theorem YhQu input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
(w2n op=244 \/w2n op=250) ->
Yi9 ev rec tail ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yh(Yaz(w2n op)))en ->
YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yab en ev ->Yee en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh(Yaz(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
Yik last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(YlxM(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- exact(conj S I).
- apply(YL1 z last ev rec End).
exact(YhQx input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Geo Fr Place(Yn _ _ _ _ _ _ Site Reach)Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval).
Qed.
End Qdrf.

Module QcYm.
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
Import Qam QU QJ QT QN QaC QQ Qac QCW QTS Qwn Qdr Qbp QaK Qa1 Qgx QBO Qaa QdE Qca.
Local Opaque evaluate Yi.
Import QNK Qm4 Q9w QzF QeO Qcf.

 
Import QoH QHo QBE.
Lemma YfxD {F}(s z t:state 64 F)exn:
mapped z ->YE4 z ->
evaluate(Yve,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
YE4 t.
Proof.
intros M(ev & rec & Fr & Gap & L)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(Yg9 caught t exn(proj1 M)eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YL1 z entry ev rec eq_refl L)as((Ev & Cur & Empty & Placed) & G).
pose proof(YUx entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(Ycmi entry u ev rec err v M Empty Ev Cur Fr Gap Arg Body G)as Mem.
apply(YapT u t End).
exists ev,rec;exact(conj Fr(conj Gap(conj St Mem))).
Qed.
End QcYm.

Module QazJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71 Qaaf.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR.
Import QzG QaM Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 QbE Qsr Qoq Qkl.
Import Qaw6.
Import QaaR QawP Qm4 Qaf Qaa QbZ.
Import Qaxr Qaxs QTa Qy8 Qgx Qbu.
Import QaxZ Qax0 Qaw5 QoB QyH.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau Qcj Qaw QjL.
Import Qku Qayx.
Import QawQ.
Import Qayr.
Import Qay5 QaE.
Import QiD Qeg QcYk.
Import QcYl Qdra Qdrf QcYm QBE QHo.
Theorem quiet_dispatch_buffer input ctxt s0 k sys head a b(op:word 8)lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YLa start ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yah bs tx ->
reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->
Yee a bs pl rows n bo arr tx log builder msg fence first ->
Ydeo bs pl rows n bo arr tx log builder msg fence first a ->
YeU8 start bs pl rows n bo arr tx log builder msg fence first ->YE4 b.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix
((ev & rec & acc & store & Fr & Lo & Gap & Stack & Memory) & v & r & _ & _ & (V & _) & Buf)Launch.
pose proof(proj1 Stack)as Ev;unfold YD in V,Ev;rewrite Ev in V;injection V as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound(evaluate_clock _ _ _ _ Step))as Time.
pose proof(Yy5 start a lower M(Qau.Yad _ _ _ D)U P Site Time)as Arena.
destruct(YfQz start a lower ev rec(proj1 M)Banks U P Site Time Stack)as(top & Top & Below).
assert(Ready:YfD a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
rewrite Sp in Top;injection Top as <-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:Yi9 ev rec[])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(YhQp input ctxt s0 k sys head(w2n op)a b lower ev rec[]ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr(or_introl eq_refl)Fetch Ix Ready Buf Step Launch)as[Done|[exn[z Fail]]];[exact Done|].
pose proof(Yis Yz a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YbDw Yz a(YaY a(n2w(w2n op)))z(w2n op)exn Call
(proj1 Ma)eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal(@Yx _)Entry:Yx en=Yx a)as Data.
pose proof(YhQu input ctxt s0 k sys head op lower ev rec[]ev en last exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Sep Fr(or_introl eq_refl) (Yn _ _ _ _ _ _ At Hen)
(Ynw a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data
(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready)
(Yej a en ev Data Buf)
(YJR a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)
Body)as Thrown.
destruct(YaQ YI Yz a)as(j & W).
destruct(YgY a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(YfxD a z b exn
(YP _(YaY a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
exists ev,rec;exact(conj Fr(conj Gap(YL1 last z ev rec End Thrown))).
Qed.
End QazJ.

Module QkW.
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
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo Qah ProtectedGlobal QbU Qae.
Import QdO.
Import Qak QeN QiY Qjt QjE QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QbF Qkt Qbr Qag.
Import Qi6 QjP Qh9.

Import QdN QO3 QQX.
Import Qma Qeg.
Import QT2 QUi.
Import QQ4 QUr QQY QzD.
Import Qjp QjL Qq7.
Import QN4 QoK QAC Q8F QGr Qgb.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import QbK QaF Qce Qm3 QAB Qb1 Qbq.
Import Qca.
Import QLO QAj.
Import Qkc Qeq QHv QJR.
Import Qk7 Qc6 Qaf Qau Qa5 Qcy Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel QaK Qay.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.

Import Qbc QK1 QaS Qad Qb8.
Import QR8 Qa1 Qdi Qjf Qfq QyZ QcW.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF QbS QeJ.
Import Q96 QDb Qku Qgw Qaw Qcc Qbh Qia QpG QbE QcL Qai QG Qaa Qaj QQ QaH.
Import Qxg QeX Qsl.
Import SourceSemantics.
Import QdQ Qdr Qac Qat QfX Qgn QaP.
Import QmM Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.
Import Qcc.

Import QFV.
Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW.
Import QUN QGC QN4 QHe.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf QjE QoK QaV.
Import QeN QiY QaE.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qiu Qd9 Qbe Qbv QabM Qaje Q95 Qxl QgM QlG Qa3 Qbr QHj Qjf Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QbQ Qer QB3 Qon QRW QsG Qb8.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QtZ QAM QBJ QgW QBD Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh.
Import Qgf QalE.
Import Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG.
Import Qsl QzG Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr Qia.
Import Qyh QRg.

Import QI4 Qor.
Import QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QoI QSC QBw QcL.
Import QoT QEB QCr.
Import QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s.
Import QO9.
Import QRm.
Import Qaky.
Import QqM QBm QCq Q61 Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import Qmh QWo.

Import QLP Qn1 QmT QlF QjC Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QyZ QoL QiX QgB Qj4 Qq7 QaL Qa7 QAB.

Import QeG QBe Qwn Qdr Qks QaX.

Import QPe.
Import Quv.

Import Qri Ql4 Qa0.

Import QbZ QaN QxF.
Import Qku Qakk QOF.

Import Qxo QTi QwF Qyr QTg QOA Qds QaI.

Import QajJ Q96 QamK QaoC.
Import Qqp QKo QkT.


Import Qxg.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA.
Import QagM QFK Qae0 QcK Qaim Qqs QZq QHj.


Import QxX Qaw QbQ QkZ Qnv Qh1 Qkb Qxp QjM QhF QhS Qa3.
Import QCD QoB.
Import Qajf QacI.

Import MessageFields Qm4 Ql3 QdO QMG QlO.
Import Qaou Qjn QanE.
Import QoH QBE Qet.
Import Qxl QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qpp QtS Qaab QG2 Qln QjN.
Import Qxq Qbu.
Import QagX Qp1 Q4k QQu QcE QaB Qbl Qbg.


Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA QnT.
Import QjZ QbD QKa.
Import QdQ QxT.
Import QvP Qgg QbK.
Import QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qbj Qq1.
Import Qep.
Import QM0 Qox QiT Qh8.


Import Qbw QpY QbU Qkc.
Import Q7B Qok.
Import QahA.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QoZ QcZ QjL Qeq QaF.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import QOU Q1C QBN QafL Q4S QBM Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.

Import QabB Q7p Qke QEZ.
Import QdS QHe QiG QhI QGC QaJ QaC Qbc.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qax QasH QbV.
Import Q2A QauE.
Import QsG QpG Qjf Qgw Qp2 Qpf QV7 Qbe QdC.
Import QaxX QawN Q4t QpA QavI Qj6 QaS.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QhH QTx Qb8 QCW.
Import QuN QcM Qnz QaR QeX QeJ Qfq QbS QGu.
Import QsU Qvn Qdq QiM Qdj Qih QQ QG QN QT Qaj Qau QJ Qad Qae.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 QdX Qcf Qa2 Qom QiU QY Qap QZ Qbq Qbv Qab Qaa Qac Qag Qak Qay Qam QU Qah ProtectedGlobal QaE QaK Qa1 Qaf QaV Qbp Qar Qca QaP Qbz Qci Qao.
Import Qash.
Import QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qaq Qjz.
Import QSr Qh5 QX0 Qayp Qbf.
Import Qatl Qata.
Import Qatb QPf.
Import QTj.
Import ffi.
Import QBa QbV QvX.
Import Qrd QwK QU Qbp QaC.
Import QH6 Qun Qek QfD.
Import Qs4 QcZ.
Import Qa7 QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc QHG Qmo.
Import QJ5 QAA QwQ QeO QaK.
Import Qq1.
Import Qbl.

Import Qbw QbU.
Import QrV QcR QDt Qok.
Import QkO.
Import Qmn QLG.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.
Import QY.
Import QG QjD QoE Qai Qah Qce Qcl QJ Qaf QT QN Qaj QbK Qau Qap Qeh QaQ QaE Qaa Qac.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qaw Qu9 Qdd Qc6 QhJ QhG QhL QdX Qam QZ Qak QQ QbF Qbq QQ8 Qab QbB QaF QaJ.
Import Qb1 Qm3 QhH QaV Qs9 Qag QeG Qav QKw QcW QbZ.
Import QmS Qv5 Qd1 Qbr Qbe Qcv QaN Qao Qbv.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf QdH Qj4 Qmc QaH Qeo QaoX.
Import QkG QdW QR8 QiU.
Import Qt3 QeJ Qku Qcy Qcf Qb8 QcY.
Import Qji Qk7 QbE Qbj Qa5 QDb Qa1 Qca Qay.
Import QTj QeX Qxg Qbh.
Import QaA Qbn Qck Qfy QYX QbC Qb5 Qpb Qgf Qhk.
Import alignment.
Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qbg QAM QBJ QdN QiP QBD Qe0 Qcd.



Import QXl Qar3.
Import QAg Qas9 Qasu QUB QasS Qhk QKZ Q8p.


Import Q71 Qaaf.

Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.
Import Qac Qag.
Import QFh QjR.
Import QzG QaM Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.
Import Qgf.
Import QV8.
Import QaQ QaH Qay Qbp Qca Qcf QNK QiU QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 QbE Qsr Qoq Qkl.
Import Qaw6.
Import QaaR QawP Qm4 Qaf Qaa QbZ.
Import Qaxr Qaxs QTa Qy8 Qgx Qbu.
Import QaxZ Qax0 Qaw5 QoB QyH.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau Qcj Qaw QjL.
Import Qku Qayx.
Import QawQ QiD QHo.
Import Qayr.
Import Qay5 QaE.
Import Qpb QazI QayM Qup QiH Qox Qcy QiT QaC.
Import QazJ.

Import QEZ Qatl Qatb.
Import words alignment.
Import Ast HostMemory.
Import Qauo Qau Qan Qaj Qvz QbN Qe4 Qaa QdY QoD Qbo.

Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU QZ QY.
Import Qda QfJ Qf4 Qhg QiA Qzl Qdk.
Import Qds QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.

Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qas.
Import Base.
Import panSem.

Import QawK QKX QdY.
Import QPq Qdc QiO Qmv QhV.
Import QVq.


Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 QbO.
Import Qaj QcS Qef QbI QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5.
Import Qhc Qha Qhb QfP.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej.
Import Qfd.
Import Qe3 QeB Qeb Qfy QaD.
Import Qbx QcV Qdk.
Import QFq.
Import QCt.

Import QcP.


Import QCS QbV Qpd QCe Qbv.
Import QBo QOY QPP QeE QcD QbC Qb1 QaE.
Import QarE QbW QR4 Qe0.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Qfu.
Import Qsz.


Import Qat.

Import QaB QU QQ Qn5 Qab QJ Qac.
Import QlY.
Import Qfp Qhy QbT.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.

Import Qmy.
Import QM5.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import Qaz QW9 Qwh QrT.
Import QKg.

Import QNr.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import QAu.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import Qag Qcv QaP QaL QbL QaF QZ QgV Qfw QdF Qc7 QaJ.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import Qak QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf Qbo QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import QN QT Qae Qad Qbd Qzq Qse Qfk Qam.
Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QGp Q3m Q16 QeY QdK.
Import Qth.
Import Qaf QG Qau QQ QaxN Qbv.
Import QJ QaM QaC Qat Qac QU.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.
Import option.

Import Qa2 ProtectedGlobal QdH QaQ Qag QaH.
Import Qww QaxP QNg.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9 QG.


Import QfE Qf9 Qrv Qbt.
Import QbU.
Import QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qad QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QQt QMF QeJ QZq.
Import QsS QeX QnQ QCq QaR Qbo.
Import Qae QbL Qiu QBF.
Import Qd9 Qon.
Import QRW QhS Qxp QjM Qaa Qkp.

Import Qa0 QXb QZL QZY.
Import Qah Qaaw QFU Qav6 QE6 Qx9 Qdi.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QY Qfc QdE Qre Qcl QaQ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw Qac QaB Qav Qam.
Import QmC QaK Qer Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU Qeg QhF Qpl QbQ QdN QaE QQ.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import QTx Qb8 Qbv.
Import Qzr QcO QeJ Qfq.

Import Qt3 QMF QK1.
Import QkY QpN QG0 QD7 Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QpK.



Import QoZ.


Import QhD Qf2.

Import QXi Qkw QO4.


Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QXC QXk Qdd ProtectedGlobal.


Import QkO QZo QLG.
Import Qhz Qb1 Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QLw QSA QKd QfB.
Import QaiR QXO QxN.
Import QbP QdK Qhp QhU.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import QDE Qaf4 QaiS.

Import Q1k QbS.
Import Qck QaD Qge Qab Qbn QfY Qie.
Import Qbf Qcq QcV Qa4.
Import Qe0.
Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import QSr Qow Qa1 QaS.
Import QqM QCq QBm.
Import Qpb.
Import QmP Qov.
Import Qjz.
Import QiP QgB Qa2 QbA QbF.
Import Qmh Qgg Qr1 QR8 Qag.
Import Qaer QhH QfF QwQ Qel QdW QaV Q61 QmS Qah QlK Qce.
Import QsS Qbo.
Import Qarc QatN QbK.
Import Q6O.
Import QME QaR.
Import QuL Qfi QmE Qgn.
Import QgV QfZ QmG Qbd QaY Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 Q1v QOA QcQ.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QL4 QjA QnQ QeX QX0 Qf7 QwF.
Import QU QaX Qat QhI Qav QbD QdQ Qdr QcE Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.


Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import QaA Qbb QY Qjc QKh Qg6 QaI Qa9 Qac QbW QbI QaG Qaq Qar QaO Qad Qbm QaT QeE Qcd.
Import Qap0 QOm Qvr QbL Qe4 QeR Qhk.
Import Qamn Qcf.
Import QgZ Qrd QB3.

Import Qaj QG QiU QUS Qdu Qm7 QtS QayQ Qbq.
Import Qa7 Qan Qai QbG Qaw.
Import QyH Qav5.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Import QN QkZ QJ Qa8 Qbl.

Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qi7 Qank Qm4 Q4u Qp1 Qke QbZ.
Import QbE QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c Qeg QiH QGO QGs QdN.
Import Qayr QNK Qsr Qgf QayM Qoq Qup.
Open Scope N_scope.
Import Qpb.
Local Opaque Yi guestAst evaluate dispatcher.

 



 



 



Import Qfq QyH.
 
Lemma YeK {F}(s:state 64 F)ev rec:
Yaw s ev rec ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n rec.
Proof.
intros((_ & _ & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Gap & _) & (b & c & top' & _ & _ & T' & Below & _) & _).
rewrite T in T';injection T' as <-.
exists top;split;[exact T|lia].
Qed.

 
Theorem Yk6d input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_selfbalance)h ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
Yd0 h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(w2n target+20<=w2n bs \/(w2n Yy<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->YdQ en bs tx target) ->
evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytv,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(YsC h mid h root stack ev rec tail l bs tx msg fence first Ytv 2 _ eq_refl Ms N Live Fee);destruct o;exact Good || contradiction. }
pose proof(YsC h mid h root stack ev rec tail l bs tx msg fence first Ytv 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(Yqa Ytv h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YP _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yj mid ev 112=Word cm).
{ unfold Yj;rewrite(Y7h h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid cm 32=Word target).
{ unfold Yj;rewrite(Y7h h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHw]balance_tail)in *.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHw])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(YazK mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHw](Yh guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Yjw mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Yi0 mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Key:YdQ en bs tx target).
{ destruct TK as[Lo|[(Hi & Fit)|Gen]].
- exact(YaIo en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(YfL en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp & Kb).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya4 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as <- <-.
refine(Yi0 fin _ h root stack ev rec tail l bs tx msg fence first N _ _);[reflexivity|].
apply(YsC last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 o eq_refl(YP _ _ _ _ Body Mm)N
(Yi0 z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yhw(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.

 






 
End QkW.

Module Qaxt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.

Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbb Qcq Qbn Qbf QaG Qaq Qar QaO Qad Qbm QaT Qae.
Import SourceSemantics Parameters.
Import Qcp QcA Qah Qau Qan Qaj Qdw QaN QawK QfE QQ Qcs Qai Qaf Qao QJ Qcm QKX QaG QN QdY QG Qad QfS Qjx QfN Qae QfW.
Import Qaq.
Import SourceSemantics.
Import QPq Qcp Qjk Qcs Qdc QiO Qmv QhV.
Import QVq.
Import Qcq.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo QaB QT QU Qau Qan Qaj Qvz QQ Qab QbN QfY Qac Qag QJ Qe4 Qgh Qaa Qbf QaG QN QdY QoD QG Qad Qbo Qae Qam.
Import asm.
Import Qay QaH Qpu Qgb Qak Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qaa Qaw QcK Qgn Qaj QgB QiX QbF QnL QG QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qah ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import QBo QOY QPP QeE QcD QbC Qb1 QaE.
Import QarE QbW QR4 Qe0 Qa9.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Qfu.
Import Qsz.


Import Qbb QY QZ QaI Qat Qar Qad QaT Qcd.
Import QPs.
Import QaB QT QU QQ Qn5 Qab QJ Qac QN QaO Qae.
Import QlY.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import Qag Qcv QaP QaL QbL QaF QZ QgV Qfw QdF Qc7 QaJ.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import Qak QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf Qbo QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import QN QT Qae Qad Qbd Qzq Qse Qfk Qam.
Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QGp Q3m Q16 QeY QdK.
Import Qth.
Import Qaf QG Qau QQ QaxN Qbv.
Import QJ QaM QaC Qat Qac QU.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.
Import option.

Import Qa2 ProtectedGlobal QdH QaQ Qag QaH.
Import Qww QaxP QNg.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9 QG Qaj Qau.


Import QfE Qf9 Qrv Qbt.
Import QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QdQ Qdr Qat QfX Qgn QaP.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL.
Import Qad QabU Qae Qfi QkN QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qa7 QZ QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Q9C.
Import Q9D.
Import Q3h QXo Q6O.
Import QhU.



Import Qit Qiy QaQ.
Import QjF QcP.


Import QgR Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.

Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr.
Import Qjp.

Import Qjg.
Import Qd6 QyW QVD.
Import QUN QGC Qpu QN4 QHe.

Import Qma.
Import Qahd QQY.
Import QQ4 Qjt Q8F QGr QjE QoK.




Import Qbo.




Import QHg QHm QGN QJx Qpl QIS QlM.



Import QXb QZL QZY.
Import Qaaw Qav6.
Import QSr.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt.

Import Qab4.
Import QiZ.
Import QakF Qahi QBF QbL Qiu QabM Qaje Q95 QgM QlG Qkp.
Import QRW.
Import Qaco QsS.
Import Qamt Qaot Qafx QWz Qv6.

Import QagM QFK Qae0 Qaim Qqs QZq.


Import Qnv Qh1 Qkb Qxp QhF QhS.
Import QCD.
Import Qajf.

Import Qm4 Ql3.
Import Qaou Qjn QanE.
Import QoH QBE.
Import QajH Q06 QdS.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk Qm3 Qb1.
Import QFU.
Import QLO QAj.
Import QHv.
Import Qk7 Qc6 Qa5.
Import QFV QNL.
Import QMD QyP QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF Qel.


Import Qkv QjA Qaq.
Import QbE Qai.

Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG.
Import Qsl QzG Qj3 Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import Qay QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr.
Import Qyh QRg.

Import Qor.
Import Qadj QZS QaR QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QSC QBw QcL.
Import QoT QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import QO9.
Import QoB QRm.
Import Qaky.
Import Qjz QqM QBm QCq QDE Qad Q61 QnQ Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import QMG Qmh QWo.
Import QhH.
Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QyZ QoL QiX QgB Qj4 Qq7 QaL QAB Qi6.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Qa0 MessageFields.

Import QbZ QaN QxF.
Import Qf7 Qku Qakk QOF.

Import QK1 Qxo QTi QwF Qyr QTg QOA Qds QaI QaS Qae.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QkZ QeJ.

Import Qxg.
Import QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qpp QtS Qaab QG2 Qln Qci QjN.
Import Qxq Qbu.
Import QagX Q4k QQu QcE QaB Qbl Qbg.


Import Qs8.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QEy QML.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import QM0 Qox QiT Qh8 Qac.

Import QaV.
Import Qah QpY QbU Qkc.
Import Q7B Qok Qbp QaK.
Import QahA.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import QiV.
Import QbV QoZ QjL.
Import QKb.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QY Qfc QdE Qre Qcl QaQ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw Qac QaB Qav Qam.
Import QmC QaK Qer Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU Qeg QhF Qpl QbQ QdN QaE QQ.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import QhH Qel QTx Qb8 Qbv.
Import Qzr QcO QeX QaR QeJ QbS Qfq.
Import QBm Qjz QqM QDE.
Import Qt3 QMF QnQ Qf7 QK1.
Import QkY QpN QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qfb.

Import QiG.
Import QoZ.

Import Qhz.
Import QhP Qaw QhD QhI QaP Qf2.

Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QvX.
Import QwK.
Import QH6 Qun Qek QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import QHd QGL QgS.
Import Qjp.
Import Qcc QHG.
Import QJ5 QAA.
Import Qq1.



Import QrV QcR QDt Qok.
Import QZo.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QKd QfB.
Import QaiR QXO QxN.
Import QbP Qhp.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS.

Import Q1k.
Import Qge Qie.


Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP Qov.


Import Qmh Qr1.
Import Qaer QfF QwQ QlK.
Import QsS Qbo.
Import Qarc QatN.
Import Q6O.
Import QME.
Import QuL Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QmM.

Import QwX QanN QkX.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QwF.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Qf4 Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo Qgr.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QeQ.
Import QT1 QTT QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qli.
Import QabY QOY QfJ QVn.
Import QYV QR4.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import QdS QHe QGC Qbc.
Import Qafd.
Import Qauj QauR Qauk QRT QasH.
Import Q2A QauE.
Import QsG QpG Qjf Qgw QV7.
Import QaxX QawN Q4t QpA QavI Qj6.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QTx QCW.
Import QuN Qnz QaR QbS QGu.
Import QsU Qvn QiM Qdj Qih.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr Qh5 QX0 Qayp.
Import Qata.
Import QPf.

Import QkO.
Import Qmn QLG.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.

Import QjD QoE Qce Qcl Qeh.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qu9 Qdd Qc6 QhJ QhG QhL QdX QQ8.
Import Qm3 QhH QaV Qs9 QKw.
Import QmS Qv5 Qd1 Qbr.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf QdH Qmc Qeo QaoX.
Import QkG QdW QR8.
Import Qt3 QeJ Qb8 QcY.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX QbC.
Import QEH QM5 QaW QfV Qfh QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QbB Qfj Qam Qa0 Qag QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ.
Import QbO Qab QcS Qef QdR Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qdo Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qaz Qfd Qe3 Qb4 QeB Qeb.
Import Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qbn Qfv QdV QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN QgW Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA Qbf QW9 QUA Qwh QrT QfY.
Import QTw QNr QRr QN1 Q5d Q4c Q5n Q5t Q5N.
Import Qpu Qgb Qhz QcZ Qbh Qvf QzR Qmj.
Import Qid QaY Qn9 Qqs Ql4.
Import Qj3 QnL Qri Qcv QAe Qkw QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QoL.
Import Qj4 Qbg QAM QBJ QiP QBD Qe0 QD4.
Import Qzh QEV Qgg QFn QeG Qma QFg Qwg.
Import QzG Qlo QFh QjR.

Import QXl Qar3.
Import QAg Qas9 Qasu QasS QKZ Q8p.


Import Q71 Qaaf.

Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV.
Import QCS Qahc Qbe.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD QbQ.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.
Import QaQ Qca QaK Qa1 Qet.
Import Qqe Qa5 Qbj Qaw4 Qkl.
Import Qaw6.
Import QaaR QawP Qaf Qaa.
Import Qaxr Qaxs QTa Qy8 Qgx.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau Qcj QjL.
Import Qku Qayx.
Import QawQ.

Import Qay5 QaE.
Import QazI Qox Qcy QiT.
Import QazJ.

Import QEZ Qatl Qatb.
Import QU QaX Qat QhI Qav QbD QdQ Qdr QcE Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.


Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import QaA Qbb QY Qjc QKh Qg6 QaI Qa9 Qac QbW QbI QaG Qaq Qar QaO Qad Qbm QaT QeE Qcd.
Import Qap0 QOm Qvr QbL Qe4 QeR Qhk.
Import Qamn Qcf.
Import QgZ Qrd QB3.

Import Qaj QG QiU QUS Qdu Qm7 QtS QayQ Qbq.
Import Qa7 Qan Qai QbG Qaw.
Import Qav5.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Import QN QkZ QJ Qa8 Qbl.

Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qi7 Qank Qm4 Q4u Qp1 Qke QbZ.
Import QbE QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c Qeg QiH QGO QGs QdN.
Import Qayr QNK Qsr Qgf QayM Qoq Qup.
Import Qpb.
Import Qfq QyH.
Open Scope N_scope.
Import QxQ Ql2 QOR QkW.
Local Opaque Yi guestAst evaluate.

 
Theorem Yg5o {F}(en z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first owner row r hp key value ret:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->mapped en ->
List.In row(owner_rows owner) ->Yj en(owner_record owner bs tx msg)(record_offset row)=Word(Yv r) ->
YaM en hp r ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
Ya en(strlit "t")(Yv r) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx & (owns & Rt & Res) & Ox)RM Men Member Field Row Hp Al Lim Sup T K V Run.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yp6 en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(YaCO en z bs pl rows n bo arr tx log builder msg fence first O owner row r hp key value ret RO BsR TxR MsgR Member Field Row Hp Al Lim Sup Men T K V Run)
as(stop & target & Hs & Span & _ & _ & _ & ROz & KeepO).
pose proof(YJ9 en z hp r key value ret(proj1 Row)Hp Lim Men T K V Run)as HighL.
change(w2n Yy)with scratchStart in HighL.
destruct(Yoy en z hp ret Men Hp Al Lim Run)as(Gl & _).
pose proof Lx as(Sx & Px & _).
destruct(YeK en ev rec Sx)as(sp & Sp & SpLo & SpRec).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;apply HighL;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YA b len a ->memory z a=memory en a)
by(intros b len a Ob _ Cw;exact(KeepO b len a(or_introl Ob)Cw)).
pose proof Px as(Act & Tl & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YG p /\w2n sp<=w2n r0 /\YAO en p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(Yev en ev rec Act))).
- destruct(Ylf _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(Yev en p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yj en p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(YPz en ev rec tail Px)as(hp0 & Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;apply Gl;cbn[frame_keys Ywm List.map List.In]in Ik|-*;tauto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
split.
- apply(YcF9 en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists stop;split;[exact Hs|unfold Yo in Hp,H1;rewrite Hp in H1;injection H1 as <-;lia].
+ intros a A;destruct(YxU en ev rec hp0 a(Yev en ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
* destruct(YIC en ev rec hp0 a(Yev en ev rec Act)Fe Hp0 A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists O;split;[exact ROz|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:Yj en p 136=panSem.Word tab)by(unfold Yj in *;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YAS en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob & Mb);exact(conj(or_introl Ob)Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite Yq by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.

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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1 QfY.
Import Qaz Qhk QKZ QZy QrT QeR QayL.
Import QaoA Qgr.

 



Import Qnr.
 



Import QPs Q0n.
 
Theorem YfhN {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr ret:
nested_frames root stack((ev,rec)::tail) ->YG ev ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yv r) ->Yj s msg 152=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yas r=20 ->
w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->YbS s bs tx ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\Yak t bs pl rows n bo arr tx log builder msg fence first /\YbS t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(Ien:rj_inv o ev rec tail l bs tx msg fence first en)by exact(Yi0 s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix).
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YIV tab(array_order(table_arrays_at r))(YcT(table_arrays_at r))addr hp(Yas r))by(right;rewrite Bytes;exact(conj Hi Fit)).
pose proof(Yg5o en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
N Ien RMen Men(or_introl eq_refl)S152(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup eq_refl eq_refl eq_refl SetCall)as Ifin.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YbO5 en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
RMen(or_introl eq_refl)S152(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)
as(stop & target & _ & _ & _ & _ & _ & RMfin & _).
pose proof(YcFn en fin bs pl rows n bo arr tx log builder msg fence first(Yv r)addr(n2w 1)rv RMen
(YdD s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Yi0 fin t o root stack ev rec tail l bs tx msg fence first N FrT Ifin)|split].
- exact(Ycd fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(YdD fin t _ _ FrT Ifn).
Qed.

 
Theorem Yhnl {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr c ret:
nested_frames root stack((ev,rec)::tail) ->YG ev ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yv r) ->Yj s msg 152=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yas r=20 ->
w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->YbS s bs tx ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\Yak t bs pl rows n bo arr tx log builder msg fence first /\YbS t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
enough(G:rj_inv o ev rec tail l bs tx msg fence first u /\Yak u bs pl rows n bo arr tx log builder msg fence first /\YbS u bs tx).
{ destruct G as(G1 & G2 & G3);split;[exact(Yi0 u t o root stack ev rec tail l bs tx msg fence first N EndFrame G1)|split];
[exact(Ycd u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(YdD u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(YfhN en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr
(Yi0 s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152
(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(YdD s en _ _ eq_refl Idx)WCall)as(I1 & I2 & I3).
split;[exact(Yi0 fin u o root stack ev rec tail l bs tx msg fence first N Inner I1)|split];
[exact(Ycd fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(YdD fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(conj Ix(conj RM Idx)).
Qed.
End Qaxt.

Module QjY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.

Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbb Qcq Qbn Qbf QaG Qaq Qar QaO Qad Qbm QaT Qae.
Import SourceSemantics Parameters.
Import Qcp QcA Qah Qau Qan Qaj Qdw QaN QawK QfE QQ Qcs Qai Qaf Qao QJ Qcm QKX QaG QN QdY QG Qad QfS Qjx QfN Qae QfW.
Import Qaq.
Import SourceSemantics.
Import QPq Qcp Qjk Qcs Qdc QiO Qmv QhV.
Import QVq.
Import Qcq.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo QaB QT QU Qau Qan Qaj Qvz QQ Qab QbN QfY Qac Qag QJ Qe4 Qgh Qaa Qbf QaG QN QdY QoD QG Qad Qbo Qae Qam.
Import asm.
Import Qay QaH Qpu Qgb Qak Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qaa Qaw QcK Qgn Qaj QgB QiX QbF QnL QG QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qah ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import QBo QOY QPP QeE QcD QbC Qb1 QaE.
Import QarE QbW QR4 Qe0 Qa9.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Qfu.
Import Qsz.


Import Qbb QY QZ QaI Qat Qar Qad QaT Qcd.
Import QPs.
Import QaB QT QU QQ Qn5 Qab QJ Qac QN QaO Qae.
Import QlY.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import Qag Qcv QaP QaL QbL QaF QZ QgV Qfw QdF Qc7 QaJ.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import Qak QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf Qbo QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import QN QT Qae Qad Qbd Qzq Qse Qfk Qam.
Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QGp Q3m Q16 QeY QdK.
Import Qth.
Import Qaf QG Qau QQ QaxN Qbv.
Import QJ QaM QaC Qat Qac QU.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.
Import option.

Import Qa2 ProtectedGlobal QdH QaQ Qag QaH.
Import Qww QaxP QNg.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9 QG Qaj Qau.


Import QfE Qf9 Qrv Qbt.
Import QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QdQ Qdr Qat QfX Qgn QaP.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL.
Import Qad QabU Qae Qfi QkN QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qa7 QZ QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Q9C.
Import Q9D.
Import Q3h QXo Q6O.
Import QhU.



Import Qit Qiy QaQ.
Import QjF QcP.


Import QgR Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.

Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr.
Import Qjp.

Import Qjg.
Import Qd6 QyW QVD.
Import QUN QGC Qpu QN4 QHe.

Import Qma.
Import Qahd QQY.
Import QQ4 Qjt Q8F QGr QjE QoK.




Import Qbo.




Import QHg QHm QGN QJx Qpl QIS QlM.



Import QXb QZL QZY.
Import Qaaw Qav6.
Import QSr.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt.

Import Qab4.
Import QiZ.
Import QakF Qahi QBF QbL Qiu QabM Qaje Q95 QgM QlG Qkp.
Import QRW.
Import Qaco QsS.
Import Qamt Qaot Qafx QWz Qv6.

Import QagM QFK Qae0 Qaim Qqs QZq.


Import Qnv Qh1 Qkb Qxp QhF QhS.
Import QCD.
Import Qajf.

Import Qm4 Ql3.
Import Qaou Qjn QanE.
Import QoH QBE.
Import QajH Q06 QdS.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk Qm3 Qb1.
Import QFU.
Import QLO QAj.
Import QHv.
Import Qk7 Qc6 Qa5.
Import QFV QNL.
Import QMD QyP QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF Qel.


Import Qkv QjA Qaq.
Import QbE Qai.

Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG.
Import Qsl QzG Qj3 Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import Qay QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr.
Import Qyh QRg.

Import Qor.
Import Qadj QZS QaR QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QSC QBw QcL.
Import QoT QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import QO9.
Import QoB QRm.
Import Qaky.
Import Qjz QqM QBm QCq QDE Qad Q61 QnQ Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import QMG Qmh QWo.
Import QhH.
Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QyZ QoL QiX QgB Qj4 Qq7 QaL QAB Qi6.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Qa0 MessageFields.

Import QbZ QaN QxF.
Import Qf7 Qku Qakk QOF.

Import QK1 Qxo QTi QwF Qyr QTg QOA Qds QaI QaS Qae.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QkZ QeJ.

Import Qxg.
Import QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qpp QtS Qaab QG2 Qln Qci QjN.
Import Qxq Qbu.
Import QagX Q4k QQu QcE QaB Qbl Qbg.


Import Qs8.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QEy QML.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import QM0 Qox QiT Qh8 Qac.

Import QaV.
Import Qah QpY QbU Qkc.
Import Q7B Qok Qbp QaK.
Import QahA.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import QiV.
Import QbV QoZ QjL.
Import QKb.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QY Qfc QdE Qre Qcl QaQ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw Qac QaB Qav Qam.
Import QmC QaK Qer Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU Qeg QhF Qpl QbQ QdN QaE QQ.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import QhH Qel QTx Qb8 Qbv.
Import Qzr QcO QeX QaR QeJ QbS Qfq.
Import QBm Qjz QqM QDE.
Import Qt3 QMF QnQ Qf7 QK1.
Import QkY QpN QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qfb.

Import QiG.
Import QoZ.

Import Qhz.
Import QhP Qaw QhD QhI QaP Qf2.

Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QvX.
Import QwK.
Import QH6 Qun Qek QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import QHd QGL QgS.
Import Qjp.
Import Qcc QHG.
Import QJ5 QAA.
Import Qq1.



Import QrV QcR QDt Qok.
Import QZo.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QKd QfB.
Import QaiR QXO QxN.
Import QbP Qhp.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS.

Import Q1k.
Import Qge Qie.


Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP Qov.


Import Qmh Qr1.
Import Qaer QfF QwQ QlK.
Import QsS Qbo.
Import Qarc QatN.
Import Q6O.
Import QME.
Import QuL Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QmM.

Import QwX QanN QkX.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QwF.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Qf4 Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QeQ.
Import QT1 QTT QnD.
Import Qfu.
Import Qoi QUQ QTH QUH Qli.
Import QabY QfJ QVn.
Import QYV QR4.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import QdS QHe QGC Qbc.
Import Qafd.
Import Qauj QauR Qauk QRT QasH.
Import Q2A QauE.
Import QsG QpG Qjf Qgw QV7.
Import QaxX QawN Q4t QpA QavI.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QTx QCW.
Import QuN Qnz QaR QbS QGu.
Import QsU Qvn QiM Qdj Qih.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr Qh5 QX0 Qayp.
Import Qata.
Import QPf.

Import QkO.
Import Qmn QLG.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.

Import QjD QoE Qce Qcl Qeh.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qu9 Qdd Qc6 QhJ QhG QhL QdX QQ8.
Import Qm3 QhH QaV Qs9 QKw.
Import QmS Qv5 Qd1 Qbr.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf QdH Qmc Qeo QaoX.
Import QkG QdW QR8.
Import Qt3 QeJ Qb8 QcY.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QEH QM5 QaW QfV Qfh QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QbB Qfj Qam Qa0 Qag QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ.
Import QbO Qab QcS Qef QdR Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qdo Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qfd Qe3 Qb4 QeB Qeb.
Import Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qbn Qfv QdV QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA Qbf QW9 QUA Qwh.
Import QTw QRr Q5d Q4c Q5n Q5t Q5N.
Import Qpu Qgb Qhz QcZ Qbh Qvf QzR Qmj.
Import Qid QaY Qn9 Qqs Ql4.
Import Qj3 QnL Qri Qcv QAe Qkw QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qa2 QoL.
Import Qj4 Qbg QAM QBJ QiP QBD Qe0 QD4.
Import Qzh QEV Qgg QFn QeG Qma QFg Qwg.
Import QzG Qlo QFh QjR.

Import QXl Qar3.
Import QAg Qas9 Qasu QasS Q8p.


Import Q71 Qaaf.

Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV.
Import QCS Qahc Qbe.
Import Qagg.

Import QGP QEI.
Import QgR Q1s Qbd.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.
Import QaQ Qca QaK Qa1.
Import Qqe Qa5 Qbj Qaw4 Qkl.
Import Qaw6.
Import QaaR QawP Qaf Qaa.
Import Qaxr Qaxs QTa Qy8 Qgx.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau QjL.
Import Qku Qayx.
Import QawQ.

Import Qay5.
Import QazI Qox Qcy QiT.
Import QazJ.

Import Qatl Qatb.
Import QU QaX Qat QhI Qav QbD QdQ Qdr QcE Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.


Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import Qbb QY Qjc QKh Qg6 Qa9 Qac QbW QbI QaG Qad Qbm QaT Qcd.
Import Qap0 QOm Qvr QbL Qe4.
Import Qamn.
Import QgZ Qrd QB3.

Import Qaj QG QiU QUS Qdu QayQ Qbq.
Import Qa7 Qan Qai QbG Qaw.
Import Qav5.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Import QN QkZ QJ Qa8 Qbl.

Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qi7 Qank Q4u Qke QbZ.
Import QbE QBE QoH QQl.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c QiH QGO QGs QdN.
Import Qayr QNK Qsr QayM Qoq Qup.
Import Qpb.
Import Qfq.
Import QxQ Ql2 QOR.
Import QBo QOY QPP QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QaB Qgh QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1 QfY.
Import Qaz Qhk QKZ QZy QrT QeR QayL.
Import QaoA Qgr.
Import Qnr.
Import QPs Q0n.
Import Qaxt QkW Qp1 QEZ.
Import QSV Qgf QWY Qeg Qm4 QQy Qrq QnA QgW Qcj Qbs Qcw QeV Qj6 QtS Qm7 QhY QiY Qh1 QxX QyH Qcf.


Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition YjM:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "c")].
Definition YxC:prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local(strlit "c")].
Definition YCA:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_balance)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_balance_shape:Yh guestFn_op_balance=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq YjM(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]YCA))))).
Proof. reflexivity. Qed.



 
Lemma YhH {F} root(start s t:state 64 F)key sh f es q r:
reached root start(DecCall key sh f es q)s ->evaluate(DecCall key sh f es q,s)=(r,t) ->Yaf r ->
exists b ls rt r0 z,QJ.entry_call s f es b ls rt /\reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(r0,z) /\Yaf r0 /\
((exists val,r0=Some(panSem.Return val) /\reached root start q(set_var key val(set_locals(locals s)z)) /\
exists last,evaluate(q,set_var key val(set_locals(locals s)z))=(r,last) /\Yl t=Yl last) \/
(exists tag ex,r0=Some(Exception tag ex) /\r=r0 /\Yl t=Yl z)).
Proof.
intros Site E Fl;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f es b ls rt)by(exists vs;auto).
assert(In:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact Site|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]).
destruct(evaluate(b,_))as[[res|]z]eqn:Call;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
exists b,ls,rt,(Some(panSem.Return v)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Logic.I|left]]]].
exists v;split;[reflexivity|split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|]].
destruct(evaluate(q,_))as[r1 last]eqn:Tail;injection E as <- <-;exists last;split;reflexivity.
- injection E as <- <-.
exists b,ls,rt,(Some(Exception tag ex)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Fl|right]]]].
exists tag,ex;split;[reflexivity|split;reflexivity].
Qed.

Lemma Ykt {F} root(start s t:state 64 F)p q r:
reached root start(Seq p q)s ->evaluate(Seq p q,s)=(r,t) ->
(exists o,evaluate(p,s)=(Some o,t) /\r=Some o) \/(exists u,evaluate(p,s)=(None,u) /\reached root start q u /\evaluate(q,u)=(r,t)).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:P in E.
- left;injection E as <- <-;exists o;split;[exact P|reflexivity].
- right;exists u;split;[exact P|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ P)]|exact E]].
Qed.

Lemma standalone_no_return {F}(s t:state 64 F)f es v:evaluate(panLang.Call(Some(None,None))f es,s)=(Some(panSem.Return v),t) ->False.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;
repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
Qed.

 
Definition Yb6 {F}(o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=
nested_frames root stack((ev,rec)::tail) /\rj_inv o ev rec tail l bs tx msg fence first x /\
Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\Yee x bs pl rows n bo arr tx log builder msg fence first.

Lemma Ybsi {F}(s z:state 64 F)k v:Ya(set_var k(ValWord v)(set_locals(locals s)z))k v.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k))as[_|Ne];[reflexivity|congruence]. Qed.
Lemma YaVQ {F}(s z:state 64 F)k k' v w:k<>k' ->Ya s k' w ->Ya(set_var k v(set_locals(locals s)z))k' w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k'))as[E|_];[congruence|tauto]. Qed.

Lemma YebL {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
rj_inv o ev rec tail l bs tx msg fence first t \/
exists u last,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YhH body start s t key sh _[]q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:YcE(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(YaKc body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(YjI body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;exact(Yi0 z t o root stack ev rec tail l bs tx msg fence first N Ft Iz)].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|exact(conj Tail Ft)]]].
exact(conj N(conj(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YcH9 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
Ya u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(YmM 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(Ybhc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(Yi0 s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YbeX(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|split;[exact(Ybsi s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]].
exact(conj N(conj(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Y2J {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N & Ix & LF & LH);split;[exact N|split;[exact(YSt o x y root stack ev rec tail l bs tx msg fence first N E D B Ix)|split]].
- exact(Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma YfT {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
Yl y=Yl x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply Y2J;[unfold Yx;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.

Lemma YebG {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
rj_inv o ev rec tail l bs tx msg fence first t \/
exists u last w,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y2J o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;exact(proj1(proj2(YfT o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YbaZ _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
assert(Mu:mapped u).
{ assert(Bind:Yw5 s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YP6 _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YfT o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[reflexivity|exact(conj Tail Ft)]]]].
Qed.

 
Lemma Ycf2 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\Yak t bs pl rows n bo arr tx log builder msg fence first /\
YbS t bs tx /\locals t=locals s.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yhnl en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr
(Yi0 s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(YdD s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
split;[exact(Yi0 z t o root stack ev rec tail l bs tx msg fence first N Ft I1)|split;[exact(Ycd z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(YdD z t _ _ Ft I3)|exact Loc]]].
Qed.

Lemma YSX {F}(s t:state 64 F)o:mapped s ->evaluate(YxC,s)=(Some o,t) ->Yaf(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free Yeu YxC=true)by(vm_compute;reflexivity).
exact(Yjh(YxC,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

 
Theorem YhvB input ctxt s0 k fb T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq YjM(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
reached QG.entry_call start fb h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YebL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(Yi0 l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(YcH9 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(Yi0 l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(YebG _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(Yi0 l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Ch:Yd9(effect_function YcE 2)YjM=true /\
keeps_local(strlit "addr")YjM=true /\keeps_local(strlit "c")YjM=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YsC u3 l3 h root stack ev rec tail l bs tx msg fence first YjM 2 _ Cc M3 N I3 E Lf). }
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first YjM 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa YjM u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN YjM u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(YjM,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(YjM,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(Ycf2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yi0 last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(YsC u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(Yi0 z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

Definition hash_tail:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_extcodehash)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_extcodehash_shape:Yh guestFn_op_extcodehash=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq YjM(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]hash_tail))))).
Proof. reflexivity. Qed.
Example account_tails_checked:Yd9(effect_function YcE 3)YCA=true /\Yd9(effect_function YcE 3)hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem YcPX input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_extcodehash)h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_op_extcodehash,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start.
exact(YhvB input ctxt s0 k _ hash_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodehash_shape(proj2 account_tails_checked)).
Qed.

 
Theorem YcIe input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_balance)h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_op_balance,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite op_balance_shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YebL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(Yi0 l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(YcH9 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(Yi0 l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(YebG _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(Yi0 l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Ch:Yd9(effect_function YcE 2)YjM=true /\Yd9(effect_function YcE 3)YCA=true /\
keeps_local(strlit "addr")YjM=true /\keeps_local(strlit "c")YjM=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ct & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YsC u3 l3 h root stack ev rec tail l bs tx msg fence first YjM 2 _ Cc M3 N I3 E Lf). }
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first YjM 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa YjM u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN YjM u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(YjM,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(YjM,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(Ycf2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yi0 last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(YsC u6 last h root stack ev rec tail l bs tx msg fence first YCA 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(Yi0 z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

 



 



 



 
End QjY.

Module QLW.
Import Qag.
Import QaE.
Import QaV.
Import Qbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaK Qap QQ Qcf.
Import QJ.
Open Scope N_scope.
Import Qay QaH QeO QaK.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qakg.
Import Qkf QbGk QQy QUY.
Import panLang.
Import Qam QhH Qel QeN QiY Qh1 QB3 Qj6.
Import ListNotations.

Definition YKO(ev a:word 64):=
a<>(ev+n2w 16)%w /\w2n a+8<=w2n ev+240.

Lemma YZU {F}(s:state 64 F)ev f args cost p ls rt r z:
Yrh f=Some cost ->mapped s ->YG ev ->YD s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
globals z=globals s /\forall a,YKO ev a ->memory z a=memory s a.
Proof.
intros Price M Fr Ev Entry Run Flow;pose proof Entry as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock s))in *.
unfold Yrh in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QB3.YEh Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
+ destruct(YBw en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp rv Ev Read Run)as(G & _ & W).
split;[exact G|intros a(Ne & _);exact(W a Ne)].
+ pose proof(YNo en z tag ex(proj1 M)Run)as Eq.
split;[exact(f_equal snd Eq)|intros a _;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst;exfalso;rewrite(proj1 M)in Look.
exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr en z ev v(proj1 M)Ev ltac:(lia)Run)as(G & W).
split;[exact G|intros a(_ & Lo);apply W;now left].
Qed.

Import QcO QacE Qac3 QuN QBE Qb8 Qjf QbQ Qac.
Lemma YclI {F}(s z:state 64 F)(op:word 8)r:
YtJ s op ->mapped s ->
evaluate(dispatcher,YaY s(w2w op))=(r,z) ->Yaf r ->
Yl z=Yl s.
Proof.
intros[(Pop & Zero)|(Byte & owner & message & flag & Static)]M Run Good.
- exact(YdRf(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YdaK(w2n op)(YaY s(w2w op))z owner message flag r Byte eq_refl(proj1 M)Static Run Good)).
Qed.

Lemma YaqZ {F}(s t:state 64 F)ev rec(op:word 8):
YtJ s op ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Yz,s)=(None,t) ->Ydo s t ev rec.
Proof.
intros Early Fetch M Fr Gap L Call;apply(Y3o s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;pose proof(YclI s z op r Early M Run Good)as Eq.
split;[exact(Yei s z ev rec(f_equal(@Yx F)Eq)L)|].
intros a _;now rewrite(f_equal(@memory 64 F)Eq:memory z=memory s).
Qed.

Lemma YfSo {F}(s t:state 64 F)ev rec(op:word 8):
YtJ s op ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->
evaluate(Yz,s)=(None,t) ->Yab t ev.
Proof.
intros Early Fetch M Fr Gap L Buf Call.
refine(proj2(YaiS s t ev rec _ Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;exact(YL1 s z ev rec(YclI s z op r Early M Run Good)(conj(proj1 L)Buf)).
Qed.

Theorem YaKY {F}(s t:state 64 F)ev rec(op:word 8):
(YtJ s op \/Ytl s op) ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Ya0 s ev rec ->evaluate(Yz,s)=(None,t) ->
(forall key,List.In key Qakg.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,YKO ev a ->Yen ev rec a ->memory t a=memory s a.
Proof.
intros Case Fetch M Fr Gap St Call.
set(en:=YaY s(w2w op))in *.
set(Q:=fun x:state 64 F=>YOH s x ev rec /\globals x=globals s /\
forall a,YKO ev a ->memory x a=memory s a).
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
destruct Case as[Early|(e & Active & Short)].
{ pose proof(YclI s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal(@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal(@memory 64 F)Eq).
split;[apply(Yaps s s z ev rec(f_equal(@Yx F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold YD in Active;rewrite(proj1 St)in Active;injection Active as <-.
refine(Yby6 ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl)))Run Good).
- intros x y E(C & G & W);split;[exact(Yaps s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y(C & G & W)Entry Body End;split.
+ exact(YbKQ s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ destruct(YZU x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K & Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(_ & G & Keep).
split;[intros key _;change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G|intros a A _;exact(Keep a A)].
- destruct(Act z _ Run eq_refl)as(((Ev & Cur & Empty & _) & _) & G & Keep).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v Qakg.rollback_counter_keys ltac:(vm_compute;reflexivity)
Mz Empty Ev Cur Fr Gap Arg Body)as(K & Keep2).
split.
+ intros key I;rewrite(f_equal(@globals 64 _)End:globals t=globals u),(K key I).
change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G.
+ intros a A Hand;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact(Keep a A).
Qed.
End QLW.

Module QCE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qh9 Qd6 QeL Qa2 QOZ QuV Qp7 Qap QaD Qbr QQ Qbp Qer Qcf Qaf QJ Qac Qag QaS5 QN QBl Qad Qbo.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.

Lemma Yli0 {F} stmt(s t:state 64 F)fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaU r ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Static M Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H. }
refine(YtX stmt s P Transport _(Yoq stmt s P Transport YcE _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
- intros site f args Checked Here x p ls rt o z At P0(vs & _ & L & _)Call End;pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f(YAd f Checked))as K.
exact(eq_trans(Ybw key 7 f K vs p ls rt L(set_locals ls(dec_clock x))z o C Call)P0).
Qed.

Lemma Yv0 {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->table_heap_frame x y hp stop ->
(forall key,List.In key rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybs y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & State) & Fl)Frame Keys Before After.
assert(R0:YqY x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior)
by(exists rn,L;exact State).
destruct(Yb9z x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R0 Frame
(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl))) (Keys _(or_intror(or_intror(or_introl eq_refl))))Before After)
as(ry & Ly & N & Cap & Dir & Hist & Ry & Oy & _).
destruct State as(_ & _ & _ & _ & R & _ & E & Cv).
destruct Frame as[H Pt Al Span Bs Ts Dom Byt Keep].
destruct(Ydju x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(_ & Ey).
exists prior;split;[exists ry;exact(conj N(conj Cap(conj Dir(conj Hist(conj Ry(conj Oy(conj Ey Cv)))))))|exact Fl].
Qed.

Lemma YcK {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl y=Yl x ->
Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybs y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After Fr Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)Fr).
refine(Yv0 x y hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact(f_equal(@memaddrs 64 _)Fr)|exact(f_equal(@be 64 _)Fr)|].
intros a End;exact(f_equal(fun z=>memory z a)Fr).
- intros;now rewrite G.
Qed.

Lemma Yahz {F} stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
Ya0 s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Static M Fr St Run Flow Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
destruct(Ysx stmt s t ev rec fuel r Static M Fr St Run Flow)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Yv0 s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _
(Yli0 stmt s t fuel r Static M Run Flow)Before After).
constructor;[exact H|unfold Yo;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End QCE.

Module QPb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QLW QCE Qp7 QZ Qap QaE QaD QaV QQ QQy Qd9 QJ Qac QN Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Definition Yk5 {F}(s t:state 64 F):=
globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.

Lemma YaaV {F}(s t u:state 64 F):
Yl u=Yl t ->Yk5 s t ->Yk5 s u.
Proof.
intros Eq(G & D & B & W).
split;[exact(eq_trans(f_equal(@globals 64 _)Eq)G)|].
split;[exact(eq_trans(f_equal(@memaddrs 64 _)Eq)D)|].
split;[exact(eq_trans(f_equal(@be 64 _)Eq)B)|].
intros a I;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(W a I)).
Qed.

Lemma YW9 {F}(s:state 64 F)ev f args cost p ls rt r z:
Yrh f=Some cost ->mapped s ->YG ev ->YD s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
Yk5 s z.
Proof.
intros Price M Fr Ev Entry Run Flow.
destruct(YZU s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj G(conj D(conj B _))).
destruct Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
intros a Hi;apply W;split;[|lia].
intro E;subst a;rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YdPP {F}(s:state 64 F)f args p ls rt r z:
arithmetic_reader 5 f=true ->mapped s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
Yk5 s z.
Proof.
intros Ar M Entry Run.
destruct(YAp s z _ _ p ls rt _ Ar(proj1 M)Entry Run)as(Mz & Gz).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj Gz(conj D(conj B _)));intros a _;now rewrite Mz.
Qed.

Lemma Yx7 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yk5 s t ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After(G & D & B & W)Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
- intros;now rewrite G.
Qed.
End QPb.

Module Q2a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QLW QY QZ Qap Qbp QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.


Definition meter_cells {F}(s t:state 64 F)ev:=
forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj s ev i.

Lemma YcsH {F}(s t:state 64 F)ev:
YG ev ->(forall a,YKO ev a ->memory t a=memory s a) ->meter_cells s t ev.
Proof.
intros Fr W i I;apply W.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.
End Q2a.

Module QYm.
Import QPb.
Import asm.
Import QaB.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaAl Qank Qi7 QkW QbS Qp1 Qke QaV Qap Qeg Qm4 QdN Qgf Qhk Qa6 Qan QaW Qaj Qab QY QaE QyH.
Local Opaque evaluate guestAst Yi.

Import QjY Qiq Qf9 Qax QcL Qaw Q7S QaXR QaoA Qpd Qnr Qbs Qac Qad.
Import extra.
Import QSV QQy QhY Qd6 QZq QxX Qrq QHj Qam QiY QB3 Qbe Qgf.

Import QbQ Qbca Qet Qd9 Qj6 QWY Qh1.
Import Q2a QLW.
Lemma YaiL {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\Yk5 s t) /\(Yab s ev ->Yab t ev) \/
exists u last v,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\Yk5 s u) /\(Yab s ev ->Yab u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YhH body start s t key sh _[]q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:YcE(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(YaKc body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(YjI body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YW9 s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(YcsH s z ev Fr);exact(proj2(YZU s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{
destruct Entry as(vs & A & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)YEh Look)as Eb;subst bd.
pose proof(YNo(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
split;[|split;[split;[intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YaaV s z t Ft Heap)]|]].
2:{ exact(Yej s t ev(eq_trans(f_equal(@Yx _)Ft)Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(YfT o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y2J o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj(YaXs s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YauC {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\Yk5 s t) /\(Yab s ev ->Yab t ev) \/
exists u last w,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\Yk5 s u) /\(Yab s ev ->Yab u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y2J o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YdPP s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(YfT o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YaaV s z t Ft Heap)]|]]].
2:{ destruct(YAp s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz & Gz).
apply(Yej s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YbaZ _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(YAp s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz & Gz).
assert(Buf:Yab s ev ->Yab u ev).
{ apply(Yej s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:Yw5 s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YP6 _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YfT o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YdiH {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\Yk5 s t) /\(Yab s ev ->Yab t ev) \/
exists u last w,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\Yk5 s u) /\(Yab s ev ->Yab u ev) /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y2J o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YdPP s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(YfT o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YaaV s z t Ft Heap)]|]]].
2:{ destruct(YAp s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz & Gz).
apply(Yej s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in *.
destruct(YAp s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz & Gz).
assert(Buf:Yab s ev ->Yab u ev).
{ apply(Yej s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:Yw5 s u key f es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YP6 _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(YfT o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YaFw {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\Yk5 s u) /\(Yab s ev ->Yab u ev) /\Ya u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YW9 s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(YcsH s z ev Fr);exact(proj2(YZU s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(YmM 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(Ybhc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(Yi0 s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YbeX(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(YaXs s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(Ybsi s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End QYm.

Module Qasz.
Import asm.
Import QaB.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaAl Qank Qi7 QkW QbS Qp1 Qke QaV Qap Qeg Qm4 QdN Qgf Qhk Qa6 Qan QaW Qaj Qab QY QaE QyH.
Local Opaque evaluate guestAst Yi.

Import QjY Qiq Qf9 Qax QcL Qaw Q7S QaXR QaoA Qpd Qnr Qbs Qac Qad.
Import extra.
Definition YlJF(p:prog 64):bool:=
match p with panLang.Call _ f _=>bool_decide(f=strlit "warm_after_charge")|_=>false end.

Definition YK3(ck:mlstring):prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local ck].

Lemma YK2 {F}(s u:state 64 F)lower ck:
mapped s ->base_addr s=n2w sourceBase ->
YC QG.entry_call s lower ->
YB QG.entry_call s lower ->
reached QG.entry_call s(YK3 ck)u ->lower<=clock u ->Y7 u.
Proof.
intros M Base U P Site Time.
refine(YkX YlJF s u(YK3 ck)lower _ _ eq_refl eq_refl _ _ _ M Base U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.

Import QbQ Qby0 Qet QcVT.
Lemma Yhn3 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first addr c ret:
YG ev ->mapped s ->
YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->
Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
YfD t ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
(forall w,w2n Yy<=w2n w ->memory t w=memory s w) /\(Yab s ev ->Yab t ev) /\Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Setup Ix Hi Fit Addr Cw Run.
set(P:=fun x:state 64 F=>YfD x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
(forall w,w2n Yy<=w2n w ->memory x w=memory s w) /\(Yab s ev ->Yab x ev) /\Yee x bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,Yl y=Yl x ->P x ->P y).
{ intros x y Eq(A & High & Buf & B).
pose proof(f_equal(@Yx _)Eq)as G;pose proof(f_equal(@memaddrs 64 _)Eq)as D;pose proof(f_equal(@be 64 _)Eq)as E.
exact(conj(Ynw x y ev rec ev bs pl rows n bo arr tx log builder msg fence first G D E A)
(conj(fun w L=>eq_trans(f_equal(fun z=>memory z w)Eq)(High w L))(conj(fun b=>Yej x y ev G(Buf b))(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first B G D E)))). }
change(evaluate(panLang.Seq(panLang.If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(panLang.If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(Move u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Move s en eq_refl(conj Setup(conj(fun _ _=>eq_refl)(conj(fun b=>b)Ix))))as(Live & _ & Buf & Ready & Order).
assert(S:YbzR en ev).
{ right;right;exists addr;split;[reflexivity|].
destruct Ready as((hp & _ & _ & _ & Hp & _) & _);exists hp;split;[exact Hp|right;auto]. }
apply(Move fin u Inner).
split;[exact(YbSk en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(Yhng en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(fun b=>Yd4r en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall(Buf b))|].
split;[exact(proj1(Yd4s en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Ready(or_introl(conj Hi Fit))eq_refl S WCall))|].
exact(YfhK en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Order eq_refl S WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(conj Setup(conj(fun _ _=>eq_refl)(conj(fun b=>b)Ix))).
Qed.

Import Qbf QeR QnA QfY Qcd QcK Qaxt Qar.
Lemma YNL {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
Y7 s ->mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YK3 ck,s)=(None,t) ->
locals t=locals s /\Y7 t /\(forall i,i<280 ->Yj t ev i=Yj s ev i) /\(Yab s ev ->Yab t ev) /\exists aa ak,Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
assert(Setup:YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(YeK s ev rec(proj1(proj1 Ix)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
rewrite T in Top;injection Top as <-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(Yhnl en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr
(Yi0 s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(YdD s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
split;[exact Loc|].
pose proof(Yi0 z t o root stack ev rec tail l bs tx msg fence first N Ft I1)as Jt.
pose proof(Ynw s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(Yhn3 en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se
(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz & High & Buf & Hz).
split;[exact(proj1(Ynw z t ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;lia. }
split;[intros b0;exact(Yej z t ev(f_equal(@Yx _)Ft)(Buf b0))|].
destruct Sz as(_ & _ & St & _ & aa & ak & Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(Yix z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz
(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End Qasz.

Module QaBE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.

Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbb Qcq Qbn Qbf QaG Qaq Qar QaO Qad Qbm QaT Qae.
Import SourceSemantics Parameters.
Import Qcp QcA Qah Qau Qan Qaj Qdw QaN QawK QfE QQ Qcs Qai Qaf Qao QJ Qcm QKX QaG QN QdY QG Qad QfS Qjx QfN Qae QfW.
Import Qaq.
Import SourceSemantics.
Import QPq Qcp Qjk Qcs Qdc QiO Qmv QhV.
Import QVq.
Import Qcq.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo QaB QT QU Qau Qan Qaj Qvz QQ Qab QbN QfY Qac Qag QJ Qe4 Qgh Qaa Qbf QaG QN QdY QoD QG Qad Qbo Qae Qam.
Import asm.
Import Qay QaH Qpu Qgb Qak Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qaa Qaw QcK Qgn Qaj QgB QiX QbF QnL QG QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qah ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import QBo QOY QPP QeE QcD QbC Qb1 QaE.
Import QarE QbW QR4 Qe0 Qa9.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Qfu.
Import Qsz.


Import Qbb QY QZ QaI Qat Qar Qad QaT Qcd.
Import QPs.
Import QaB QT QU QQ Qn5 Qab QJ Qac QN QaO Qae.
Import QlY.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import Qag Qcv QaP QaL QbL QaF QZ QgV Qfw QdF Qc7 QaJ.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import Qak QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf Qbo QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import QN QT Qae Qad Qbd Qzq Qse Qfk Qam.
Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QGp Q3m Q16 QeY QdK.
Import Qth.
Import Qaf QG Qau QQ QaxN Qbv.
Import QJ QaM QaC Qat Qac QU.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.
Import option.

Import Qa2 ProtectedGlobal QdH QaQ Qag QaH.
Import Qww QaxP QNg.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9 QG Qaj Qau.


Import QfE Qf9 Qrv Qbt.
Import QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QdQ Qdr Qat QfX Qgn QaP.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL.
Import Qad QabU Qae Qfi QkN QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qa7 QZ QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Q9C.
Import Q9D.
Import Q3h QXo Q6O.
Import QhU.



Import Qit Qiy QaQ.
Import QjF QcP.


Import QgR Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.

Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr.
Import Qjp.

Import Qjg.
Import Qd6 QyW QVD.
Import QUN QGC Qpu QN4 QHe.

Import Qma.
Import Qahd QQY.
Import QQ4 Qjt Q8F QGr QjE QoK.




Import Qbo.




Import QHg QHm QGN QJx Qpl QIS QlM.



Import QXb QZL QZY.
Import Qaaw Qav6.
Import QSr.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt.

Import Qab4.
Import QiZ.
Import QakF Qahi QBF QbL Qiu QabM Qaje Q95 QgM QlG Qkp.
Import QRW.
Import Qaco QsS.
Import Qamt Qaot Qafx QWz Qv6.

Import QagM QFK Qae0 Qaim Qqs QZq.


Import Qnv Qh1 Qkb Qxp QhF QhS.
Import QCD.
Import Qajf.

Import Qm4 Ql3.
Import Qaou Qjn QanE.
Import QoH QBE.
Import QajH Q06 QdS.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk Qm3 Qb1.
Import QFU.
Import QLO QAj.
Import QHv.
Import Qk7 Qc6 Qa5.
Import QFV QNL.
Import QMD QyP QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF Qel.


Import Qkv QjA Qaq.
Import QbE Qai.

Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG.
Import Qsl QzG Qj3 Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import Qay QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr.
Import Qyh QRg.

Import Qor.
Import Qadj QZS QaR QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QSC QBw QcL.
Import QoT QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import QO9.
Import QoB QRm.
Import Qaky.
Import Qjz QqM QBm QCq QDE Qad Q61 QnQ Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import QMG Qmh QWo.
Import QhH.
Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QyZ QoL QiX QgB Qj4 Qq7 QaL QAB Qi6.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Qa0 MessageFields.

Import QbZ QaN QxF.
Import Qf7 Qku Qakk QOF.

Import QK1 Qxo QTi QwF Qyr QTg QOA Qds QaI QaS Qae.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QkZ QeJ.

Import Qxg.
Import QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qpp QtS Qaab QG2 Qln Qci QjN.
Import Qxq Qbu.
Import QagX Q4k QQu QcE QaB Qbl Qbg.


Import Qs8.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QEy QML.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import QM0 Qox QiT Qh8 Qac.

Import QaV.
Import Qah QpY QbU Qkc.
Import Q7B Qok Qbp QaK.
Import QahA.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import QiV.
Import QbV QoZ QjL.
Import QKb.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QY Qfc QdE Qre Qcl QaQ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw Qac QaB Qav Qam.
Import QmC QaK Qer Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU Qeg QhF Qpl QbQ QdN QaE QQ.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import QhH Qel QTx Qb8 Qbv.
Import Qzr QcO QeX QaR QeJ QbS Qfq.
Import QBm Qjz QqM QDE.
Import Qt3 QMF QnQ Qf7 QK1.
Import QkY QpN QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qfb.

Import QiG.
Import QoZ.

Import Qhz.
Import QhP Qaw QhD QhI QaP Qf2.

Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QvX.
Import QwK.
Import QH6 Qun Qek QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import QHd QGL QgS.
Import Qjp.
Import Qcc QHG.
Import QJ5 QAA.
Import Qq1.



Import QrV QcR QDt Qok.
Import QZo.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QKd QfB.
Import QaiR QXO QxN.
Import QbP Qhp.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS.

Import Q1k.
Import Qge Qie.


Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP Qov.


Import Qmh Qr1.
Import Qaer QfF QwQ QlK.
Import QsS Qbo.
Import Qarc QatN.
Import Q6O.
Import QME.
Import QuL Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QmM.

Import QwX QanN QkX.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QwF.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Qf4 Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QeQ.
Import QT1 QTT QnD.
Import Qfu.
Import Qoi QUQ QTH QUH Qli.
Import QabY QfJ QVn.
Import QYV QR4.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import QdS QHe QGC Qbc.
Import Qafd.
Import Qauj QauR Qauk QRT QasH.
Import Q2A QauE.
Import QsG QpG Qjf Qgw QV7.
Import QaxX QawN Q4t QpA QavI Qj6.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QTx QCW.
Import QuN Qnz QaR QbS QGu.
Import QsU Qvn QiM Qdj Qih.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr Qh5 QX0 Qayp.
Import Qata.
Import QPf.

Import QkO.
Import Qmn QLG.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.

Import QjD QoE Qce Qcl Qeh.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qu9 Qdd Qc6 QhJ QhG QhL QdX QQ8.
Import Qm3 QhH QaV Qs9 QKw.
Import QmS Qv5 Qd1 Qbr.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf QdH Qmc Qeo QaoX.
Import QkG QdW QR8.
Import Qt3 QeJ Qb8 QcY.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QEH QM5 QaW QfV Qfh QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QbB Qfj Qam Qa0 Qag QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ.
Import QbO Qab QcS Qef QdR Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qdo Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qfd Qe3 Qb4 QeB Qeb.
Import Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qbn Qfv QdV QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN QgW Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QW9 QUA Qwh.
Import QTw QRr Q5d Q4c Q5n Q5t Q5N.
Import Qpu Qgb Qhz QcZ Qbh Qvf QzR Qmj.
Import Qid QaY Qn9 Qqs Ql4.
Import Qj3 QnL Qri Qcv QAe Qkw QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qa2 QoL.
Import Qj4 Qbg QAM QBJ QiP QBD Qe0 QD4.
Import Qzh QEV Qgg QFn QeG Qma QFg Qwg.
Import QzG Qlo QFh QjR.

Import QXl Qar3.
Import QAg Qas9 Qasu QasS Q8p.


Import Q71 Qaaf.

Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV.
Import QCS Qahc Qbe.
Import Qagg.

Import QGP QEI.
Import QgR Q1s Qbd.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.
Import QaQ Qca QaK Qa1.
Import Qqe Qa5 Qbj Qaw4 Qkl.
Import Qaw6.
Import QaaR QawP Qaf Qaa.
Import Qaxr Qaxs QTa Qy8 Qgx.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau Qcj QjL.
Import Qku Qayx.
Import QawQ.

Import Qay5.
Import QazI Qox Qcy QiT.
Import QazJ.

Import QEZ Qatl Qatb.
Import QU QaX Qat QhI Qav QbD QdQ Qdr QcE Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.


Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import Qbb QY Qjc QKh Qg6 Qa9 Qac QbW QbI Qad Qbm QaT Qcd.
Import Qap0 QOm Qvr QbL Qe4.
Import Qamn Qcf.
Import QgZ Qrd QB3.

Import Qaj QG QiU QUS Qdu Qm7 QtS QayQ Qbq.
Import Qa7 Qan Qai QbG Qaw.
Import Qav5.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Import QN QkZ QJ Qa8 Qbl.

Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qi7 Qank Qm4 Q4u Qp1 Qke QbZ.
Import QbE QBE QoH QQl.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c Qeg QiH QGO QGs QdN.
Import Qayr QNK Qsr Qgf QayM Qoq Qup.
Import Qpb.
Import Qfq QyH.
Import QxQ Ql2 QOR QkW.
Import QBo QOY QPP QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1.
Import Qaz Qhk QKZ QZy QeR QayL.
Import QaoA Qgr.
Import Qnr.
Import QPs Q0n.
Import Qbf Q39 QfY QacX QaG.
Import QrT QaDl.

Open Scope N_scope.
Import Qaxt Q39.
Local Opaque Yi guestAst evaluate.

 
Lemma YaI1 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop):
let buf:=YE bs in
YZ s bs tx msg fence first owns ->owns buf 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
YZ t bs tx msg fence first owns.
Proof.
intros buf(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Key Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(Yki s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len Key Seg);unfold YS in Away;apply W;lia.
Qed.

 
Theorem YkSC {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:
let buf:=YE bs in
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
rj_inv o ev rec tail l bs tx msg fence first t /\Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf N(Lx & (owns & Rt & Res) & Ox)RM Lo End Gl D B W.
split;[|exact(Yatw s t bs pl rows n bo arr tx log builder msg fence first RM Lo End Gl D B W)].
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & BsFit & TxFit & Fence & MsgFit & First & _).
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt RM).
assert(Key:O buf 64)by(right;left;apply active_key_region).
pose proof(YaI1 s t bs tx msg fence first O RO Key Lo End Gl D B W)as ROt.
assert(Above:forall a,w2n msg+176<=w2n a ->memory t a=memory s a)by(intros a A;apply W;right;lia).
pose proof Lx as(Sx & Px & _).
destruct(YeK s ev rec Sx)as(sp & Sp & SpLo & SpRec).
assert(HpLim:w2n hp<=scratchStart)by(change scratchStart with(w2n Yy);exact Lim).
assert(High:forall a,w2n sp<=w2n a ->memory t a=memory s a)by(intros a A;apply Above;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YA b len a ->memory t a=memory s a)
by(intros b len a _ Mb(Cw & _);apply Above;lia).
pose proof Px as(Act & Tl & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YG p /\w2n sp<=w2n r0 /\YAO s p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(Yev s ev rec Act))).
- destruct(Ylf _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(Yev s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yj s p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(YPz s ev rec tail Px)as(hp0 & Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(YcF9 s t root stack ev rec tail l sp N D Gk);[|exact SpRec|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists h1;split;[unfold Yo in *;now rewrite Gl|lia].
+ intros a A;destruct(YxU s ev rec hp0 a(Yev s ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
* destruct(YIC s ev rec hp0 a(Yev s ev rec Act)Fe Hp0 A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists O;split;[exact ROt|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory t(p+n2w 136)%w=memory s(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:Yj s p 136=panSem.Word tab)by(unfold Yj in *;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YAS s t p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob & Mb);exact(conj(or_introl Ob)Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite Yq by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


Import QYO QaDl.
Local Opaque Yi guestAst evaluate.

 
Theorem YkSF {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first row name key item hp:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
Yaj s tx(record_offset row)(Yv item) ->Yo s hp ->YaM s hp item ->
YIV(Yv item)(array_order(table_arrays_at item))(YcT(table_arrays_at item))key hp(Yas item) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
pose proof(Yg5o en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret
N(Yi0 s en o root stack ev rec tail l bs tx msg fence first N Entry Ix)(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)
Me Member Field(YhL s en hp item Entry Row)Pe Al Limit Rel T Key V Body)as Ifin.
exact(Yi0 fin t o root stack ev rec tail l bs tx msg fence first N Exit Ifin).
Qed.

 
Theorem YkSD {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
mapped s ->Ya s(strlit "k")buf ->evaluate(YdR 40 "k",s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables(hp & item & Ptr & Slot & Row & Size & Older)M Key Run.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
exact(YkSF s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8)"k" buf item hp
N Ix Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run).
Qed.

 
Theorem YkSE {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first ret:
let buf:=YE bs in
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros buf N Ix Tables Cache Lo Floor M Buf Run.
set(R:=fun u:state 64 F=>Yak u bs pl rows n bo arr tx log builder msg fence first).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YSt o s t root stack ev rec tail l bs tx msg fence first N Data D B Ix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Re:R en)by exact(YPP s en _ _ _ _ _ _ _ _ _ _ _ _ Tables Before De Be).
pose proof(YSt o s en root stack ev rec tail l bs tx msg fence first N Before De Be Ix)as Ie.
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
assert(Rentry:R entry)by(eapply(Ycd en entry);[reflexivity|exact Re]).
destruct(YkSC entry z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first N
(Yi0 en entry o root stack ev rec tail l bs tx msg fence first N eq_refl Ie)Rentry Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Iz & Rz).
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Ru:R u)by(eapply(Ycd z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YkSD u mid o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first buf N
(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Ru Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YSt o mid t root stack ev rec tail l bs tx msg fence first N All D B Imid).
Qed.
End QaBE.

Module Qa4g.
Import Qbn Q9b QaA Qaq.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm Qcs Qcp Qjk.
Import QgJ.
Import QcP.
Import QKX QbyZ.
Import QaO4.
Import QM5 QaA.
Import QDX Qrx Qip.
Import QfN QfW QabI Qaq.
Import QKO.
Import QarH QatV.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import QeR Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qbm2 Q5d Q4c.
Import Base.
Import QPq Qcp QT Qah QaU Qba Qjk Qbk Qcs Qdc Qaf QJ QiO QN QG Qmv QhV.
Import QVq.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qauo Qau Qan Qaj Qvz QbN Qe4 Qaa QdY QoD Qbo.

Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU QZ QY.
Import Qda QfJ Qf4 Qhg QiA Qzl Qdk.
Import Qds QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.

Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qas.
Import panSem.
Import Qbf Qar QaO QaT.
Import Qcp QcA Qah Qau Qan Qaj Qdw QaN QawK QfE QQ Qcs Qai Qaf Qao QJ Qcm QKX QN QdY QG Qad QfS Qjx QfN Qae QfW.
Import Qcq Qbb.
Import Qbn QbI Qaz.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import asm.
Import Qay QaH Qpu Qgb Qak Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qaa Qaw QcK Qgn Qaj QgB QiX QbF QnL QG QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN Qcj QiP QBD Qah ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP QeE QcD QbC Qb1 QaE.
Import Qcq QarE QbW QR4 Qe0 Qa9 Qa4.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Ql2 Qfu Qfp.
Import Qsz.
Import Qwh.

Import Qbb QY QZ QaI Qat Qaq Qar Qad QaT Qcd.
Import QPs.
Import QdV QaB Qcp QT QU QNr QRr Qg6 QQ Qn5 QKg Qab QfY Qip QJ Qac QN QaO QTw Qae.
Import QlY.
Import QaA Qgr Qbm.
Import Qrx.
Import Qas8.
Import Qavs Qbf QgW QaG QsA QbA Qap.
Import QKh Qarm.
Import Qmy Qar4 QarG.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import Qag Qcv QaP QaL QbL QaF QZ QgV Qfw QdF Qc7 QaJ.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import Qak QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QKO QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf Qbo QfY Qg6 QRr QTw.

Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import QN QT Qae Qad Qbd Qzq Qse Qfk Qam.
Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QGp Q3m Q16 QeY QdK.
Import Qth.
Import Qaf QG Qau QQ QaxN Qbv.
Import QJ QaM QaC Qat Qac QU.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.
Import option.

Import Qa2 ProtectedGlobal QdH QaQ Qag QaH.
Import Qww QaxP QNg.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9 QG Qaj Qau.


Import QfE Qf9 Qrv Qbt.
Import QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QdQ Qdr Qat QfX Qgn QaP.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL.
Import Qad QabU Qae Qfi QkN QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qa7 QZ QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Q9C.
Import Q9D.
Import Q3h QXo Q6O.
Import QhU.



Import Qit Qiy QaQ.
Import QjF QcP.


Import QgR Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.

Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr.
Import Qjp.

Import Qjg.
Import Qd6 QyW QVD.
Import QUN QGC Qpu QN4 QHe.

Import Qma.
Import Qahd QQY.
Import QQ4 Qjt Q8F QGr QjE QoK.




Import Qbo.




Import QHg QHm QGN QJx Qpl QIS QlM.



Import QXb QZL QZY.
Import Qaaw Qav6.
Import QSr.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt.

Import Qab4.
Import QiZ.
Import QakF Qahi QBF QbL Qiu QabM Qaje Q95 QgM QlG Qkp.
Import QRW.
Import Qaco QsS.
Import Qamt Qaot Qafx QWz Qv6.

Import QagM QFK Qae0 Qaim Qqs QZq.


Import Qnv Qh1 Qkb Qxp QhF QhS.
Import QCD.
Import Qajf.

Import Qm4 Ql3.
Import Qaou Qjn QanE.
Import QoH QBE.
Import QajH Q06 QdS.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk Qm3 Qb1.
Import QFU.
Import QLO QAj.
Import QHv.
Import Qk7 Qc6 Qa5.
Import QFV QNL.
Import QMD QyP QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF Qel.


Import Qkv QjA Qaq.
Import QbE Qai.

Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG.
Import Qsl QzG Qj3 Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import Qay QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr.
Import Qyh QRg.

Import Qor.
Import Qadj QZS QaR QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QSC QBw QcL.
Import QoT QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import QO9.
Import QoB QRm.
Import Qaky.
Import Qjz QqM QBm QCq QDE Qad Q61 QnQ Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import QMG Qmh QWo.
Import QhH.
Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QyZ QoL QiX QgB Qj4 Qq7 QaL QAB Qi6.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Qa0 MessageFields.

Import QbZ QaN QxF.
Import Qf7 Qku Qakk QOF.

Import QK1 Qxo QTi QwF Qyr QTg QOA Qds QaI QaS Qae.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QkZ QeJ.

Import Qxg.
Import QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qpp QtS Qaab QG2 Qln Qci QjN.
Import Qxq Qbu.
Import QagX Q4k QQu QcE QaB Qbl Qbg.


Import Qs8.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QEy QML.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import QM0 Qox QiT Qh8 Qac.

Import QaV.
Import Qah QpY QbU Qkc.
Import Q7B Qok Qbp QaK.
Import QahA.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import QiV.
Import QbV QoZ QjL.
Import QKb.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QY Qfc QdE Qre Qcl QaQ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw Qac QaB Qav Qam.
Import QmC QaK Qer Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU Qeg QhF Qpl QbQ QdN QaE QQ.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import QhH Qel QTx Qb8 Qbv.
Import Qzr QcO QeX QaR QeJ QbS Qfq.
Import QBm Qjz QqM QDE.
Import Qt3 QMF QnQ Qf7 QK1.
Import QkY QpN QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qfb.

Import QiG.
Import QoZ.

Import Qhz.
Import QhP Qaw QhD QhI QaP Qf2.

Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QbV QvX.
Import Qeq Qrd QwK Qca.
Import QH6 Qun Qek QfD.
Import Qs4 QcZ.
Import Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QiV.
Import ProtectedGlobal Qdu QHd QGL QgS.
Import Qjp QjL.
Import Qcc QHG.
Import QJ5 QAA QaK.
Import Qs9 Qq1.
Import QaQ Qcl Qeh Qbl Qaf QG.
Import Qaj Qam.
Import Qbw QbU Qbv Qao.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Qhz Qb1 Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QLw QSA QKd QfB.
Import QaiR QXO QxN.
Import QbP QdK Qhp QhU.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import QDE Qaf4 QaiS.

Import Q1k QbS Qbq.
Import Qck QaD Qge Qab Qbn QfY Qie.
Import Qbf Qcq QcV Qa4.
Import Qe0.
Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import QSr Qow Qa1 QaS.
Import QqM QCq QBm.
Import Qpb.
Import QmP Qov.
Import Qjz.
Import QiP QgB Qa2 QbA QbF.
Import Qmh Qgg Qr1 QR8 Qag QJ.
Import Qaer QhH QfF QwQ Qel QdW QaV Q61 QmS Qah QlK Qce.
Import QsS Qbo.
Import Qarc QatN QbK.
Import Q6O.
Import QME QaR.
Import Qay QaH QuL Qfi Qb6 QmE Qgn.
Import QgV QfZ QmG Qbd QaY Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 Q1v QOA QcQ.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QL4 QjA QnQ QeX QX0 Qf7 QwF.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import QaA Qbb QY Qjc QKh Qg6 QaI Qa9 Qac QbW QbI QaG Qaq Qar QaO Qad Qbm QaT QeE Qcd.
Import Qap0 QOm Qvr QbL Qe4 QeR Qhk.

Open Scope N_scope.
Import QatV Qbm2 Qa2W QMX Qi7 QbZ.

Local Opaque Yi guestAst evaluate.

 
Theorem YdVy input ctxt s0 k en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->YbS en bs tx ->YfC en tx buf ->w2n bs<=w2n buf ->w2n YF<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yak last bs pl rows n bo arr tx log builder msg fence first /\YfC last tx buf /\YbS last bs tx.
Proof.
intros D start At U P G Idx Cache Bbuf Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(indexed_witness_nibble_order input ctxt s0 k en D At)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:Yf4 en).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:Y0y en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
split.
- apply(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold Yv2;cbn[List.map List.In];tauto.
- split;[exact(YeFB en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(YaDq en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
Qed.

 
Theorem Yk3k input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R st ->YbS st bs tx ->YfC st tx buf ->w2n bs<=w2n buf ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last /\YfC last tx buf /\YbS last bs tx.
Proof.
intros D start At0 U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(YoL _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply Ycd;[exact Eq|exact Tables]|exact(conj(YiI st last _ _ Eq Cache)(YdD st last _ _ Eq Idx))].
- pose proof(Ycd st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Y5F en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YmT st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf & Bf).
pose proof(Yaqe en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y0B st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(Ya2p en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YiI st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(YdVy input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(Qaa.Yn _ _ _ _ _ _ At0 AtW)U P(Ycd fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdD fin before _ _ Next(conj Af Bf))(YiI fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply Ycd;[exact Exit|exact Rw]|exact(conj(YiI done_ last _ _ Exit Cw)(YdD done_ last _ _ Exit Iw))].
Qed.

Import QdV QKg.
 
Theorem YdVv input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account_optional)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock result ->w2n YF<=w2n bs ->
let buf:=YE bs in
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx buf ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->
Yak result bs pl rows n bo arr tx log builder msg fence first /\YfC result tx buf /\YbS result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C(A & B)Order Addr High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(YaB(YdR 8 "addr")_ ex result rv eq_refl Run1)as(after & Mark & Tail).
assert(AtA:reached QG.entry_call start(Ymp(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(Yh guestFn_get_account_optional)ex(Ymp(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:Yl mark=Yl ex)by reflexivity.
assert(Ca:YfC after tx buf).
{ exact(Y0A mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.

assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Yarr mark after bs pl rows n bo arr tx log builder msg fence first target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y0B ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra & Aa).
pose proof(Y4G mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YmT ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply Ycd;[exact Hit|exact Ra]|exact(conj(YiI after result _ _ Hit Ca)(YdD after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yarr m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y0B after m tx Fm Aa)High Fit M2 K2 Write)as(Rz & Az).
pose proof(Y0A m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y4G m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YmT after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
pose proof(Ya4 _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(Yk3k input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(Qaa.Yn _ _ _ _ _ _ At Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read TimeIn)as(Rf & Cf & Ifin).
split;[eapply Ycd;[exact Final|exact Rf]|exact(conj(YiI last result _ _ Final Cf)(YdD last result _ _ Final Ifin))].
Qed.

Import Qbo Qbf QW9 QaO4.
 
Theorem Ybfg input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->w2n YF<=w2n bs ->
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->YbS s bs tx ->
Yah bs tx ->Ya s(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\YfC t tx buf /\YbS t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr High Fit Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YfC u tx buf /\YbS u bs tx).
change(R t).
refine(YKR input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu);split;[exact(Ycd u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(YiI u v _ _ E Cu)|exact(YdD u v _ _ E Iu)]].
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yo in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(YHi u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(YaWJ u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ exact(YaDq u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach _ AddrP(Re & Ce & Ie)OptRun.
pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
exact(YdVv input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End Qa4g.

Module Qape.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPq Qcp QT Qah QaU Qba Qjk Qbk Qcs Qdc Qaf QJ QiO QN QG Qmv QhV.
Import QVq.
Import Base Classical.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.


Import QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qq8.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu.
Import Qats.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav Qam Qa0 Qag QQ.
Import Qaa QbH Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import Qblo Q6C QacC QR6 Qnz QaK Qw0 QcM.
Import Qb4.

Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=
if Yd6 p then[]else
match p with
| panLang.Seq a b|panLang.If _ a b=>preceding_calls a++preceding_calls b
| panLang.While _ b|panLang.Dec _ _ _ b=>preceding_calls b
| panLang.DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
| panLang.Call _ f _=>[f]
| _=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
| S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YbbR f)++tail)
| _,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition Yer6(p:prog 64):bool:=
match p with panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.

Local Example ext_after_initialization:
forallb(cut_entry Yd6 Yer6 before_name)(functions guestAst)=true /\
Ye0 Yd6 Yer6 before_name QG.entry_call=true /\
Ye0 Yd6 Yer6 before_name(Yh guestFn_ext_code_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions keeps_key Qah.entry_ok forallb.
Local Opaque evaluate guestAst Yi.

 
Theorem YN1 input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)s ->
reached(Yh guestFn_ext_code_of)s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ext_after_initialization as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qape.

Module QVG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.

Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbb Qcq Qbn Qbf QaG Qaq Qar QaO Qad Qbm QaT Qae.
Import SourceSemantics Parameters.
Import Qcp QcA Qah Qau Qan Qaj Qdw QaN QawK QfE QQ Qcs Qai Qaf Qao QJ Qcm QKX QaG QN QdY QG Qad QfS Qjx QfN Qae QfW.
Import Qaq.
Import SourceSemantics.
Import QPq Qcp Qjk Qcs Qdc QiO Qmv QhV.
Import QVq.
Import Qcq.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo QaB QT QU Qau Qan Qaj Qvz QQ Qab QbN QfY Qac Qag QJ Qe4 Qgh Qaa Qbf QaG QN QdY QoD QG Qad Qbo Qae Qam.
Import asm.
Import Qay QaH Qpu Qgb Qak Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qaa Qaw QcK Qgn Qaj QgB QiX QbF QnL QG QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qah ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import QBo QOY QPP QeE QcD QbC Qb1 QaE.
Import QarE QbW QR4 Qe0 Qa9.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Qfu.
Import Qsz.


Import Qbb QY QZ QaI Qat Qar Qad QaT Qcd.
Import QPs.
Import QaB QT QU QQ Qn5 Qab QJ Qac QN QaO Qae.
Import QlY.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import Qag Qcv QaP QaL QbL QaF QZ QgV Qfw QdF Qc7 QaJ.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import Qak QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf Qbo QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import QN QT Qae Qad Qbd Qzq Qse Qfk Qam.
Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QGp Q3m Q16 QeY QdK.
Import Qth.
Import Qaf QG Qau QQ QaxN Qbv.
Import QJ QaM QaC Qat Qac QU.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.
Import option.

Import Qa2 ProtectedGlobal QdH QaQ Qag QaH.
Import Qww QaxP QNg.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9 QG Qaj Qau.


Import QfE Qf9 Qrv Qbt.
Import QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QdQ Qdr Qat QfX Qgn QaP.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL.
Import Qad QabU Qae Qfi QkN QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qa7 QZ QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Q9C.
Import Q9D.
Import Q3h QXo Q6O.
Import QhU.



Import Qit Qiy QaQ.
Import QjF QcP.


Import QgR Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.

Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr.
Import Qjp.

Import Qjg.
Import Qd6 QyW QVD.
Import QUN QGC Qpu QN4 QHe.

Import Qma.
Import Qahd QQY.
Import QQ4 Qjt Q8F QGr QjE QoK.




Import Qbo.




Import QHg QHm QGN QJx Qpl QIS QlM.



Import QXb QZL QZY.
Import Qaaw Qav6.
Import QSr.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt.

Import Qab4.
Import QiZ.
Import QakF Qahi QBF QbL Qiu QabM Qaje Q95 QgM QlG Qkp.
Import QRW.
Import Qaco QsS.
Import Qamt Qaot Qafx QWz Qv6.

Import QagM QFK Qae0 Qaim Qqs QZq.


Import Qnv Qh1 Qkb Qxp QhF QhS.
Import QCD.
Import Qajf.

Import Qm4 Ql3.
Import Qaou Qjn QanE.
Import QoH QBE.
Import QajH Q06 QdS.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk Qm3 Qb1.
Import QFU.
Import QLO QAj.
Import QHv.
Import Qk7 Qc6 Qa5.
Import QFV QNL.
Import QMD QyP QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF Qel.


Import Qkv QjA Qaq.
Import QbE Qai.

Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG.
Import Qsl QzG Qj3 Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import Qay QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr.
Import Qyh QRg.

Import Qor.
Import Qadj QZS QaR QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QSC QBw QcL.
Import QoT QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import QO9.
Import QoB QRm.
Import Qaky.
Import Qjz QqM QBm QCq QDE Qad Q61 QnQ Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import QMG Qmh QWo.
Import QhH.
Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QyZ QoL QiX QgB Qj4 Qq7 QaL QAB Qi6.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Qa0 MessageFields.

Import QbZ QaN QxF.
Import Qf7 Qku Qakk QOF.

Import QK1 Qxo QTi QwF Qyr QTg QOA Qds QaI QaS Qae.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QkZ QeJ.

Import Qxg.
Import QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qpp QtS Qaab QG2 Qln Qci QjN.
Import Qxq Qbu.
Import QagX Q4k QQu QcE QaB Qbl Qbg.


Import Qs8.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QEy QML.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import QM0 Qox QiT Qh8 Qac.

Import QaV.
Import Qah QpY QbU Qkc.
Import Q7B Qok Qbp QaK.
Import QahA.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import QiV.
Import QbV QoZ QjL.
Import QKb.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QY Qfc QdE Qre Qcl QaQ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw Qac QaB Qav Qam.
Import QmC QaK Qer Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU Qeg QhF Qpl QbQ QdN QaE QQ.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import QhH Qel QTx Qb8 Qbv.
Import Qzr QcO QeX QaR QeJ QbS Qfq.
Import QBm Qjz QqM QDE.
Import Qt3 QMF QnQ Qf7 QK1.
Import QkY QpN QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qfb.

Import QiG.
Import QoZ.

Import Qhz.
Import QhP Qaw QhD QhI QaP Qf2.

Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QvX.
Import QwK.
Import QH6 Qun Qek QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import QHd QGL QgS.
Import Qjp.
Import Qcc QHG.
Import QJ5 QAA.
Import Qq1.



Import QrV QcR QDt Qok.
Import QZo.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QKd QfB.
Import QaiR QXO QxN.
Import QbP Qhp.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS.

Import Q1k.
Import Qge Qie.


Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP Qov.


Import Qmh Qr1.
Import Qaer QfF QwQ QlK.
Import QsS.
Import Qarc QatN.
Import Q6O.
Import QME.
Import QuL Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QmM.

Import QwX QanN QkX.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QwF.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Qf4 Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QeQ.
Import QT1 QTT QnD.
Import Qfu.
Import Qoi QUQ QTH QUH Qli.
Import QabY QfJ QVn.
Import QYV QR4.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import QdS QHe QGC Qbc.
Import Qafd.
Import Qauj QauR Qauk QRT QasH.
Import Q2A QauE.
Import QsG QpG Qjf Qgw QV7.
Import QaxX QawN Q4t QpA QavI.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QTx QCW.
Import QuN QaR QbS QGu.
Import QsU Qvn Qdj Qih.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr Qh5 QX0 Qayp.
Import Qata.
Import QPf.

Import QkO.
Import Qmn QLG.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.

Import QjD QoE Qce Qcl Qeh.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qu9 Qdd Qc6 QhJ QhG QhL QdX QQ8.
Import Qm3 QhH QaV Qs9 QKw.
Import QmS Qv5 Qd1 Qbr.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf QdH Qmc Qeo QaoX.
Import QkG QdW QR8.
Import Qt3 QeJ Qb8 QcY.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QEH QM5 QaW QfV Qfh QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qfz.
Import Qfj Qam Qa0 Qag QbH.
Import Qc0 Qfa QfA Qdb QeA Qbz QaZ.
Import QbO Qab QcS Qef QdR Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qc8.
Import Qfl Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QgN Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qfd Qe3 QeB Qeb.
Import Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qfv QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QUA Qwh.
Import QTw QRr Q5n Q5t Q5N.
Import Qpu Qgb Qhz QcZ Qbh Qvf QzR Qmj.
Import Qid QaY Qn9 Qqs Ql4.
Import Qj3 QnL Qri Qcv QAe Qkw QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qa2 QoL.
Import Qj4 Qbg QAM QBJ QiP QBD Qe0 QD4.
Import Qzh QEV Qgg QFn QeG Qma QFg Qwg.
Import QzG Qlo QFh QjR.

Import QXl Qar3.
Import QAg Qas9 Qasu QasS Q8p.


Import Q71 Qaaf.

Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV.
Import QCS Qahc Qbe.
Import Qagg.

Import QGP QEI.
Import QgR Q1s Qbd.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.
Import QaQ Qca Qa1.
Import Qqe Qa5 Qbj Qaw4 Qkl.
Import Qaw6.
Import QaaR QawP Qaf Qaa.
Import Qaxr Qaxs QTa Qy8 Qgx.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau QjL.
Import Qku Qayx.
Import QawQ.

Import Qay5.
Import QazI Qox Qcy QiT.
Import QazJ.

Import Qatl Qatb.
Import QU QaX Qat QhI Qav QbD QdQ Qdr QcE Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.


Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import Qbb QY Qjc QKh Qg6 Qa9 Qac QbW QbI Qad Qbm QaT Qcd.
Import Qap0 QOm Qvr QbL Qe4.
Import Qamn.
Import QgZ Qrd QB3.

Import Qaj QG QiU QUS Qdu QayQ Qbq.
Import Qa7 Qan Qai QbG Qaw.
Import Qav5.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Import QN QkZ QJ Qa8 Qbl.

Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qank Q4u Qke.
Import QbE QBE QoH QQl.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c QiH QGO QGs QdN.
Import Qayr QNK Qsr QayM Qoq Qup.
Import Qpb.
Import Qfq.
Import QxQ Ql2 QOR.
Import QBo QOY QPP QeE QaO QcD Qar QbC Qb1 QaE.
Import Qgh QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1.
Import Qaz Qhk QKZ QZy QayL.
Import QaoA Qgr.
Import Qnr.
Import QPs Q0n.
Import QkW Qp1 QEZ.
Import QSV Qgf QWY Qeg Qm4 QQy Qrq QnA QgW Qcj Qbs Qcw QeV Qj6 QtS Qm7 QhY QiY Qh1 QxX QyH Qcf.
Import QfY QacX.

Import Qaxt Q39.
Import QYO QaDl.
Import Qbn Q9b QaA Qaq.
Import QKX QaG QrT QbyZ.
Import QeR.
Import Q5d Q4c.
Import QatV Qbm2 Qa2W QMX Qi7 QbZ.
Import QdV QKg.
Import Qbo Qbf QW9 QaO4.
Import QcF QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import Qblo Q6C QacC QR6 Qnz QaK Qw0 QcM.
Import Qb4.

Import QjY QaBE Qa4g Qape.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yak7 input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
rj_inv o ev rec tail l bs tx msg fence first ef.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(Yi0 ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target)by(left;exact(conj High Fit)).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YMf input ctxt s0 k en z v1 lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)N Ien RMen Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
destruct(Ybfg input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(Yi0 z u1 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)as I1.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yi0 last1 ef o root stack ev rec tail l bs tx msg fence first N Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yi0 u1 en2 o root stack ev rec tail l bs tx msg fence first N eq_refl I1)as Ien2.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfC en2 tx(YE bs))by exact(YiI u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(YkSE en2 z2 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first v2 N Ien2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz2.
apply(Yi0 last2 last1 o root stack ev rec tail l bs tx msg fence first N Ft2).
assert(Ck:Yd9(effect_function YcE 1)(panLang.Return(panLang.Var Local(strlit "c")))=true)by(vm_compute;reflexivity).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
exact(YsC u2 last2 o root stack ev rec tail l bs tx msg fence first _ 1 _ Ck(path_mapped _ _ _ _ Mx Next2)N
(Yi0 z2 u2 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz2)Tail2 Logic.I).
Qed.

Import Qaxt QZy Qnr QaoA.
Local Opaque Yi guestAst evaluate.
 
Theorem YfhJ {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf r addr ret:
YG ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yv r) ->Yj s msg 152=Word(Yv r) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YfC t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Run.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(Yb9S en fin bs pl rows n bo arr tx log builder msg fence first buf warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yxr s en _ _ C eq_refl eq_refl eq_refl eq_refl)(or_introl eq_refl)eq_refl S152 M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
exact(YiI fin t _ _ FrT Cf).
Qed.

 
Theorem YfhQ {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf r addr c ret:
YG ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yv r) ->Yj s msg 152=Word(Yv r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->YfC t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(panLang.If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(YiI u t _ _ EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(YfhJ en fin ev bs pl rows n bo arr tx log builder msg fence first buf r addr rv Fr
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yxr s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Ev S168 S152 eq_refl WCall)as Cf.
exact(YiI fin u _ _ Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact C.
Qed.

 
Lemma YdiK {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c buf:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YfC s tx buf ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->YfC t tx buf.
Proof.
intros M(N & Ix & LF & LH)C Addr Cw E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(YfhQ en z ev bs pl rows n bo arr tx log builder msg fence first buf a(ev+n2w 240)%w c rv Fr
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yxr s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(YiI z t _ _ Ft Cz).
Qed.

 
Theorem YiGW input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
Yd9(effect_function YcE 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
Yah bs tx ->
reached QG.entry_call start fb h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YebL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(Yi0 l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(YcH9 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(Yi0 l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(YebG _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(Yi0 l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YsC u3 l3 h root stack ev rec tail l bs tx msg fence first chg 2 _ Cc M3 N I3 E Lf). }
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(Ycf2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
pose proof(YdiK u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yi0 last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YiI u5 en _ _ eq_refl Cache5)(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(YsC u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(Yi0 z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

Definition size_tail:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_extcodesize)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YBq:prog 64:=match site[nested;nested;nested](Yh guestFn_op_extcodesize)with panLang.Seq p _=>p|_=>panLang.Skip end.
Example op_extcodesize_shape:Yh guestFn_op_extcodesize=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq YBq(panLang.Seq YxC(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]size_tail))))).
Proof. reflexivity. Qed.
Example size_checks:Yd9(effect_function YcE 3)size_tail=true /\Yd9(effect_function YcE 2)YBq=true /\
keeps_local(strlit "addr")YBq=true /\keeps_local(strlit "c")YBq=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem YcPY input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yah bs tx ->
reached QG.entry_call start(Yh guestFn_op_extcodesize)h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_op_extcodesize,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Order.
destruct size_checks as(Ct & Cc & Ka & Kc).
exact(YiGW input ctxt s0 k _ YBq size_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order).
Qed.

 



 
End QVG.

Module QaIq.
Import asm.
Import QaB.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaAl Qank Qi7 QkW QbS Qp1 Qke QaV Qap Qeg Qm4 QdN Qgf Qhk Qa6 Qan QaW Qaj Qab QY QaE QyH.
Local Opaque evaluate guestAst Yi.

Import QjY Qiq Qf9 Qax QcL Qaw Q7S QaXR QaoA Qpd Qnr Qbs Qac Qad.
Import extra.
Import QbJO Q5t QVG.
Import QbQ.
Theorem Ya2A input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Y7 en ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
Y7 z /\(Yab en ev ->Yab z ev) /\exists aa ak,Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena(N & J & LF & Ix & Handles)Key Hi Fit Run.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
assert(Setup:YfD en ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
rewrite T in Top;injection Top as <-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Ix as(R & Cache & Ac & Bl).
pose proof(YaN _ _ _ _ Site)as Ck;rewrite Run in Ck.
pose proof(Yak7 input ctxt s0 k en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first target D
(Yn _ _ _ _ _ _ Sys Site)U P(N.le_trans _ _ _ Time Ck)Sponge N J R Cache(conj Ac Bl)Order Key Hi Fit Run)as Jz.
pose proof(YgaO input ctxt s0 k sys en z lower target v bs pl rows n bo arr tx log builder msg fence first D
Sys Site U P Time Sponge R Bl Ac Cache Order Key Hi Fit Run)as Iz.
destruct(Yb7I input ctxt s0 k sys en en z target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site(reached_root _ _)U P Time Sponge Ix Order Key(or_introl(conj Hi Fit))Fr Fr(N.le_refl _)Setup Handles Run)
as((Az & _ & St & _ & aa & ak & Lz) & Hz & Buf).
split;[exact Az|split;[exact Buf|]].
exists aa,ak;exact(conj N(conj Jz(conj(conj St Lz)(conj Iz Hz)))).
Qed.

Theorem YbEk input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Y7 en ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
exists aa ak,Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Hi Fit Run.
exact(proj2(proj2(Ya2A input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run))).
Qed.
End QaIq.

Module QavQ.
Import asm.
Import QaB.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaAl Qank Qi7 QkW QbS Qp1 Qke QaV Qap Qeg Qm4 QdN Qgf Qhk Qa6 Qan QaW Qaj Qab QY QaE QyH.
Local Opaque evaluate guestAst Yi.

Import QjY Qiq Qf9 Qax QcL Qaw Q7S QaXR QaoA Qpd Qnr Qbs Qac Qad.
Import extra.
Import QSV QQy QhY Qd6 QZq QxX Qrq QHj Qam QiY QB3 Qbe Qgf.

Import QYm Qasz QaAl Qm7 Qbr Qcw QeL Qer Qau QeR QbZ Qi7 Qbf.

Lemma YbCA {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
(exists a b,Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x) ->
exists a b,Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Frame(a & b & B);exists a,b;exact(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame B).
Qed.

Lemma YOQ {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
evaluate(stmt,x)=(r,y) ->YaU r ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Check M(N & J & LF & LH)Run Good.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
split;[exact N|split;[exact(YsC x y o root stack ev rec tail l bs tx msg fence first stmt fuel r Check M N J Run Good)|split]].
- exact(YrN stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr LF Run Good).
- exact(proj2(Yqa stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(conj(proj1 LF)LH)Run Good)).
Qed.

Import QaIq.
Definition Yv6(ext:bool):=if ext then strlit "ext_code_of" else strlit "get_account".
Definition Yz7(ext:bool):=Yh(if ext then guestFn_ext_code_of else guestFn_get_account).
Definition YON(ext:bool):=if ext then Comb[One;One]else One.
Theorem Yab4 input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YON ext)(Yv6 ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
(Yd9(effect_function YcE 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
exists aa ak,Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & _)|(u1 & l1 & _ & S1 & M1 & B1 & _ & _ & _ & R1 & F1)];[exists a,b;exact Done|apply(YbCA h l1 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F1)].
destruct(YcH9 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(YbCA h l2 l1 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F2).
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & _)|(u3 & l3 & c & S3 & M3 & B3 & _ & _ & Loc3 & R3 & F3)];[exists a,b;exact Done|apply(YbCA h l3 l2 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exists a,b;exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b chg 2 _ Cc M3 B3 E Lf). }
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "c")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & _ & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yv6 ext)=Some([(strlit "addr",One)],(Yz7 ext,YON ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(Yv6 ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yhw(Yv6 ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YbCA h last l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first Ft).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(Yz7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(Post:exists a1 b1,Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(YbEk input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
destruct Ben as(_ & _ & (_ & Len) & Hen).
destruct(Yaiy input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaJ _ _ _ N)as((_ & Gap & _) & _);lia)Body)as(Hz & Lz).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1 & b1 & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exists a1,b1;exact(YOQ h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct
(path_mapped _ _ _ _ Ms Next)(YfT h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)Tail Lf).
Qed.
End QavQ.

Module Qbnj.
Import asm.
Import QaB.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaAl Qank Qi7 QkW QbS Qp1 Qke QaV Qap Qeg Qm4 QdN Qgf Qhk Qa6 Qan QaW Qaj Qab QY QaE QyH.
Local Opaque evaluate guestAst Yi.

Import QjY Qiq Qf9 Qax QcL Qaw Q7S QaXR QaoA Qpd Qnr Qbs Qac Qad.
Import extra.
Import QSV QQy QhY Qd6 QZq QxX Qrq QHj Qam QiY QB3 Qgf.

Import QYm Qasz QaAl Qm7 Qbr Qcw QeL Qer Qau QeR QbZ Qi7 Qbf.

Import QavQ Qbe QbQ.
Definition copy_bindings(q:prog 64):prog 64:=
(panLang.DecCall(strlit "av") (Comb[One;One;One;One]) (strlit "stack_pop") []
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked") [(panLang.Var Local(strlit "av"))]
(panLang.DecCall(strlit "mstart") (Comb[One;One;One;One]) (strlit "stack_pop") []
(panLang.DecCall(strlit "cstart") (Comb[One;One;One;One]) (strlit "stack_pop") []
(panLang.DecCall(strlit "size") (Comb[One;One;One;One]) (strlit "stack_pop") []
(panLang.DecCall(strlit "n")One(strlit "sat_word") [(panLang.Var Local(strlit "size"))]
(panLang.DecCall(strlit "w")One(strlit "words_of") [(panLang.Var Local(strlit "n"))]
(panLang.DecCall(strlit "x") (Comb[One;One]) (strlit "extend_memory_cost1") [(panLang.Var Local(strlit "mstart")); (panLang.Var Local(strlit "size"))]
(panLang.DecCall(strlit "acc")One(strlit "access_gas_cost") [(panLang.Var Local(strlit "addr"))]
(panLang.DecCall(strlit "cost")One(strlit "add_sat") [(Op asm.Add[(panLang.Var Local(strlit "acc")); (panLang.Const(n2w 100)); (Panop panLang.Mul[(panLang.Const(n2w 3)); (panLang.Var Local(strlit "w"))])]); (RField 0(panLang.Var Local(strlit "x")))]q)))))))))).

Import Q2a.
Lemma YzX {F}(x y z:state 64 F)ev:
meter_cells x y ev ->meter_cells y z ev ->meter_cells x z ev.
Proof. intros A B i I;exact(eq_trans(B i I)(A i I)). Qed.

Import QPb.

Lemma YLe {F}(s t u:state 64 F):
Yk5 s t ->Yk5 t u ->Yk5 s u.
Proof.
intros(G & D & B & W)(G' & D' & B' & W').
refine(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)_))).
intros a I;exact(eq_trans(W' a I)(W a I)).
Qed.

Theorem Ycjj {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
mapped h ->Yab h ev ->Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells h t ev /\Yk5 h t) /\Yab t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\Yab u ev /\Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(meter_cells h u ev /\Yk5 h u) /\
Ya u(strlit "addr")(ev+n2w 240)%w /\Ya u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=> Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells h t ev /\Yk5 h t) /\Yab t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\Yab u ev /\Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(meter_cells h u ev /\Yk5 h u) /\
Ya u(strlit "addr")(ev+n2w 240)%w /\Ya u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[(Fin & (K & H) & Bt)|(u & last & c & A & M & Buf & I & K & D & C & E & Eq)].
- left;split;[exact(YfT h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(Yab(Yl y)ev);rewrite Frame;exact Bt].
split;[|exact(YaaV h x y Frame H)].
intros i Off;unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:Yk5 h h)by(repeat split;intros;reflexivity).
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & H) & Bt)|(u1 & l1 & v1 & S1 & M1 & B1 & (K1 & H1) & Keep1 & L1 & R1 & F1)];[left;exact(conj Done(conj(conj(YzX h h _ ev G0 K)(YLe h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(YzX h h u1 ev G0 K1)as G1.
pose proof(YLe h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & H2) & Keep2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(YzX h u1 u2 ev G1 K2)as G2.
pose proof(YLe h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YaiL _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & H) & Bt)|(u3 & l3 & v3 & S3 & M3 & B3 & (K3 & H3) & Keep3 & L3 & R3 & F3)];[left;exact(conj Done(conj(conj(YzX h u2 _ ev G2 K)(YLe h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(YzX h u2 u3 ev G2 K3)as G3.
pose proof(YLe h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YaiL _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)
as[(Done & (K & H) & Bt)|(u4 & l4 & v4 & S4 & M4 & B4 & (K4 & H4) & Keep4 & L4 & R4 & F4)];[left;exact(conj Done(conj(conj(YzX h u3 _ ev G3 K)(YLe h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(YzX h u3 u4 ev G3 K4)as G4.
pose proof(YLe h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YaiL _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)
as[(Done & (K & H) & Bt)|(u5 & l5 & v5 & S5 & M5 & B5 & (K5 & H5) & Keep5 & L5 & R5 & F5)];[left;exact(conj Done(conj(conj(YzX h u4 _ ev G4 K)(YLe h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(YzX h u4 u5 ev G4 K5)as G5.
pose proof(YLe h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YdiH _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Good)
as[(Done & (K & H) & Bt)|(u6 & l6 & v6 & S6 & M6 & B6 & (K6 & H6) & Keep6 & L6 & R6 & F6)];[left;exact(conj Done(conj(conj(YzX h u5 _ ev G5 K)(YLe h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(YzX h u5 u6 ev G5 K6)as G6.
pose proof(YLe h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YdiH _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Good)
as[(Done & (K & H) & Bt)|(u7 & l7 & v7 & S7 & M7 & B7 & (K7 & H7) & Keep7 & L7 & R7 & F7)];[left;exact(conj Done(conj(conj(YzX h u6 _ ev G6 K)(YLe h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(YzX h u6 u7 ev G6 K7)as G7.
pose proof(YLe h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YdiH _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Good)
as[(Done & (K & H) & Bt)|(u8 & l8 & v8 & S8 & M8 & B8 & (K8 & H8) & Keep8 & L8 & R8 & F8)];[left;exact(conj Done(conj(conj(YzX h u7 _ ev G7 K)(YLe h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(YzX h u7 u8 ev G7 K8)as G8.
pose proof(YLe h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YauC _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)
as[(Done & (K & H) & Bt)|(u9 & l9 & v9 & S9 & M9 & B9 & (K9 & H9) & Keep9 & L9 & R9 & F9)];[left;exact(conj Done(conj(conj(YzX h u8 _ ev G8 K)(YLe h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(YzX h u8 u9 ev G8 K9)as G9.
pose proof(YLe h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YdiH _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Good)
as[(Done & (K & H) & Bt)|(u10 & l10 & v10 & S10 & M10 & B10 & (K10 & H10) & Keep10 & L10 & R10 & F10)];[left;exact(conj Done(conj(conj(YzX h u9 _ ev G9 K)(YLe h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(YzX h u9 u10 ev G9 K10)as G10.
pose proof(YLe h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold Ya in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qbnj.

Module Qdrg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QrP QbqY Qbe.
Import Qr0 QrD Qrz QgM QqO QhY Qak QqL Qdr QkV QcZ Qbq Qhz QhS QZ.
Local Opaque Yi evaluate.
Import QaRO QUt Qbh QgS.
Import QaQr QbQ Qet.
Import Q35 QLI QabE Qaw.
Import QaV Qajr Qaf5 Qga QcrQ.
 
Theorem YkNF {F}(s t:state 64 F)rv ev(base:word 64)a b c d h i j k:
mapped s ->YG ev ->YD s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(YiK a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(YiK h i j k) ->
Ydp s ev ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
Ydp t ev.
Proof.
intros M Fr Ev Bs Sa Sz(len & Len & Al)Run.
destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(Yeei s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yp5 _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord Yjz))as[->|NE];[eexists;reflexivity|].
destruct(Y8g aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydf _(YbP 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(YI8 gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
 
destruct(Yp5 _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(YcX,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YP _ gen z2 _ Cr2(YP _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YD een ev)by(unfold YD;now rewrite Ge).
destruct(Ybj1 _ _ _ _ Tail4)as(Mt & Gt).
assert(L:Yj een ev 32=Word len)by(unfold Yj;rewrite Ne by auto;exact Len).
rewrite <-(n2w_w2n len)in L;rewrite <-(n2w_w2n dl)in X.
pose proof(expansion_result_length een z3 ev(w2n len)(w2n dl)v3 Me Fr E L X Cr3)as Result.
exists(n2w(w2n len+w2n dl));split.
- unfold Yj;rewrite Mtl,Elast;change(memory u(ev+n2w 32)%w=Word(n2w(w2n len+w2n dl)));rewrite Mt;exact Result.
- rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod(w2n len+w2n dl)18446744073709551616 ltac:(discriminate))as Mod.
pose proof(N.div_mod(w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod(w2n dl)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.

Lemma Yeg5 {F}(s t:state 64 F)ev args p ls rt r:
mapped s ->YG ev ->YD s ev ->Ydp s ev ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Ydp t ev.
Proof.
intros M Fr Ev Len Enter Run Flow.
destruct(YbDW s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YkNF entry t rv ev base a b c d h i j k M Fr Ev Base Start Size Len Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
apply(Yrs s t ev Len);rewrite(f_equal fst(YcXQ entry t ex(proj1 M)Run):memory t=memory entry);reflexivity.
Qed.
End Qdrg.

Module QbSR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd6 QeL QY QT Qah QU QZY QZL QeO Qfq Qb8 QsG QaK QZ Qap QHm QHg QlM QE6 QGN QXb QaV Qa0 Qbr QQ Qbc Qbp Qer QaH QIS Qag QN Qay Qk5 QhH Qae.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YaJj {F} stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->
Yj t ev 32=Yj s ev 32.
Proof.
intros Check M Fr Gap Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:Yls ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:Ytw s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base & h & cap & fp & top & B' & _ & C' & _ & _ & _ & L & _).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;right;lia. }
exact(YatQ stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow).
Qed.

Lemma YefA {F}(s t:state 64 F)ev rec op:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->
Yaw z ev rec /\Yj z ev 32=Yj s ev 32) ->
evaluate(Yz,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=YaY s op)in *.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Before);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(proj1 Lz)as(E & C & Empty & _).
destruct(QhH.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_ & Keep).
rewrite <-Before;unfold Yj;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+ cbn in I;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+ rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem Yklu {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yaw s ev rec ->evaluate(YOc,s)=(r,t) ->Yaf r ->
Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:Yaw u ev rec).
{ apply(Ya30 s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaU r)by(destruct r;exact Good ||exact Logic.I).
pose proof(YaJj YPi u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Keep.
unfold Yj in *;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Keep,Outside;[now rewrite Mem|right].
change(w2n Yy)with scratchStart in Fit.
destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YkkV {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yaw s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack & Bank & Packet)Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(YaJj _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Good).
- pose proof(YXv(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(YaJj _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(eq_trans(Yklu u t ev rec hp nbytes r(YP _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)Before).
Qed.
Theorem Ykk5 {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yaw s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yj t ev 32=Yj s ev 32.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
unfold Yj;rewrite(f_equal fst End:memory t=memory u).
exact(YkkV en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G).
Qed.
End QbSR.

Module QEj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qd6 Qdrg QbSR QeL QY QT QgZ QeO Qb8 QsG Qga QaK QZ Qap QbQ QaV Qsg Qbr QQ Qaf5 QoI QMz QEB QZ1 Qbp Qer QaH Qao Qbv Qag QN Qay Qk5 Que QoT QhH QaoY Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Definition YhM {F}(x:state 64 F)ev rec:=Yaw x ev rec /\Ydp x ev.

Lemma YvK {F}(x y:state 64 F)ev rec:
Yx y=Yx x ->YhM x ev rec ->YhM y ev rec.
Proof.
intros D(W & L);split;[exact(Yei x y ev rec D W)|].
apply(Yrs x y ev L);now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma YazC {F} stmt(origin:state 64 F)ev rec:
mapped origin ->YG ev ->w2n rec+104<=w2n ev ->
forall site f args,YcE f=true ->YJ site f args ->
YcC stmt origin(fun z=>YhM z ev rec)site f args.
Proof.
intros M Fr Gap site f args Check Here s p ls rt o u At(Live & L)Enter Body Good.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:Yls ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:Ytw s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base & h & cap & fp & top & B' & _ & C' & _ & _ & _ & Side & _).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;right;lia. }
destruct(YBk stmt origin ev rec _(memory s(ev+n2w 32)%w)M Fr Gap Class
site f args Check Here s p ls rt o u At(conj Live(conj Apart eq_refl))Enter Body Good)as(Next & _ & Keep).
exact(conj Next(Yrs s u ev L Keep)).
Qed.

Lemma YjIL {F}(e y:state 64 F)ev rec o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->YhM e ev rec ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaU o ->YhM y ev rec.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(YcYh e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>YvK x z ev rec E)_ _ _ Live Run Flow).
- intros root site Here;exact(YazC root e ev rec M Fr Gap site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W & L)Bx Ax En Ru Fl.
split;[exact(proj1(Ya6j x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yeg5 x u ev args p ls rt o' Mx Fr(proj1(proj1 W))L En Ru Fl).
- intros x o' z Mx(W & L)E Fl.
assert(Ch:Yd9(effect_function YcE 8)Yakh=true)by(vm_compute;reflexivity).
split;[exact(YXv _ x z ev rec 8 _ Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(Yrs x z ev L(YaJj _ x z ev rec 8 _ Ch Mx Fr Gap W E Fl)).
Qed.

Theorem Yb4D {F}(s t:state 64 F)ev rec(op:word 64)f body:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaU o ->YhM y ev rec) ->
eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
evaluate(Yz,s)=(None,t) ->YhM t ev rec.
Proof.
intros(cost & R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YhM z ev rec).
{ intros z r Run Good.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(Yx6 en z _ _ _(fun x=>YhM x ev rec)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>YvK x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Al);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(QhH.exception_table_frame entry u ev rec err v Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Kept).
apply(YvK u t ev rec(f_equal(@Yx _)End));split.
+ exact(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body).
+ apply(Yrs z u ev Al);apply Kept.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq.
* cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
* rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YjIQ {F}(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w 81)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yab s ev ->Y7 s ->YhM s ev rec ->evaluate(Yz,s)=(None,t) ->YhM t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct YcYi as(Route & Fn).
apply(Yb4D s t ev rec(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YjIL(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec o M Fr Gap Buf Arena Live Body Flow).
Qed.


Lemma YhRQ {F}(e y:state 64 F)ev rec cur gas o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YhM e ev rec ->evaluate(YaaN,e)=(o,y) ->YaU o ->YhM y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YcJ8 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>YvK x z ev rec E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YazC root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx(W & Len)Bx Ax En Ru Fl.
split;[exact(proj1(Ya6j x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yeg5 x u ev args p ls rt o' Mx Fr(proj1(proj1 W))Len En Ru Fl).
- intros x z Gl W Bx Sx Sz(_ & Len).
exact(conj Sz(Yrs x z ev Len(Ydwh x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.

Theorem YhR5 {F}(s t:state 64 F)ev rec cur gas:
eval s Yan=Some(ValWord(n2w 83)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YhM s ev rec ->evaluate(Yz,s)=(None,t) ->YhM t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(Yb4D s t ev rec(n2w 83)_ _(YaW5 false)(YaW4 false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YhRQ(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Lemma YlLZ {F}(e y:state 64 F)ev rec cur gas o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YhM e ev rec ->evaluate(wide_body,e)=(o,y) ->YaU o ->YhM y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YdeJ e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>YvK x z ev rec E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YazC root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx(W & Len)Bx Ax En Ru Fl.
split;[exact(proj1(Ya6j x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yeg5 x u ev args p ls rt o' Mx Fr(proj1(proj1 W))Len En Ru Fl).
- intros x z Gl W Bx Sx Sz(_ & Len).
exact(conj Sz(Yrs x z ev Len(Ydwh x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.

Theorem YlMp {F}(s t:state 64 F)ev rec cur gas:
eval s Yan=Some(ValWord(n2w 82)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yab s ev ->Y7 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YhM s ev rec ->evaluate(Yz,s)=(None,t) ->YhM t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(Yb4D s t ev rec(n2w 82)_ _(YaW5 true)(YaW4 true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YlLZ(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
End QEj.

Module QaHv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qd6 QEj Qom QRW QI4 QHj Qxl QT QU QgZ Qia Qb8 QhS Qga QaK QZ Qap QbQ Qb9I Qxp QaV Qbr QQ Qbp Qer QdS QafP Q7I QjM QjI Qab QaH QCW Qao QJ Qbv Qag QiU Qaa QN QG Qay Qet QB3 Que QBq Qam Qkp Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YgL3 {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall x z,Yx z=Yx x ->P x ->P z) ->
(forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas") ->YJ site f args ->YcC(output_body rev)e P site f args) ->
(forall u z amount rv,reached QG.entry_call start YcX u ->mapped u ->P u ->Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,YaCH x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->P x ->P z) ->
P e ->Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(output_body rev,e)=(o,y) ->YaU o ->P y.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\Yi2 e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(YCq e x z ev rec D Bx))).
assert(ObsOut:forall a,YMr ev rec a ->forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a).
{ intros a([(off & L & ->)|Hi] & _)i I;unfold Ylg;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YaCH x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->Q x ->Q z).
{ intros x z K Gas(Px & (Bk & Bf & Ba)).
split;[exact(HK x z K Gas Px)|split;[split;[exact(YbLd x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YeNI x z ev Fr K Bf)|exact(YeNH x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(Yzp(output_body rev)e Q T _(Yoq _ _ Q T Y8m _ M 5)M Yb5j _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y8m in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(YcvU x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(YcvU x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(YjI(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(Yio x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YFB x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YLJ Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(YNE _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YjP _(Yju 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & (Bk & Bf & Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YeNY _ Mark)as(i & Off & ->).
destruct(YeNZ e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G & W).
apply(KQ x z);[| |exact(conj Px(conj Bk(conj Bf Ba)))].
2: { apply W;unfold Ylg;rewrite !Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);destruct Off as[->|[->| ->]];lia. }
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YO9)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.



Lemma YgL2 {F}(start e y:state 64 F)(rev:bool)ev rec o:
mapped start ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->
YhM e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaU o ->YhM y ev rec.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
refine(YgL3 start e y rev ev rec _ o(proj1 Ms)Root M Fr Gap
(fun x z E=>YvK x z ev rec E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Types Here;exact(YazC _ e ev rec M Fr Gap site f args ltac:(destruct Types as[->| ->];reflexivity)Here).
- intros u z amount rv Hit Mu(W & L)Su Bu Au Arg Small Body.
split;[exact(proj1(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body))|].
exact(YgaG start u z ev rv Ms Hit Fr(proj1(proj1 W))L Body).
- intros x z K _(W & L);split;[exact(YbLd x z ev rec Fr Gap K W)|].
exact(Yrs x z ev L(Ya6Q x z ev 32 Fr K ltac:(lia) (YbeO 32 ltac:(cbn;auto 8)))).
Qed.

Lemma YaIK {F}(start s t:state 64 F) (op:word 64)f body:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord op) ->
mapped s ->evaluate(Yz,s)=(None,t) ->
reached QG.entry_call start body(set_locals FEMPTY(dec_clock(YaY s op))).
Proof.
intros(cost & R)Fn Root Fetch M Call.
set(en:=YaY s op).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ intros z r Run Good.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
exact Inside. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & _)|(exn & h & Run & _)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.

Theorem YjXI {F}(start s t:state 64 F)(rev:bool)ev rec:
mapped start ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w(YJ0 rev))) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
YhM s ev rec ->Yab s ev ->Y7 s ->evaluate(Yz,s)=(None,t) ->
Ydp t ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(YaIK start s t _ _ _(output_nullary rev) (output_code rev)Root Fetch M Call)as Hit.
refine(proj2(Yb4D s t ev rec _ _ _(output_nullary rev)(output_code rev)_ Fetch M Fr Gap Live Call)).
intros o y Body Flow;exact(YgL2 start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow).
Qed.
End QaHv.

Module QaHY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbL Qd6 QaHv QHj QUt QY QT Qb8 QZ Qap QaE QbQ QaV Qbr QQ QEi Qbp Q7I QjM Qab QWu QJ QN QG Qbh QgS Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.


Lemma Ydmt {F}(x z:state 64 F)ev args p ls rt o:
mapped x ->YG ev ->YD x ev ->
QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr V(vs & _ & Found & _)Body Flow.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Found.
destruct(YdY _ _ _ _ _ _ _ _ Fn Found)as(amount & _ & A & ->).
set(en:=set_locals ls(dec_clock x))in *.
change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YaGa en z ev amount rv M Fr V A Body);lia.
- unfold spendable,Ybh,Yj;rewrite(f_equal fst(Yafp en z tag ex(proj1 M)Body):memory z=memory en);lia.
Qed.

Lemma YLH {F}(x z:state 64 F)ev:
Yj z ev 64=Yj x ev 64 ->Yj z ev 192=Yj x ev 192 ->spendable z ev=spendable x ev.
Proof. unfold spendable,Ybh;intros G B;now rewrite G,B. Qed.

Theorem YjXC {F}(start e y:state 64 F)(rev:bool)ev rec o:
mapped start ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->Yab e ev ->Y7 e ->
Yaw e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaU o ->spendable y ev<=spendable e ev.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(proj2(YgL3 start e y rev ev rec(fun x=>Yaw x ev rec /\spendable x ev<=spendable e ev)o
(proj1 Ms)Root M Fr Gap _ _ _ _(conj Live(N.le_refl _))Live Buf Arena Run Flow)).
- intros x z D(W & B);split;[exact(Yei x z ev rec D W)|].
unfold spendable,Ybh,Yj;rewrite(f_equal fst D:memory z=memory x);exact B.
- intros site f args Types Here x p ls rt r z At(W & B)Enter Body Good.
assert(Se:YcE f=true)by(destruct Types as[->| ->];reflexivity).
split.
+ exact(proj1(YjI(output_body rev)e x ev rec site f args M Fr Gap Se Here x p ls rt r z At(conj W(fun _ _=>eq_refl))Enter Body Good)).
+ destruct Types as[->| ->].
* pose proof(proj2(YbKw(output_body rev)e ev rec(spendable x ev)M Fr site(strlit "stack_pop")args eq_refl Here x p ls rt r z At(conj(proj1 W)eq_refl)Enter Body Good))as Eq.
now rewrite Eq.
* exact(N.le_trans _ _ _(Ydmt x z ev args p ls rt r(path_mapped _ _ _ _ M At)Fr(proj1(proj1 W))Enter Body Good)B).
- intros u z amount rv Hit Mu(W & B)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact Sz|].
assert(Kept:forall i,i=64 \/i=192 ->Yj z ev i=Yj u ev i).
{ intros i I;unfold Yj;apply Hz;[rewrite Off by(destruct I;lia);lia|..];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(YLH u z ev(Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
- intros x z K Gas(W & B);split;[exact(YbLd x z ev rec Fr Gap K W)|].
assert(Bank:Yj z ev 192=Yj x ev 192).
{ apply(Ya6Q x z ev 192 Fr K ltac:(lia));intros i I;cbn in I;intuition lia. }
rewrite(YLH x z ev Gas Bank);exact B.
Qed.
End QaHY.

Module QLx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qd6 QEj QaHY QY QU Qb8 QhS QZ Qap QbQ Qb9I QQ QEi Qbp QjM Qab Qao QJ Qbv Qag QN QG Qbh QgS Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.



Definition Yhd {F}(origin x:state 64 F)ev rec:=
YhM x ev rec /\spendable x ev<=spendable origin ev.

Lemma Ymo {F}(origin x y:state 64 F)ev rec:
Yx y=Yx x ->Yhd origin x ev rec ->Yhd origin y ev rec.
Proof.
intros D(W & B);split;[exact(YvK x y ev rec D W)|].
unfold spendable,Ybh,Yj;rewrite(f_equal fst D:memory y=memory x);exact B.
Qed.

Lemma YaXe {F} stmt(e:state 64 F)ev rec:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
forall site f args,(Yyp f=true \/f=strlit "charge_gas") ->YJ site f args ->
YcC stmt e(fun x=>Yhd e x ev rec)site f args.
Proof.
intros M Fr Gap site f args Types Here x p ls rt r z At(W & B)Enter Body Good.
assert(Se:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
split;[exact(YazC stmt e ev rec M Fr Gap site f args Se Here x p ls rt r z At W Enter Body Good)|].
destruct Types as[T| ->].
- pose proof(proj2(YbKw stmt e ev rec(spendable x ev)M Fr site f args T Here
x p ls rt r z At(conj(proj1(proj1 W))eq_refl)Enter Body Good))as Eq;now rewrite Eq.
- exact(N.le_trans _ _ _(Ydmt x z ev args p ls rt r(path_mapped _ _ _ _ M At)Fr(proj1(proj1(proj1 W)))Enter Body Good)B).
Qed.

Lemma YX4 {F}(start e:state 64 F)ev rec:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->
forall u z amount rv,reached QG.entry_call start YcX u ->mapped u ->Yhd e u ev rec ->
Yaw u ev rec ->Yab u ev ->Y7 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(YcX,u)=(Some(panSem.Return rv),z) ->
Yhd e z ev rec.
Proof.
intros M Fr Gap u z amount rv Hit Mu((W & L) & B)Su Bu Au Arg Small Body.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact(conj Sz(YgaG start u z ev rv M Hit Fr(proj1(proj1 W))L Body))|].
assert(Kept:forall i,i=64 \/i=192 ->Yj z ev i=Yj u ev i).
{ intros i I;unfold Yj;apply Hz;[rewrite Off by(destruct I;lia);lia|..];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(YLH u z ev(Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
Qed.
End QLx.

Module Qxu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Q4u QLx QEj QaHY QeL QY Qb8 Qga Qap Qbr QQ QEi Qbp Qer QJ Qag QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition Ytc f:=Yyp f || bool_decide(f=strlit "charge_gas").

Theorem YCg {F} stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function Ytc fuel)stmt=true ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->YhM s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->
Yhd s t ev rec.
Proof.
intros Static M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>Yhd s x ev rec).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _;exact(Ymo s x y ev rec Eq). }
refine(YtX stmt s P Transport _(Yoq stmt s P Transport Ytc _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live(N.le_refl _))Run Flow).
intros site f args Test Here;apply(YaXe stmt s ev rec M Fr Gap site f args);[|exact Here].
unfold Ytc in Test;apply orb_true_iff in Test as[T|T];[now left|right;now apply bool_decide_spec in T].
Qed.

Lemma Yph {F}(origin x y:state 64 F)ev rec:
Yhd origin x ev rec ->Yaw y ev rec ->
(forall i,i=32 \/i=64 \/i=192 ->Yj y ev i=Yj x ev i) ->
Yhd origin y ev rec.
Proof.
intros((_ & L) & B)W Keep;split;[exact(conj W(Yrs x y ev L(Keep 32(or_introl eq_refl))))|].
rewrite(YLH x y ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact B.
Qed.

Lemma YFp {F}(x y z:state 64 F)ev rec:
Yhd x y ev rec ->Yhd y z ev rec ->Yhd x z ev rec.
Proof. intros(_ & B)(L & C);exact(conj L(N.le_trans _ _ _ C B)). Qed.

Example selfbalance_fee_checked:Yd9(effect_function Ytc 2)Ytv=true.
Proof. vm_compute;reflexivity. Qed.
Example selfbalance_tail_checked:Yd9(effect_function Ytc 3)balance_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qxu.

Module Q0R.
Import asm.
Import QaB.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaAl Qank Qi7 QkW QbS Qp1 Qke QaV Qap Qeg Qm4 QdN Qgf Qhk Qa6 Qan QaW Qaj Qab QY QaE QyH.
Local Opaque evaluate guestAst Yi.

Import QjY Qiq Qf9 Qax QcL Qaw Q7S QaXR QaoA Qpd Qnr Qbs Qac Qad.
Import extra.
Import QSV QQy QhY Qd6 QZq QxX Qrq QHj Qam QiY QB3 Qbe Qgf.

Import QYm Qasz QaAl Qm7 Qbr Qcw QeL Qer Qau QeR QbZ Qi7 Qbf.

Import QavQ Qbnj QeV QoH QbQ Qao.
Definition Ye6:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition YFJ:=YK3(strlit "acc").
Definition copy_prefix(q:prog 64):=copy_bindings(panLang.Seq Ye6(panLang.Seq YFJ q)).
Lemma Yai5 {F}(s t:state 64 F)o:mapped s ->evaluate(YFJ,s)=(Some o,t) ->Yaf(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free Yeu YFJ=true)by(vm_compute;reflexivity).
exact(Yjh(YFJ,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

Definition Yy2 {F} main(h:state 64 F)ev f:Prop:=
exists q s args p ls rt rv z,reached main h q s /\YJ q f args /\
QJ.entry_call s f args p ls rt /\evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
forall i,i=16 \/i=24 \/i=32 \/i=40 \/i=64 ->Yj z ev i=Yj s ev i.

Import QLx Qxu Qga.

Theorem YejC input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Yab t ev /\(Ydp h ev ->Yhd h t ev rec) \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\(Ydp h ev ->Yhd h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydp h ev ->Yhd h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Ycjj h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & _) & Bt)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & _) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|split;[exact Bt|]];intro Al;exact(Yph h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K). }
assert(G3:Ydp h ev ->Yhd h u3 ev rec)
by(intro Al;exact(Yph h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yd9(effect_function Ytc 2)Ye6=true)by(vm_compute;reflexivity).
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ change(Yab(Yl t)ev);rewrite F3.
exact(proj2(Yr8 Ye6 u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
intro Al;apply(Ymo h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YFp h u3 l3 ev rec(G3 Al)(YCg Ye6 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(YfT h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye6 2 _ Cc M3 B3 E Lf). }
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first Ye6 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
pose proof(proj2(Yr8 Ye6 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yph h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YFp h u3 u4 ev rec(G3 Al)(YCg Ye6 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.

Definition YzS:prog 64:=
(panLang.Seq
(panLang.If(Cmp NotEqual(panLang.Var Local(strlit "n")) (panLang.Const(n2w 0)))
(panLang.DecCall(strlit "ms")One(strlit "sat_word") [(panLang.Var Local(strlit "mstart"))]
(panLang.DecCall(strlit "cs")One(strlit "sat_word") [(panLang.Var Local(strlit "cstart"))]
(panLang.Call(Some(None, (None))) (strlit "buffer_read") [(RField 0(panLang.Var Local(strlit "code"))); (RField 1(panLang.Var Local(strlit "code"))); (panLang.Var Local(strlit "cs")); (panLang.Var Local(strlit "n")); (Op asm.Add[(panLang.Load One(Op asm.Add[(panLang.Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (panLang.Var Local(strlit "ms"))])])))
panLang.Skip)
(panLang.Seq
(panLang.Call(Some(None, (None))) (strlit "pc_add") [(panLang.Const(n2w 1))])
(panLang.Return(panLang.Const(n2w 0))))).
Definition YyH:prog 64:=
panLang.Seq(panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1(panLang.Var Local(strlit "x"))])
(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]YzS).
Lemma YbWC:Yh guestFn_op_extcodecopy=copy_prefix YyH.
Proof. reflexivity. Qed.
End Q0R.

Module QaVf.
Import asm.
Import QaB.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaAl Qank Qi7 QkW QbS Qp1 Qke QaV Qap Qeg Qm4 QdN Qgf Qhk Qa6 Qan QaW Qaj Qab QY QaE QyH.
Local Opaque evaluate guestAst Yi.

Import QjY Qiq Qf9 Qax QcL Qaw Q7S QaXR QaoA Qpd Qnr Qbs Qac Qad.
Import extra.
Import QSV QQy QhY Qd6 QZq QxX Qrq QHj Qam QiY QB3 Qbe Qgf.

Import QYm Qasz QaAl Qm7 Qbr Qcw QeL Qer Qau QeR QbZ Qi7 Qbf.

Import QbQ QjM Qxp QhS Qfq Qgw QdO Ql3 Qao Qbv.
Lemma Y7u {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args YcX ls rt ->
evaluate(YcX,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\
Yab t ev /\Y7 t.
Proof.
intros site Cs Root M(N & (Xx & Res & Ox) & (_ & Links) & Handles)Bf Ba Enter Body.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct(YfWx start x site root stack ev rec tail l bs tx msg fence first Cs Root M N
site args(conj eq_refl eq_refl)x YcX ls rt _ t(reached_root _ _)
(conj(conj Xx Res)(conj Bf Ba))Enter Body Logic.I)as((Xt & Rt) & Bt & At).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split;[|exact(conj Bt At)].
split;[exact N|split;[split;[exact Xt|split;[exact Rt|]]|]].
- intros addr A;rewrite(Hz addr);[exact(Ox addr A)|..].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(Ycz x ev rec Sx);lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[split;[exact(proj1 Sz)|]|exact(YQG x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(Yx2 x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yj;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !Yq in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaVf.

Module Qbex.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.

Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbb Qcq Qbn Qbf QaG Qaq Qar QaO Qad Qbm QaT Qae.
Import SourceSemantics Parameters.
Import Qcp QcA Qah Qau Qan Qaj Qdw QaN QawK QfE QQ Qcs Qai Qaf Qao QJ Qcm QKX QaG QN QdY QG Qad QfS Qjx QfN Qae QfW.
Import Qaq.
Import SourceSemantics.
Import QPq Qcp Qjk Qcs Qdc QiO Qmv QhV.
Import QVq.
Import Qcq.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo QaB QT QU Qau Qan Qaj Qvz QQ Qab QbN QfY Qac Qag QJ Qe4 Qgh Qaa Qbf QaG QN QdY QoD QG Qad Qbo Qae Qam.
Import asm.
Import Qay QaH Qpu Qgb Qak Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qaa Qaw QcK Qgn Qaj QgB QiX QbF QnL QG QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qah ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import QBo QOY QPP QeE QcD QbC Qb1 QaE.
Import QarE QbW QR4 Qe0 Qa9.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Qfu.
Import Qsz.


Import Qbb QY QZ QaI Qat Qar Qad QaT Qcd.
Import QPs.
Import QaB QT QU QQ Qn5 Qab QJ Qac QN QaO Qae.
Import QlY.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import Qag Qcv QaP QaL QbL QaF QZ QgV Qfw QdF Qc7 QaJ.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import Qak QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf Qbo QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import QN QT Qae Qad Qbd Qzq Qse Qfk Qam.
Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QGp Q3m Q16 QeY QdK.
Import Qth.
Import Qaf QG Qau QQ QaxN Qbv.
Import QJ QaM QaC Qat Qac QU.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.
Import option.

Import Qa2 ProtectedGlobal QdH QaQ Qag QaH.
Import Qww QaxP QNg.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9 QG Qaj Qau.


Import QfE Qf9 Qrv Qbt.
Import QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QdQ Qdr Qat QfX Qgn QaP.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL.
Import Qad QabU Qae Qfi QkN QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qa7 QZ QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Q9C.
Import Q9D.
Import Q3h QXo Q6O.
Import QhU.



Import Qit Qiy QaQ.
Import QjF QcP.


Import QgR Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.

Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr.
Import Qjp.

Import Qjg.
Import Qd6 QyW QVD.
Import QUN QGC Qpu QN4 QHe.

Import Qma.
Import Qahd QQY.
Import QQ4 Qjt Q8F QGr QjE QoK.




Import Qbo.




Import QHg QHm QGN QJx Qpl QIS QlM.



Import QXb QZL QZY.
Import Qaaw Qav6.
Import QSr.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt.

Import Qab4.
Import QiZ.
Import QakF Qahi QBF QbL Qiu QabM Qaje Q95 QgM QlG Qkp.
Import QRW.
Import Qaco QsS.
Import Qamt Qaot Qafx QWz Qv6.

Import QagM QFK Qae0 Qaim Qqs QZq.


Import Qnv Qh1 Qkb Qxp QhF QhS.
Import QCD.
Import Qajf.

Import Qm4 Ql3.
Import Qaou Qjn QanE.
Import QoH QBE.
Import QajH Q06 QdS.

Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk Qm3 Qb1.
Import QFU.
Import QLO QAj.
Import QHv.
Import Qk7 Qc6 Qa5.
Import QFV QNL.
Import QMD QyP QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF Qel.


Import Qkv QjA Qaq.
Import QbE Qai.

Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG.
Import Qsl QzG Qj3 Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import Qay QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr.
Import Qyh QRg.

Import Qor.
Import Qadj QZS QaR QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QSC QBw QcL.
Import QoT QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import QO9.
Import QoB QRm.
Import Qaky.
Import Qjz QqM QBm QCq QDE Qad Q61 QnQ Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import QMG Qmh QWo.
Import QhH.
Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QyZ QoL QiX QgB Qj4 Qq7 QaL QAB Qi6.

Import QeG QBe Qwn Qks.

Import QPe.
Import Quv.

Import Qri Qa0 MessageFields.

Import QbZ QaN QxF.
Import Qf7 Qku Qakk QOF.

Import QK1 Qxo QTi QwF Qyr QTg QOA Qds QaI QaS Qae.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QkZ QeJ.

Import Qxg.
Import QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qpp QtS Qaab QG2 Qln Qci QjN.
Import Qxq Qbu.
Import QagX Q4k QQu QcE QaB Qbl Qbg.


Import Qs8.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QEy QML.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import QM0 Qox QiT Qh8 Qac.

Import QaV.
Import Qah QpY QbU Qkc.
Import Q7B Qok Qbp QaK.
Import QahA.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import QiV.
Import QbV QoZ QjL.
Import QKb.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QY Qfc QdE Qre Qcl QaQ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw Qac QaB Qav Qam.
Import QmC QaK Qer Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU Qeg QhF Qpl QbQ QdN QaE QQ.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import QhH Qel QTx Qb8 Qbv.
Import Qzr QcO QeX QaR QeJ QbS Qfq.
Import QBm Qjz QqM QDE.
Import Qt3 QMF QnQ Qf7 QK1.
Import QkY QpN QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qfb.

Import QiG.
Import QoZ.

Import Qhz.
Import QhP Qaw QhD QhI QaP Qf2.

Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QvX.
Import QwK.
Import QH6 Qun Qek QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import QHd QGL QgS.
Import Qjp.
Import Qcc QHG.
Import QJ5 QAA.
Import Qq1.



Import QrV QcR QDt Qok.
Import QZo.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QKd QfB.
Import QaiR QXO QxN.
Import QbP Qhp.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS.

Import Q1k.
Import Qge Qie.


Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP Qov.


Import Qmh Qr1.
Import Qaer QfF QwQ QlK.
Import QsS.
Import Qarc QatN.
Import Q6O.
Import QME.
Import QuL Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QmM.

Import QwX QanN QkX.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI QaL.
Import QTN QFC QwF.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Qf4 Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QeQ.
Import QT1 QTT QnD.
Import Qfu.
Import Qoi QUQ QTH QUH Qli.
Import QabY QfJ QVn.
Import QYV QR4.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import QdS QHe QGC Qbc.
Import Qafd.
Import Qauj QauR Qauk QRT QasH.
Import Q2A QauE.
Import QsG QpG Qjf Qgw QV7.
Import QaxX QawN Q4t QpA QavI.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QTx QCW.
Import QuN QbS QGu.
Import QsU Qvn Qdj Qih.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr Qh5 QX0 Qayp.
Import Qata.
Import QPf.

Import QkO.
Import Qmn QLG.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.

Import QjD QoE Qce Qcl Qeh.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qu9 Qdd Qc6 QhJ QhG QhL QdX QQ8.
Import Qm3 QhH Qs9 QKw.
Import QmS Qv5 Qd1.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf QdH Qmc Qeo QaoX.
Import QkG QdW QR8.
Import Qt3 QeJ Qb8 QcY.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QEH QM5 QaW QfV Qfh QgL Qgu.
Import Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qfz.
Import Qfj Qam Qa0 QbH.
Import Qc0 Qfa QfA Qdb QeA Qbz QaZ.
Import QbO Qab QcS Qef QdR Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qc8.
Import Qfl Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QgN Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qfd Qe3 QeB Qeb.
Import Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy QbT.
Import Qfv QbX QfS Qjx QfE Qcu QcA.
Import QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QUA Qwh.
Import QTw QRr Q5n Q5t Q5N.
Import Qpu Qgb Qhz QcZ Qbh Qvf QzR Qmj.
Import Qid QaY Qn9 Qqs Ql4.
Import Qj3 QnL Qri Qcv QAe Qkw QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qa2 QoL.
Import Qj4 Qbg QAM QBJ QiP QBD Qe0 QD4.
Import Qzh QEV Qgg QFn QeG Qma QFg Qwg.
Import QzG Qlo QFh QjR.

Import QXl Qar3.
Import QAg Qas9 Qasu QasS Q8p.


Import Q71.

Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV.
Import QCS Qahc Qbe.
Import Qagg.

Import QGP QEI.
Import QgR Q1s Qbd.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.
Import QaQ Qca Qa1.
Import Qqe Qa5 Qbj Qaw4 Qkl.
Import Qaw6.
Import QaaR QawP Qaf Qaa.
Import Qaxr Qaxs QTa Qy8 Qgx.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau QjL.
Import Qku Qayx.
Import QawQ.

Import Qay5.
Import QazI Qox Qcy QiT.
Import QazJ.

Import Qatl Qatb.
Import QU QaX Qat QhI QbD QdQ Qdr QcE Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.


Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import Qbb QY Qjc QKh Qg6 Qac QbW QbI Qad Qbm QaT Qcd.
Import Qap0 QOm Qvr QbL Qe4.
Import Qamn.
Import QgZ Qrd QB3.

Import Qaj QG QiU QUS Qdu QayQ Qbq.
Import Qa7 Qan Qai QbG Qaw.
Import Qav5.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Import QN QkZ QJ Qa8 Qbl.

Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qank Q4u Qke.
Import QbE QBE QoH QQl.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c QiH QGO QGs.
Import Qayr QNK Qsr QayM Qoq Qup.
Import Qpb.
Import Qfq.
Import QxQ Ql2 QOR.
Import QBo QOY QPP QeE QaO QcD Qar QbC Qb1 QaE.
Import Qgh QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1.
Import Qaz QKZ QayL.
Import Qgr.

Import QPs Q0n.
Import QkW QEZ.
Import QSV QWY Qeg Qm4 QQy Qrq QnA QgW Qcj Qbs Qcw QeV Qj6 QtS Qm7 QiY Qh1 QxX QyH Qcf.
Import QfY QacX.

Import Q39.
Import QYO QaDl.
Import Qbn Q9b QaA.
Import QKX QrT QbyZ.

Import Q5d Q4c.
Import QatV Qbm2 Qa2W QMX Qi7 QbZ.
Import QdV QKg.
Import Qbo QaO4.
Import QcF QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import Qblo Q6C QacC QR6 Qnz QaK Qw0 QcM.
Import Qb4.
Import QjY QaBE Qa4g Qape.
Import Qaxt QZy Qnr QaoA.
Import Qcq QSC QaR.
Import QaiT Qaq.
Import Q1l.
Import QhF Qla Qom Qav QaV Qbr Qag.
Import QOG QcFF QcFG.
Import QapG QcFH QaoY Qmt.
Import Qaet QjI Q7I QafP QaRO QaOz QaNR QaQr Q35 QLI QaiU QhY Qkp.
Import Qxp QRW QBq.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.

Import QVG Qp1 Qon QoT QjM Ql3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yak8 {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N(Lx & Cx & Ox)Gl D B Low High.
pose proof Cx as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Lim & BsF & TxF & Fe0 & Mg & Fi & Bs & Ts & Bl & Tx & Wa & Gr & Un & Bd).
change(w2n Yy)with scratchStart in Lim.
assert(Track:forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob(Cw1 & Cw2);apply Low;destruct(Bd b len Ob)as(_ & _ & E);lia. }
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YG p /\w2n rec<=w2n r0 /\YAO s p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj(N.le_refl _)(Yev s ev rec Act))).
- destruct(Ylf _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(Yev s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yj s p 136=panSem.Word tab ->
w2n rec<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(YPz s ev rec tail Px)as(hp0 & Hp0).
assert(E0:hp0=hp)by(unfold Yo in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as ->;reflexivity).
subst hp0.
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(YcF9 s t root stack ev rec tail l rec N D Gk);[|exact(N.le_refl _)|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists h1;split;[unfold Yo in *;now rewrite Gl|lia].
+ intros a A;destruct(YxU s ev rec hp a(Yev s ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* apply Low;lia.
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & _);exact(Track b len a Ob Cw).
- split.
+ apply(Yeg1 s t root stack ev rec tail bs tx msg fence first N Px Gl D B Low);[|exact Cx].
intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & _);destruct(Hdr p r0 I tab Tb)as(Ht & Hp2).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
split;[apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite Yq by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qbex.

Module Q7K.
Import asm.
Import QaB.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaAl Qank Qi7 QkW QbS Qp1 Qke QaV Qap Qeg Qm4 QdN Qgf Qhk Qa6 Qan QaW Qaj Qab QY QaE QyH.
Local Opaque evaluate guestAst Yi.

Import QjY Qiq Qf9 Qax QcL Qaw Q7S QaXR QaoA Qpd Qnr Qbs Qac Qad.
Import extra.
Import QSV QQy QhY Qd6 QZq QxX Qrq QHj Qam QiY QB3 Qbe Qgf.

Import QYm Qasz QaAl Qm7 Qbr Qcw QeL Qer Qau QeR QbZ Qi7 Qbf.

Import QavQ Qbnj QeV QoH QbQ.
Import Q0R QaVf QaIq QhS Qet.
Import QbA Qon Qasy Qbex Qao Qbv Ql3 QdO Qom.
Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Y8(memory x)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(Y8(memory x)ev 24)+w2n(Y8(memory x)ev 32).

Import Q2a QLx Qxu.
Lemma Yh9q {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
panSem.code x=Yi ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\Yab z ev /\meter_cells x z ev.
Proof.
intros Cy(N & J & LF & LH)Buf Span En Body Flow.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yboi x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|intros i I;apply High].
pose proof Fr as(_ & TopBound & _);change(w2n ev+280<=2965299200)in TopBound.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(Yak8 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YQG x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Definition copy_guard:=match YzS with panLang.Seq p _=>p|_=>panLang.Skip end.
Definition copy_pc:=match YzS with panLang.Seq _ p=>p|_=>panLang.Skip end.

Lemma YejM {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:
mapped x ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\Yab z ev /\(Yhd h x ev rec ->Yhd h z ev rec).
Proof.
intros M B Buf Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\Yab u ev /\(Yhd h x ev rec ->Yhd h u ev rec)).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I & Fp & G);exact(conj(Y2J h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yej s t ev E Fp)(fun A=>Ymo h s t ev rec E(G A)))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yh9q u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy(fun A=>Yph h u y ev rec(K A) (proj1(proj1(proj1(proj2 By))))Cells))). }
pose proof(YtX copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf(fun A=>A)))E Lf)as(I & Bz & K);exact(conj I(conj Bz K)).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf(fun A=>A)))E Logic.I)as(I & By & K).
split.
+ exact(YOQ h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r
ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ M S)I R Lf).
+ split.
{ destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
exact(proj2(Yr8 copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S)Fr(conj(proj1(proj1(proj2(proj2 I))))By)R Lf)). }
intro A;destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
exact(YFp h y z ev rec(K A)(YCg copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S)Fr Gap(proj1(K A))R Lf)).
Qed.
End Q7K.

Module QbaX.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbaI Qanc QaMP Qch Qax Qcr2 QaM QJ Qaf QaU Qao Qam Qac QT QN QU QbD QSN Qb2C QaP Qbi Qbz.

Local Opaque evaluate Yi.
Definition Yxk:=Yh guestFn_ws_get_storage.
Definition Yafi(p:prog 64):bool:=
match p with
| Dec tab One(panLang.Load One(Op Add[Var Global ws;Const off]))(DecCall result(Comb[One;One])f _ _)=>
bool_decide(tab=strlit "t" /\ws=strlit "ws" /\off=n2w 32 /\result=strlit "m" /\f=strlit "htab_get")
|_=>false end.
Definition Yef3 f:=bool_decide(f=strlit "ws_storage_trie").
Definition YbyI(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>Yef3 f|_=>false end.
Definition YbQT:prog 64:=
match Yxk with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YhcA:prog 64:=
match Yxk with DecCall _ _ _ _ q=>q|_=>Skip end.

Definition YdaY:prog 64:=
match YhcA with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdaZ:prog 64:=
match YdaY with Seq g _=>g|_=>Skip end.
Definition YcKj(p:prog 64):bool:=
match p with Seq _ q=>YbyI q|_=>false end.
Local Example storage_cache_gate_shape:YdaY=Seq YdaZ YbQT.
Proof. reflexivity. Qed.
Local Example root_reader_shape:Yxk=
DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]YhcA.
Proof. reflexivity. Qed.
Local Example incoming_witness_cache:
forallb(YqF Yafi Yef3)(functions guestAst)=true /\
forallb(YaE(YhI Yafi(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI Yafi(fun _=>false))(fun _=>true)Yxk=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_call_sites:
YeS YbyI Yxk=[YbQT;YbQT].
Proof. vm_compute;reflexivity. Qed.
Definition YbQ1 f:=existsb(fun k=>bool_decide(f=k))Ya92&&
negb(bool_decide(f=strlit "ws_get_storage")).
Local Example storage_cache_root_prefix:
forallb(YaE YbyI YbQ1)(functions guestAst)=true /\
forallb(YaE YcKj YbQ1)(functions guestAst)=true /\
excludes_before_gate YcKj YbyI YbQ1 Yxk=true /\
checked_marked_prefix YcKj YbQ1 Yxk=true /\
excludes_site YbyI YbQ1 YdaZ=true /\
QaP.framed(strlit "root")YdaZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_gate_sites:
YeS YcKj Yxk=[YdaY;YdaY].
Proof. vm_compute;reflexivity. Qed.

Local Lemma YlGX {F}(s t:state 64 F):
forallb(YaE YbyI YbQ1)(functions guestAst)=true ->
code s=Yi ->reached YbQT s YbQT t ->t=s.
Proof.
intros Closed C At.
destruct(Ya5 _ _ _ _ At)as[(_ & <-)|(body & en & Step & Rest)];[reflexivity|].
exfalso.
pose proof(Ye5 _ _ _ _ C Step)as Ce.
assert(Safe:excludes_site YbyI YbQ1 body=true).
{ unfold YbQT,Yxk in Step.
cbn[Yh guestFn_ws_get_storage panLang.body]in Step.
inversion Step;subst;[|reflexivity].
eapply Yeh;[exact Closed|exact C|eassumption|reflexivity]. }
pose proof(YaT _ _ Closed _ _ _ _ Ce Safe Rest)as No.
change(true=false)in No;discriminate.
Qed.
Local Transparent Yi.
Local Example root_reader_lookup:FLOOKUP Yi(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(Yaez,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Local Lemma YhJ7 {F} mark target(u s:state 64 F)k sh f args tail:
mark(DecCall k sh f args tail)=false ->
caller_path mark target u(DecCall k sh f args tail)s ->
exists p ls rt rv done,
entry_call s f args p ls rt /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),done) /\
shape_of rv=sh /\caller_path mark target u tail(set_var k rv(set_locals(locals s)done)).
Proof.
intros Off Path;inversion Path;subst;[congruence|].
do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|eassumption]]].
Qed.

Local Lemma YiEd(root:word 64):
lookup_code Yi(strlit "ws_storage_trie")[ValWord root]=
Some(Yvb,(FEMPTY |+ (strlit "root",ValWord root),One)).
Proof.
unfold lookup_code;rewrite cache_decl.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem YkOJ {F}(s cache:state 64 F):
code s=Yi ->
reached Yxk s Yvb cache ->
exists(entry done:state 64 F)root,
Yl entry=Yl s /\
evaluate(Yaez,entry)=(Some(panSem.Return(ValWord root)),done) /\
Ya cache(strlit "root")root.
Proof.
intros C E;destruct incoming_witness_cache as(D & Parents & Root).
destruct(Ygb Yafi(fun _=>false)Yef3 D Parents Yxk s cache Yvb
C Root eq_refl E eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Lookup & _) & ->)]);[discriminate|].
assert(Mark:YbyI site=true)
by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];exact Name).
pose proof(Yc9 _ _ _ _ _ C Site Mark)as Member.
rewrite storage_cache_call_sites in Member.
assert(SiteEq:site=YbQT)by(destruct Member as[<-|[<-|[]]];reflexivity).
subst site.
destruct storage_cache_root_prefix as(Closed & Gates & Before & Prefix & Guard & Slots).
destruct(YeWo YcKj YbyI YbQ1
Closed Yxk s YbQT caller C Before Site Mark)
as(gate & midpoint & Marked & At & GatePath).
pose proof(Yc9 _ _ _ _ _ C At Marked)as InGate.
rewrite storage_cache_gate_sites in InGate.
assert(G:gate=YdaY)by(destruct InGate as[<-|[<-|[]]];reflexivity).
subst gate.
pose proof(Yehl _ _ Gates _ s _ midpoint Prefix C At Marked)as Path.
rewrite root_reader_shape in Path.
destruct(YhJ7 _ _ _ _ _ _ _ _ _ eq_refl Path)
as(body & root_locals & rshape & val & done & (avs & _ & L & _) & Run & Typed & Tail).
pose proof(Yai _ _ _ _ _ _ _ _ _ C root_reader_lookup L)as ->.
destruct(Ye4 val Typed)as(root & ->).
pose proof(YBr _ _ _ _ _(strlit "root")Tail eq_refl)as Saved.
assert(Keep:Ya midpoint(strlit "root")root)
by(unfold Ya;rewrite Saved;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MidCode:code midpoint=Yi)by exact(YN _ _ C _ _ At).
rewrite storage_cache_gate_shape in GatePath.
destruct(Ya5 _ _ _ _ GatePath)as[(Eq & _)|(q & en & Step & Rest)];[discriminate Eq|].
pose proof(Ye5 _ _ _ _ MidCode Step)as EnCode.
inversion Step;subst.
- pose proof(YaT _ _ Closed _ _ _ _ MidCode Guard Rest)as No.
change(true=false)in No;discriminate.
- pose proof(YlGX _ _ Closed EnCode Rest)as Same;subst en.
lazymatch goal with E:evaluate(YdaZ,midpoint)=(None,caller) |- _=>
pose proof(Ybl(strlit "root")YdaZ Slots midpoint caller None E Logic.I)as Fin end.
assert(Arg:Ya caller(strlit "root")root)by(unfold Ya;now rewrite Fin).
change(strlit "ws_storage_trie"=fn /\[Var Local(strlit "root")]=args)in Here.
destruct Here as[<- <-].
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(YN _ _ C _ _ Site),YiEd in Lookup.
pose proof(f_equal(fun x=>
match x with Some(_,(fields,_))=>FLOOKUP fields(strlit "root")|None=>None end)Lookup)as Key.
change(Some(ValWord root)=FLOOKUP ls(strlit "root"))in Key.
exists(set_locals root_locals(dec_clock s)),done,root.
exact(conj eq_refl(conj Run(eq_sym Key))).
Qed.
End QbaX.

Module Qbh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbP QT QU QTI QdK QQ Qat QNg QN QaX Qav Qi3.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Lemma YjNs {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
Yll sp(globals t).
Proof.
intros M Ptr E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct(YbI _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ NoR Tail)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel I)as(args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YP _ _ _ _ Run M))in Look.
destruct(Yas6 _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YLD in Finish;subst endst.

change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Definition storage_seed f:=bool_decide(f=strlit "_decode_witness_node") || Yaq9 f || Ye5s f.
Lemma Ydbk {F} sp:@YtB(Yll sp)F storage_seed.
Proof.
intros f Q;unfold storage_seed in Q;apply orb_true_iff in Q as[Q|Q];[|exact(Ye5t sp f Q)].
apply orb_true_iff in Q as[Q|Q];[|exact(YaVj sp f Q)].
apply bool_decide_spec in Q;subst f;intros vs pc ls sh L s t v M S E.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YjNs(set_locals ls s)t sp v M S E).
Qed.

Definition Yda4:=List.map strlit["ws_get_account_optional";"ws_storage_root_of";"decode_witness_to_mpt";"ws_storage_trie";"bswap64";"u256_from_be";"ws_get_storage";"stor_lookup"].
Definition YfaR:=Eval vm_compute in fold_left Yp4 Yda4 storage_seed.
Example storage_check:arena_check YfaR(Yh guestFn_get_storage)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbQ2 {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->evaluate(Yh guestFn_get_storage,s)=(Some(panSem.Return v),t) ->Yll sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Yda4 storage_seed(Ydbk sp))as Env.
exact(Yp8 _(YSw sp)_ Env _ storage_check s t _ M Sp Run Logic.I).
Qed.
End Qbh4.

Module Qbgc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qbe QahW Qbb QY QT QzQ QU QgM FirstDirectRows Qa21 QxC Qt5 QZ Qij QQ Qa6 Qab QjK Qh7 Qao QJ Qag Qk2 QxQ Qmy Qi8 Qbf QaG QN Qaq Qar Ql2 QtW Qa3 Qaz Qby QaO Qad Qfe Qbm Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Definition Ya7Q {F}(s:state 64 F):=
exists hp bs q,Yo s hp /\w2n hp<=w2n Yy /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
Yj s bs 72=Word(Yv q) /\table_stride q=24 /\Ybb s hp q.

Lemma Ykus {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yj s tx 24=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ya7Q t.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds)
Slot M T K V Run.
destruct(Ybg _ _ _ _ YaC Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
destruct(Ybg _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))
as(us & r & vs & Er & (_ & Cell) & _).
change(Yj s tx 24=Word(Yv r))in Cell;rewrite Cell in Slot;injection Slot as <-.
change(Yj s bs 72=Word(Yv q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yv r<>Yv q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite <-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready & Apart).
destruct(Items q Q)as((Low & Width & Wide & Rep) & _).
destruct(Yoy s t hp ret M H Al Lim Run)as(Keys & stop & P & _ & Grow & Cap).
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl : List.In(strlit "bs")Ywm));exact Bs|].
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:YR bs pl rows n bo arr tx log builder fence first bs 80)
by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A & B & C).
unfold Yj in *;rewrite(Keep bs 80 _ A B C(proj1(YeZ _ _)Apart bs 80 Own));[exact Field|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Ylh s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(Ycu s hp _ _ _ _ Rep Low Wide base len Seg)as(L & Len & Top).
exact(Keep base len cell L Len Top(proj1(YeZ _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.

Local Example mark_shapes:sget(Qh7.params(strlit "htab_set"))(strlit "key")=Some One /\
sget(Qh7.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Ycxw {F}(s t:state 64 F):
Ya7Q s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Ya7Q t.
Proof.
intros(hp & bs & q & H & L & B & G & Str & Low & Width & Wide & Rep)Mem Gl D End.
exists hp,bs,q;unfold Yo,Yj in *;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ylh s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.

Lemma YlEh {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped x ->Yak x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YdxT,x)=(None,z) ->Ya7Q z.
Proof.
intros M R Run.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(call_none _ _ x z Run)as(b & ls & rt & v & y & En & Body & ->).
destruct(YaV6 x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab & T & Slot).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qt5.YaHK)as ->.
pose proof(QtW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
refine(Ycxw y(set_locals(locals x)y) (Ykus(set_locals ls(dec_clock x))y bs pl rows n bo arr tx log builder msg fence first tab key value v
R' Slot M T K V Body)eq_refl eq_refl eq_refl eq_refl).
Qed.

Lemma YgEU {F}(x z:state 64 F)v:
mapped x ->Ya7Q x ->
evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->
forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M(hp & bs & q & H & L & Bs & Cell & Str & Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(YbjZ _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b & ls & rt & rv & y & En & Body & ->).
destruct(YaV6 x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab & T & Slot).
rewrite Cell in Slot;injection Slot as <-.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qt5.YaHK)as ->.
pose proof(QtW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
destruct Ready as(Low & Width & Wide & Rep).
assert(R:Ybb(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ylh x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(YJ9(set_locals ls(dec_clock x))y hp q key value rv R H L M T K V Body).
Qed.

Lemma YkwT {F}(x y:state 64 F)p:
code x=Yi ->Ya7Q x ->Ylk(arithmetic_reader 8)p=true ->
evaluate(p,x)=(None,y) ->code y=Yi /\Ya7Q y.
Proof.
intros C Ready Check Run.
pose proof(Yf6 _(YbP 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(Ycxw x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma YhEp {F}(x y:state 64 F)dst args:
code x=Yi ->Ya7Q x ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->
code y=Yi /\Ya7Q y.
Proof.
intros C Ready Run.
destruct(YqM _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & A & L & E & ->).
rewrite C in L.
pose proof(YbP 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L
(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(Ycxw x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma Ykut {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first p args:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
lreach Yfg s p y ->YJ p(strlit "record_pre_state_read")args ->
Ya7Q y.
Proof.
intros M R Sk Order L Here.
cbn[Yfg Yh guestFn_get_storage body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b & ls & rt & v & z & En & Body & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YDB)as ->.
pose proof(Yhy s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YGJ(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v
(proj1 M)Sk Order Rc Body)as Rz.
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(Yhy z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YP _ _ _ _ Body M).
apply Yew in L;destruct L as[[E0 _]|[L|(u & Mark & L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YnX;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(YlEh x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(YP _ _ _ _ Mark Mx))as Cu.
apply Yhi in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Body2 & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me & Gl & D & B & C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(Ycxw u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply Yew in L;destruct L as[[E0 _]|[L|(next & Run & L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply YnX;[|exact L|exact Here];vm_compute;reflexivity|
match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(YhEp _ _ _ _ C U2 Run)as(C' & U') |evaluate(?prog,_)=_=>destruct(YkwT _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' & U')end;
clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(YaD7 _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> & _).
exact U2.
Qed.

Definition Yfkh {F}(s:state 64 F)(floor:N):=
forall site x args b ls rt z v,
lreach Yfg s site x ->YJ site(strlit "ws_get_storage")args ->
QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall a,floor<=w2n a ->memory z a=memory x a.

Theorem YbwU {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
scratchStart<=floor ->Yfkh s floor ->storage_read_frames s floor.
Proof.
intros M R Sk Order Low World site x f args b ls rt z v L Here[->| ->]En Body.
- pose proof(Ykut s x bs pl rows n bo arr tx log builder msg fence first site args M R Sk Order L Here)as Q.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
intros a A;exact(YgEU(set_locals ls(dec_clock x))z v Mx
(Ycxw x(set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body a(N.le_trans _ _ _ Low A)).
- exact(World site x args b ls rt z v L Here En Body).
Qed.
End Qbgc.

Module QaYJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbP Qbe Qbh4 Qbgc QahW QaQ7 QT QacU QbM4 FirstDirectRows Qt5 QdK Qij QQ QeV Qab Qd7 Qh7 Qao QJ Qag Qd1 Qis QNg QN Qa3 QJW Qaw.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition storage_quiet f:=YfaR f && Yeu f.
Example storage_cursor_checks:
YeM Ysa storage_quiet(Yh guestFn_get_storage)=true /\
YeM Ysa storage_quiet(Yh guestFn_ws_get_storage)=true /\
YeM Ysa storage_quiet(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YcbP {F}(s t:state 64 F)root sp q:
mapped s ->Yll sp(globals s) ->
YeM Ysa storage_quiet root=true ->
lreach root s q t ->Yll sp(globals t).
Proof.
intros M Ptr Test L.
refine(YeYn root s(fun x=>Yll sp(globals x))_(proj1 M)
storage_quiet _ q t Test Ptr L).
- intros x y Eq H;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Ok Here x body ls rt r z At H En Run Flow.
apply andb_true_iff in Ok as[Good Quiet].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(YcG x z f args body ls rt r(proj1 Mx)Quiet En Run Flow)as(v & ->).
destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Yda4 storage_seed(Ydbk sp))as Env.
exact(Env f Good vs body ls rt Lookup(dec_clock x)z v Mx H Run).
Qed.

Definition YIa:=Yh guestFn_ws_get_storage.
Definition YhrR f:=f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/
f=strlit "keccak256" \/f=strlit "trie_lookup".
Definition YhrJ f:=Yeu f && (arithmetic_reader 8 f ||
bool_decide(f=strlit "alloc" \/f=strlit "heap_release" \/f=strlit "rlp_decode_fully" \/YhrR f)).
Example world_checked:YeM Ysa YhrJ YIa=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YkFQ {F}(s t:state 64 F)args b ls rt v:
code s=Yi ->QJ.entry_call s(strlit "heap_release")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->memory t=memory s.
Proof.
intros C En Run.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
cbn[Yh guestFn_heap_release body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
exact(proj1(YbjZ _ _ _ _ Run)).
Qed.

Definition YhrS {F}(s:state 64 F)(floor:N):=
forall site x f args b ls rt z v,
lreach YIa s site x ->YJ site f args ->YhrR f ->
QJ.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yuy x z floor.

Theorem Yfkg {F}(s t:state 64 F)floor sp ret:
mapped s ->Yll sp(globals s) ->w2n sp<=floor ->
(forall site x args,lreach YIa s site x ->YJ site(strlit "rlp_decode_fully")args ->Y7 x) ->
YhrS s floor ->evaluate(YIa,s)=(Some(panSem.Return ret),t) ->
Yuy s t floor.
Proof.
intros M Ptr Bound Arena Leaves Run.
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
Yuy s x floor ->Yuy s y floor).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(YaAd YIa s(fun x=>Yuy s x floor)Same YhrJ _ M world_checked
_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Check Here x b ls rt r z At H En Body Flow a High.
apply andb_true_iff in Check as[Quiet Check].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(YcG x z f args b ls rt r(proj1 Mx)Quiet En Body Flow)as(v & ->).
rewrite <-(H a High).
apply orb_true_iff in Check as[Read|Other].
- now rewrite(proj1(FirstDirectRows.reader_entry x z f args b ls rt _(proj1 Mx)Read En Body)).
- apply bool_decide_spec in Other as[->|[->|[->|Leaf]]].
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
rewrite(Ya16 vs b ls rt(dec_clock x)z v Lookup(proj1 Mx)Body);reflexivity.
+ now rewrite(YkFQ x z args b ls rt v(proj1 Mx)En Body).
+ destruct(Arena site x args At Here)as(hp & fp & top & P & O).
pose proof(YcbP s x YIa sp site M Ptr(proj1(proj2 storage_cursor_checks))At)as K.
unfold Yll,scratch_key in K;rewrite(proj2(proj2 P))in K;injection K as <-.
destruct(YemZ x z(strlit "rlp_decode_fully")args b ls rt _ hp fp top(or_introl eq_refl)Mx P O En Body Logic.I)
as(_ & _ & _ & Keep).
exact(Keep a(N.le_trans _ _ _ Bound High)).
+ exact(Leaves site x f args b ls rt z v At Here Leaf En Body a High).
Qed.

Theorem YhrT {F}(s:state 64 F)sp floor:
mapped s ->Yll sp(globals s) ->w2n sp<=floor ->
(forall x z v,reached Yfg s YIa x ->Yll sp(globals x) ->
evaluate(YIa,x)=(Some(panSem.Return v),z) ->
(forall site y args,lreach YIa x site y ->YJ site(strlit "rlp_decode_fully")args ->Y7 y) /\
YhrS x floor) ->
Yfkh s floor.
Proof.
intros M Ptr Bound Sites site x args b ls rt z v L Here En Body.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YIa,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
pose proof(YcbP s x Yfg sp site M Ptr(proj1 storage_cursor_checks)L)as K.
destruct(Sites(set_locals ls(dec_clock x))z v
(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(Qh7.call_child _ _ _ _ _ _ _ Here En))K Body)as(A & W).
exact(Yfkg(set_locals ls(dec_clock x))z floor sp v Mx K Bound A W Body).
Qed.
End QaYJ.

Module Qdrh.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbFp QbMI QT QU QaK1 Qbfx QaK0 QbMK QZ QQ Qat QaC QbN QN QaX QJW Qav Qaw QaGp Q51 Qi3 QbvJ Qfx Q48 QaBQ QbRx QaHN QaFN QbRy Q8D Qaix.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

 
Inductive below_stack(hi:N)(m:word64->word_lab 64):word64->Prop:=
| below_nil:below_stack hi m(n2w 0)
| below_push:forall q prev,w2n q+88<=hi ->m q=Word prev ->
below_stack hi m prev ->below_stack hi m q.

Lemma YecT hi m q:q<>n2w 0 ->below_stack hi m q ->
w2n q+88<=hi /\exists prev,m q=Word prev /\below_stack hi m prev.
Proof. intros NZ B;inversion B;subst;[contradiction|eauto]. Qed.

Lemma Ydjv fs m m' lo top hi:
witness_chain m lo scratchEnd top fs ->below_stack hi m top ->
(forall a,lo<=w2n a ->m' a=m a) ->below_stack hi m' top.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch B Keep.
- cbn[witness_chain]in Ch;subst;constructor.
- destruct Ch as(NZ & Low & _ & _ & prev & Link & Tail).
destruct(YecT _ _ _ NZ B)as(End & p & L & Rest).
rewrite Link in L;injection L as <-.
apply(below_push _ _ _ prev End);[rewrite Keep by lia;exact Link|].
eapply IH;[exact Tail|exact Rest|intros;apply Keep;lia].
Qed.

Definition YcKX {F}(s:state 64 F)hi:=
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=hi) /\
exists top,Ya s YbF top /\below_stack hi(memory s)top.

Lemma Yimm {F}(s t:state 64 F)hp fp sp root fs:
YEq s hp fp sp root fs 1 ->evaluate(snd YmS,s)=(None,t) ->
exists q,FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\w2n q<=w2n sp.
Proof.
intros(M & Ptr & O & Top & Mode & Chain & Owners & _)E.
rewrite(YaU7 s Mode)in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
destruct(YbFk _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next & Rise & Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct Post as[(Val & Pt & _)|[(child & Val & _ & Pt & _)|(f & New & _)]].
- rewrite Val in D;rewrite(YaTU entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- rewrite Val in D;rewrite(YaTU entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- destruct New as(q & Val & NZ & Floor & Room & Pt & Ot & Fields & Ch).
rewrite Val in D.
pose proof(Ybju entry u q D Tail)as Install.
assert(T:Ya entry YbF root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_ & _ & _ & _ & B & _);exact B).
destruct(Ybge entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(_ & _ & _ & _ & G & _).
exists q;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;exact(proj2(proj2 Pt))|lia].
Qed.

Lemma YhNa {F}(s t:state 64 F)hp fp sp root fs mode hi:
YEq s hp fp sp root fs mode -> YcKX s hi ->
evaluate(snd YmS,s)=(None,t) -> YcKX t hi /\ Yuy s t hi.
Proof.
intros Config((sp0 & Ptr & Bound) & r0 & T0 & Stack)Run.
pose proof Config as(M & P & O & Top & Md & Ch & Own & Kind).
rewrite(proj2(proj2 P))in Ptr;injection Ptr as <-.
pose proof(Yaty s YbF root r0 Top T0)as <-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_ & H & L & R & _);lia).
destruct Kind as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YdSo s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(next & m & _ & Pt & _ & NewTop & _ & _ & Other & _).
destruct Ch as(NZ & Lo & Size & _ & prev & Link & Tail).
destruct(YecT _ _ _ NZ Stack)as(End & p & Lk & Rest).
rewrite Link in Lk;injection Lk as <-.
assert(Offset:w2n(root+n2w 80)%w=w2n root+80)by(rewrite Yq by lia;lia).
assert(Outside:Yuy s t(w2n root+88))by
(intros a H;apply Other;[lia|intros ->;lia]).
split;[|intros a H;apply Outside;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists root;split;[exact NewTop|].
apply(below_push _ _ _ prev End).
+ rewrite Other;[exact Link|lia|intros E;apply(f_equal w2n)in E;lia].
+ eapply Ydjv;[exact Tail|exact Rest|exact Outside].
- destruct fs as[|f fs].
+ change(root=n2w 0)in Ch;subst root;rewrite(Ybei s Md Top)in Run.
destruct(YcU _ _ _ _ Run)as(w & _ & ->).
split;[|intros a H;reflexivity].
split;[exists sp;exact(conj(proj2(proj2 P))Bound)|].
exists(n2w 0);split;[|constructor].
unfold Ya,YbF;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top.
+ pose proof Ch as(NZ & Lo & Size & _ & prev & Link & Tail).
destruct(YecT _ _ _ NZ Stack)as(End & p & Lk & Rest).
rewrite Link in Lk;injection Lk as <-.
destruct f as[|slot].
* destruct(YfWL s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia)Cap Ch Run)
as(q & L & T & Keep).
rewrite Link in L;injection L as <-.
destruct(YbYP s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia)Cap Ch Run)
as(_ & _ & _ & _ & Pt & _).
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists prev;split;[exact T|].
eapply Ydjv;[exact Tail|exact Rest|intros;apply Keep;lia].
* destruct(proj1 Own)as(br & Br & Fit).
destruct(YcgY s t hp fp sp scratchEnd br root child slot fs 0
M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(_ & _ & _ & _ & _ & Pt & _).
pose proof(Yfw8 s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as Keep.
pose proof(Yfw9 s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as L.
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
pose proof(Ydjv fs _(memory t)_ _ _ Tail Rest Keep)as Old.
unfold cursor_link in L;destruct(slot <? 15).
-- destruct L as[T K];exists root;split;[exact T|].
apply(below_push _ _ _ prev End);[rewrite K;exact Link|exact Old].
-- destruct L as(q & Eq & T);rewrite Link in Eq;injection Eq as <-;exists prev;auto.
- destruct(Yimm s t hp fp sp root fs Config Run)as(next & PtrNext & LE).
destruct(YbXl s t hp fp sp root fs M P O Top Md Ch Own Run)as(High & Cases).
pose proof(Ydjv fs _(memory t)_ _ _ Ch Stack High)as Old.
split;[|intros a H;apply High;lia].
split;[exists next;split;[exact PtrNext|lia]|].
destruct Cases as[(_ & T)|(q & T & _ & Link & Room & _)].
+ exists root;auto.
+ exists q;split;[exact T|eapply below_push;[lia|exact Link|exact Old]].
Qed.

Theorem Ykdw {F}(entry last:state 64 F)rank hi:
YW2 entry rank -> YcKX entry hi ->
witness_prefix entry last -> Yuy entry last hi.
Proof.
intros Ranked Start Trace.
assert(Inv:(exists n,YW2 last n) /\ YcKX last hi /\ Yuy entry last hi).
{ induction Trace as[|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exact Start|intros a H;reflexivity]].
- destruct IH as([n[(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)]] & Safe & Mem).
+ change(eval s(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stop in Guard;injection Guard as <-;contradiction.
+ destruct(YbmI(dec_clock s)t h fp sp root fs mode C Run)as(k & _ & Next).
destruct(YhNa(dec_clock s)t h fp sp root fs mode hi C Safe Run)as(End & Keep).
split;[exists k;exact Next|split;[exact End|]].
intros a Fit;rewrite(Keep a Fit);exact(Mem a Fit). }
exact(proj2(proj2 Inv)).
Qed.


Theorem witness_decoder_high {F} (s:state 64 F)hp fp sp a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
w2n sp<=w2n a ->
YbOs s(Yh guestFn__decode_witness_node_body)a(memory s a).
Proof.
intros M P O Fit;apply YfMs.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YbOs.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st)end.
assert(Rank:YW2 entry(Ynk(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(YbPq _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(YbPq _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Safe:YcKX entry(w2n sp)).
{ split;[exists sp;exact(conj(proj2(proj2 P))(N.le_refl _))|].
exists(n2w 0);split;[unfold entry,Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]. }
pose proof(Ykdw entry u _ _ Rank Safe Path a Fit)as Kept.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact Kept.
Qed.

Lemma YjKd {F} (s:state 64 F)hp fp sp a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
w2n sp<=w2n a ->YbOs s(Yh guestFn__decode_witness_node_mpt)a(memory s a).
Proof.
intros M P O Fit v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & T & ->).
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply YLD in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(witness_decoder_high entry hp fp sp a M P O Fit _ _ Run)end.
Qed.

Lemma YlP8 {F} (s t:state 64 F)hp fp sp v a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(YjKd entry hp fp sp a M Ptr Ord Fit _ _ Run)as Kept end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbI _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ NoR Tail)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel I)as(args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YP _ _ _ _ Run M))in Look.
destruct(Yas6 _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YLD in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End Qdrh.

Module Qdri.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qdrh QT QU QaK1 QbVZ QbMK QZ QaF QfZ QaP QQ Qat QaC QaY Qbjp QbN QsL QN QaX Qav Qaw QaGp Q51 Qi3 QbvJ Qfx QcE Qae QbqF QaD0 QaHO Qcp7 QaHN QpH QaFN QhD QbRy Q8D Qaix.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition Yf6W {F} (s:state 64 F) := Ya s go_key(n2w 0) /\
Ya s Yhp(n2w 0) /\ exists c,Ya s(strlit "result")c /\ w2n c+32<=scratchStart.
Lemma YiF7 {F} (s t:state 64 F)hp fp sp root fs mode:
YEq s hp fp sp root fs mode ->Ya s go_key(n2w 1) ->
evaluate(snd YmS,s)=(None,t) -> Ya t go_key(n2w 1) \/ Yf6W t.
Proof.
intros C Go Run;pose proof C as(_ & _ & Ord & Top & Md & Ch & _ & Cases).
destruct Cases as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- left;rewrite(YbYs s Md)in Run;unfold Ya;rewrite(Ybl go_key YbjR eq_refl s t None Run I);exact Go.
- destruct fs as[|f fs].
+ change(root=n2w 0)in Ch;subst root;rewrite(Ybei s Md Top)in Run.
destruct(YcU _ _ _ _ Run)as(w & [= <-] & ->);right.
unfold Yf6W,Ya,Yhp,go_key in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|destruct Ord as(_ & Bound & _);lia]]].
+ left;rewrite(Yavr s root Md Top(proj1 Ch))in Run;unfold Ya;rewrite(Ybl go_key YaKi eq_refl s t None Run I);exact Go.
- left;rewrite(YaU7 s Md)in Run;unfold Ya;rewrite(Ybl go_key YbdC eq_refl s t None Run I);exact Go.
Qed.
Theorem Yk2u {F} rank(s t:state 64 F)hp a:
YW2 s rank ->heap_mark s hp ->Ya s go_key(n2w 1) ->
scratchStart<=w2n a ->evaluate(witness_scan,s)=(None,t) ->
exists child next,Ya t(strlit "result")child /\ a<>(child+n2w 24)%w /\
heap_mark t next /\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Fit E.
destruct Ranked as[(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)].
- pose proof(Yaty s _ _ _ Go Stop)as Eq;discriminate.
- assert(H:heap_mark s h)by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as <-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
change(eval s(fst YmS))with(eval s(Cmp NotEqual(Var Local go_key)(panLang.Const(n2w 0))))in E.
cbn[eval]in E;rewrite Go in E;cbn[word_cmp ValWord]in E.
destruct(clock s=?0)eqn:NoClock;[discriminate E|].
destruct(evaluate(snd YmS,dec_clock s))as[[res|]u]eqn:B.
+ pose proof(YcFU _ _ _ B)as Ok;destruct res;try contradiction;discriminate E.
+ destruct(Yed9(dec_clock s)u hp fp sp root fs mode C B)as([next[U Rise]] & _).
destruct(YiF7(dec_clock s)u hp fp sp root fs mode C Go B)as[On|(Off & Md & child & Res & Room)].
* destruct(YbmI(dec_clock s)u hp fp sp root fs mode C B)as(k & Lt & R).
destruct(IH k Lt u t next R U On Fit E)as(child & final & Result & Other & End & More).
exists child,final;repeat split;assumption || lia.
* change(evaluate(witness_scan,u)=(None,t))in E;rewrite(YcCu u Off)in E;injection E as <-.
exists child,next;repeat split;[exact Res|intros Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(assert(scratchStart<=dimword 64)by(vm_compute;discriminate);lia);lia|exact U|exact Rise].
Qed.
Theorem YinP {F} (s:state 64 F)hp fp sp a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
scratchStart<=w2n a ->
YbOr s(Yh guestFn__decode_witness_node_body)hp a.
Proof.
intros M P O Fit;apply YfMr.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YbOr.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st)end.
assert(Rank:YW2 entry(Ynk(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(YbPq _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(YbPq _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Go:Ya entry go_key(n2w 1))by(unfold entry,go_key,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yk2u _ entry u hp a Rank(proj1 P)Go Fit L)as(child & next & Res & Other & Ptr & Rise).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Res in E;destruct(_<=?_)in E;[injection E as <- <-|discriminate].
exists child,next;repeat split;assumption || reflexivity.
Qed.
Lemma YjKa {F} (s:state 64 F)hp fp sp a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
scratchStart<=w2n a ->YbOr s(Yh guestFn__decode_witness_node_mpt)hp a.
Proof.
intros M P O Fit v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & T & ->).
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(YinP entry hp fp sp a M P O Fit _ _ Run)as(child & next & Val & Other & Ptr & Rise)end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_ => destruct(Yak5 st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(-> & ->)end.
exists child,next;repeat split;assumption || reflexivity.
Qed.

Lemma YlP6 {F} (s t:state 64 F)hp fp sp v a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
scratchStart<=w2n a ->exists child next,v=ValWord child /\ a<>(child+n2w 24)%w /\ heap_mark t next /\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(Ya1T _ _ _ _ _ _ _ _ _ _ _ T)as(vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(YjKa entry hp fp sp a M Ptr Ord Fit _ _ Run)as(child & next & Val & Other & Hp & Rise)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbI _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ NoR Tail)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel I)as(args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YP _ _ _ _ Run M))in Look.
destruct(Yas6 _ _ _ _ _ _ _ Look Ran)as[G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_ => destruct(Yak5 st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Finish)as(-> & ->)end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
Lemma YjgG {F} (s t:state 64 F)hp fp sp root a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "nd")root -> scratchStart<=w2n a -> a<>(root+n2w 24)%w ->
evaluate(YeBt,s)=(None,t) -> memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & u & [= <-] & L & Run & Body & ->).
rewrite(proj1 M)in L.
destruct(YAB(n2w 32)pc ls rt(dec_clock s)z hp fp sp v(proj1 M)P O L Run)
as(-> & Room & Pt & Ot & Mem).
destruct(Ya3 _ _ _ _ Body)as(mid & Copy & Store).
set(start:=set_var(strlit "h") (ValWord hp) (set_locals(locals s)z))in *.
assert(H:Ya start(strlit "h")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=Yi)by exact(proj1(YP _ _ _ _ Run M)).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
destruct(copy_call_range start mid(Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32))hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yaa hp(n2w 32)));lia)Copy)as(Loc & Preserve).
assert(R':Ya mid(strlit "nd")root)by(unfold Ya;rewrite Loc;exact R).
assert(H':Ya mid(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbE mid u _(Var Local(strlit "h"))_ _(Ybc _ _ _ _ R')H' Store)as(_ & _ & Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by(right;destruct Ot as(_ & Bound & _);lia).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma YhS3 {F} (s t:state 64 F)hp fp sp root a v :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "nd")root -> scratchStart<=w2n a -> a<>(root+n2w 24)%w ->
evaluate(Seq Ybb7(panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall(u z:state 64 F)w,evaluate(Ybb7,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(Yih Ybb7 eq_refl _ _ _ R). }
destruct(Ydl _ _ _ _ _ Fall E)as(mid & Prefix & Ret).
apply YLD in Ret;subst t;change(memory mid a=memory s a).
unfold Ybb7 in Prefix;rewrite evaluate_eqn in Prefix;cbn[evaluate_body]in Prefix.
destruct(eval s _)as[[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(YjgG s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as <-;reflexivity.
Qed.

Theorem YkjE {F} (s t:state 64 F)hp fp sp v a :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M P O E Fit.
assert(HighAddr:scratchStart<=w2n a)by(destruct O as(_ & _ & B & C & _);lia).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite(proj1 M)in L.
assert(Pre:QsL.framed s(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(Yb3C _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y12 _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _ <-.
exact(proj2(proj2(proj2(proj2 Post)))a Fit).
- destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(Ya3v _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ya8 _ _ _ _ _ _ _ _ Decode)as(vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(Yan1:=entry)in R2 end.
pose proof(YlP8 Yan1 parsed hp fp sp nd a M1 P1 O1 R2 Fit)as Keep.
destruct(YlP6 Yan1 parsed hp fp sp nd a M1 P1 O1 R2 HighAddr)as(root & next & -> & Other & H & Rise).
destruct(Ydfd Yan1 parsed hp fp sp _ M1 P1 O1 R2)as(h & Pt & Ot).
unfold heap_mark in H;rewrite(proj1 Pt)in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Nd:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YhS3 start u2 h fp sp root a v(YP _ _ _ _ R2 M1)Pt Ot Nd ltac:(lia)Other Cache)as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(High a Fit).
Qed.
End Qdri.

Module QcsG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb9P QaQ3 QcX QxQ Qcb Qdri Qar Qbe Qag FirstDirectRows QQ Qaw QDY Qaff QlG QaB QgM QJW QN QZ QT Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yfbo {F}(e t:state 64 F)hp fp sp ws item v:
mapped e ->YaL e hp fp sp ->YbK hp fp sp ->
sourceBase<=w2n ws ->YbR e hp ws item ->
evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
Yuy e t(w2n sp).
Proof.
intros M P O Ws Cache Run a High.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(Ybp8 _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(Yv item))e)in *.
destruct(Y8W _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Yf6(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
subst t u;change(memory u1 a=memory e a).
rewrite(f_equal fst Du:memory u1=memory n1);rewrite(f_equal fst Mn1:memory n1=memory e);reflexivity.
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _ |-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as <-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Y8W _ _ _ _ _ n1 last v Tail1)as(b2 & ls2 & rt2 & nv & mid2 & last2 & En2 & G2 & Edge2 & Tail2 & Elast).
destruct(Ydi n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2 & Eb2 & _ & _);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in *.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaL e2 hp fp sp)by(unfold YaL in *;rewrite Ge2;exact P).
assert(Cache2:YbR e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YcNJ e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop & Pstop & Span & CacheM).
pose proof(YP _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in * end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaB _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3 & Dc & Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & Eu3).
destruct(Ydi n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot & Eb3 & Eot & Hot);subst b3.
destruct(Ydi n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok & _ & Eok & Hok).
destruct(Ydi n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov & _ & _ & Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yv item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
cbn[eval lookup_kvar]in Eot;rewrite Lt in Eot;injection Eot as <-.
set(e3:=set_locals ls3(dec_clock n2))in *.
assert(Me3:mapped e3)by exact Mm2.
destruct(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM)as(_ & _ & _ & _ & Ready).
assert(Bound:w2n Yy<=w2n a)by
(change(scratchStart<=w2n a);destruct O as(_ & _ & Fp & Sp & _);lia).
pose proof(YJ9 e3 z3 stop item ok ov v3
(YaO e3 stop item Ready)Pstop(proj2 Span)
Me3 Hot Hok Hov Run3 a Bound)as Keep.
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Yf6(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YP _ e3 _ _ Run3 Me3)))Rt)as Dr end.
subst t u last u3.
change(memory last2 a=memory e a);rewrite(f_equal fst Dr:memory last2=memory(set_locals(locals n2)z3)).
change(memory z3 a=memory e a);rewrite Keep.
change(memory mid2 a=memory e a);rewrite(YkjE e2 mid2 hp fp sp nv a Me2 P2 O G2 High).
exact(f_equal(fun m=>m a)(f_equal fst Mn1:memory n1=memory e)).
Qed.
End QcsG.

Module Qbgd.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat QaC QbL Qae QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qao6 QbD QaX Qap Qhj Qdr Qav Qne Qee Qbc.
Import Parameters.

Import QcTs QcB7.
Definition outside_header(frame:heap_assertion)(base:word 64)(size:N):=
forall a,cells frame a ->w2n a < w2n base \/ w2n base+size<=w2n a.

Definition Ya9o {F} (header:mlstring)size names p:=
forall(s t:state 64 F)base hp ret frame,
code s=Yi ->Ya s header base ->YBo names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
outside_header frame base size ->holds frame(memory s) ->holds frame(memory t).

Lemma Yk7N {F} header size names key e p:
key<>header ->@Ya9o F header size(key::names)p ->
@Ya9o F header size names(Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(YgV8 _ _ _ _ _ _ Run)as(w & u & Tail & Mem);rewrite Mem.
apply(Next(set_var key(ValWord w)s)u base hp ret frame C
(YcoB _ _ _ _ _ Diff Pointer) (YbPk _ _ _ _ Scalars)Hp Floor Limit Tail Below Saved).
Qed.
Lemma Yk7L {F} header size names key args p:
key<>header ->@Ya9o F header size(key::names)p ->
@Ya9o F header size names(DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybbj _ _ _ _ s t ret C Run)as(fresh & bytes & alloc & u & H & Fit & High & M & Ca & G & Arg & Tail & ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc)in *;set(entry:=set_var key(ValWord hp)v)in *.
change(holds frame(memory u)).
apply(Next entry u base(Yaa hp bytes)ret frame Ca
(YcoB _ _ _ _ _ Diff Pointer) (YbPk _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(Yaa hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma Yk7P {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@Ya9o F header size names p ->
@Ya9o F header size names(Seq(Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(Yc7S _ _ _ Scalar Names)as(v & V).
assert(A:eval s(Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w))by exact(Ybc s header base off Ptr).
destruct(Ydl _ _ _ _ _(YlT(Store(Op Add[Var Local header;Const off])e)eq_refl)Run)
as(u & Store & Tail).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord flatten mem_stores]in Store;unfold mem_store in Store.
destruct(classical_dec _)in Store;[injection Store as <-|discriminate Store].
set(u:=set_memory(combin.UPDATE(base+off)%w v(memory s))s)in *.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt Yy);lia].
Qed.
Lemma Yk7O {F} header size names e:@Ya9o F header size names(panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _ <-;exact Hold.
Qed.

Lemma Yk7M {F} header size names key g(constant:word 64)p:
key<>header ->@Ya9o F header size names p ->
@Ya9o F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try discriminate Run.
destruct(negb _)in Run.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate].
assert(Scalars:YBo names(set_var key(ValWord constant)s)).
{ intros k In;apply(YbPk names key s constant Names k);right;exact In. }
exact(Next(set_var key(ValWord constant)s)t base hp ret frame C
(YcoB _ _ _ _ _ Diff Ptr)Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip)in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.

Lemma Yk7x {F} header names bytes tail(s t:state 64 F)hp ret frame:
@Ya9o F header(w2n bytes)names tail ->
code s=Yi ->YBo names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp(w2n bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(Ybbj _ _ _ _ s t ret C Run)
as(base & size & mid & fin & H & Fits & Hi & Mem & Code & G & Args & Tail & ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size])in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid)in *;set(entry:=set_var header(ValWord hp)v)in *.
change(holds frame(memory fin)).
apply(Frame entry fin hp(Yaa hp bytes)ret frame Code);try assumption.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(YbPk names header v hp Names k);right;exact In.
- unfold entry,v;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
Lemma Yk7K {F}:
@Ya9o F(strlit "t") (w2n YcDk)[strlit "key_len";strlit "cap"]YbZB.
Proof.
cbv[YbZB Yh guestFn_htab_new body].
repeat first[solve[apply Yk7O]|
apply Yk7M;[discriminate|]|
apply Yk7N;[discriminate|]|
apply Yk7L;[discriminate|]|
apply Yk7P;[vm_compute;discriminate || reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem Yf1P {F} (s t:state 64 F)hp key_len cap ret frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->Ya s(strlit "key_len")key_len ->Ya s(strlit "cap")cap ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp(w2n YcDk) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(Yk7x(strlit "t") [strlit "key_len";strlit "cap"]YcDk YbZB s t hp ret frame
Yk7K C);try assumption.
intros k[<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End Qbgd.

Module Qap1.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import QeQ Qco QpO QfL Qe2 QkX Qav Qiu.
Import list.
Import extra.
Local Opaque evaluate Yi.
Definition YbrJ(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "written");e;Const(n2w 1)].

Theorem YcQG {F}(s t:state 64 F)tab stop e:
mapped s ->Ya s(strlit "written")tab ->Yyf s tab stop 20 24 ->
evaluate(YbrJ e,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\Yo t stop /\
YHO t stop tab 20 24(Yvl YzC tab 24) /\
forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory t a=memory s a.
Proof.
intros M W(Hp & Al & Size & New)Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(QbD.Ye4 val(eq_sym Shape))as(k & ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(T:Ya en(strlit "t")tab /\Ya en(strlit "key")k /\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T & K & V).
destruct(YbZc en u tab stop 20 24 YzC k(n2w 1)rv New ltac:(intros b len H;contradiction)Hp(proj2 Size)M T K V Body)
as(Ptr & Ready & _).
destruct New as(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep).
assert(Ix:w2n(n2w 1:word 64)<=2*half)by(change(1<=2*half);lia).
assert(Pos:w2n(n2w 0:word 64)<2*half)by(change(0<2*half);lia).
pose proof(proj1(YaGW en u tab _ 20 24 ks ns ord _ _(Word(n2w 1))rv M T V Empty Head Ix Pos Lay Body))as G.
split;[exact G|split;[reflexivity|split;[exact Ptr|split;[exact Ready|]]]].
intros addr Outside;apply(Ya3V en u tab _ 20 24 ks ns ord _ _(Word(n2w 1))rv M T V Empty Head Ix Pos Lay Body).
unfold Y1C;lia.
Qed.
End Qap1.

Module Qao0.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Theorem YhFu {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->Yo s hp ->sourceBase<=w2n hp ->
Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 8) ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
rv=ValWord hp /\(exists stop,Yyf t hp stop 20 24) /\ scan t /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own H Low K C Run.
pose proof(proj1(proj1 Gr))as(h & os & fs & warm & Ptr & A & Hi & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Y4k s t hp 20 24 4 rv M H Low Hi A ltac:(vm_compute;reflexivity)K C Run)
as(Id & top & New).
pose proof New as(End & Al & Size & _).
pose proof(Yafw s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact Id|split;[now exists top|split;[|intros a[Before|After];[exact(Keep a Before)|]]]].
2:{ exact(Yf1P s t hp _ _ rv(Yij a(memory s a)) (proj1 M)H Hi K C Run(fun x Eq=>or_intror(eq_ind_r(fun y=>w2n hp+88<=w2n y)After Eq))eq_refl). }
refine(Yad5 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp top 48
ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H End Al ltac:(lia)_ D B _).
- intros key InK;pose proof((proj1(forallb_forall _ _))YcUl key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yao key _ Closed(_,s)(proj1 M)Checked _ _ Run).
- intros a Fit _;exact(Keep a Fit).
Qed.

Import list.
Import extra.
Definition Y9O:list(exp 64):=[Const(n2w 20);Const(n2w 8)].

Local Opaque evaluate Yi.
Lemma YbCv {F}(s:state 64 F)p ls rt:
code s=Yi ->QJ.entry_call s(strlit "htab_new")Y9O p ls rt ->
p=Yh guestFn_htab_new /\Ya(set_locals ls(dec_clock s))(strlit "key_len")(n2w 20) /\
Ya(set_locals ls(dec_clock s))(strlit "cap")(n2w 8).
Proof.
intros C(vs & Args & Look & _).
cbn[Y9O extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite C in Look. rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as P L R. subst p ls rt.
split;[reflexivity|split];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Theorem YhFt {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan(set_locals ls(dec_clock s)) ->owns fence(w2n first-w2n fence) ->
QJ.entry_call s(strlit "htab_new")Y9O p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists hp stop,Yo s hp /\rv=ValWord hp /\Yyf t hp stop 20 24 /\scan t /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own Enter Run.
destruct(YbCv s p ls rt(proj1 M)Enter)as(-> & K & C).
pose proof(proj1(proj1 Gr))as(hp & os & fs & warm & Ptr & _).
destruct(Yc7y _ bs tx msg fence first owns(proj1(proj1 Gr)))
as(h & row & d & ac & sc & H & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Ycu _ hp _ _ _ _ Rep Base Wide(Yv row)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
match type of Run with evaluate(_,?en)=_ =>
destruct(YhFu en t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv
M Gr Own Ptr ltac:(lia)
K C Run)as(Id & (stop & New) & Scan & Keep)end.
exists hp,stop;exact(conj Ptr(conj Id(conj New(conj Scan Keep)))).
Qed.
End Qao0.

Module Q3N.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import Qao0 QtS Qj6 Qjn.
Local Opaque evaluate Yi.
Local Example constructor_safe:evm_safe_callee 4(strlit "htab_new")=true.
Proof. vm_compute;reflexivity. Qed.

Definition YaFv {F}(s t:state 64 F):=
forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.

Theorem Yfr3 {F} root(start s t:state 64 F)key q raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
let binding:=DecCall key One(strlit "htab_new")Y9O q in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->reached root start binding s ->
evaluate(binding,s)=(Ydq raised ret,t) ->
exists hp stop next last,Yo s hp /\Ya next key hp /\Yyf next hp stop 20 24 /\scan next /\
reached root start q next /\evaluate(q,next)=(Ydq raised ret,last) /\Yl t=Yl last /\
YaFv s next /\(forall k,k<>key ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan binding M Seed Own At Run.
destruct(Ya4j raised root start s t key One _ _ q ret(proj1 M)
(YmM 4 _ constructor_safe)At Run)as(vs & p & ls & rt & val & mid & last & Args & Look & Call & E & Next & Tail & Frame).
assert(Tick:clock s<>0).
{ intro Z;unfold binding in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;destruct raised;discriminate. }
assert(Ent:QJ.entry_call s(strlit "htab_new")Y9O p ls rt)by(exists vs;auto).
set(en:=set_locals ls(dec_clock s))in *.
assert(Same:forall(x y:state 64 F),mapped x ->memory y=memory x ->globals y=globals x ->
memaddrs y=memaddrs x ->be y=be x ->scan x ->scan y).
{ intros x y Mx Mem G D B;exact(Yyt x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mx Mem G D B Own). }
destruct(YhFt s mid bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt val
M(Same s en M eq_refl eq_refl eq_refl eq_refl Seed)Own Ent E)as(hp & stop & H & -> & New & Gr & Keep).
set(next:=set_var key(ValWord hp)(set_locals(locals s)mid))in *.
exists hp,stop,next,last;split;[exact H|split].
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split;[exact New|split;[exact(Same mid next(YP _ en _ _ E M)eq_refl eq_refl eq_refl eq_refl Gr)|]].
split;[exact Next|split;[exact Tail|split;[exact Frame|split]]].
+ destruct(YbCv s p ls rt(proj1 M)Ent)as(-> & _).
intros k I;pose proof((proj1(forallb_forall _ _))YcUl k I)as Q.
apply Bool.andb_true_iff in Q as[A B];exact(Yao k _ A(_,en)(proj1 M)B _ _ E).
+ split;[|exact Keep].
intros k Ne;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Q3N.

Module QDi.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import QeQ Qco QpO QfL Qe2 QkX Qav Qiu.
Import list.
Import extra.
Import Qap1 Q3N QbT Qdk QYV Qaoe QfS Qb7 Qiz Qbw.
Local Opaque evaluate Yi.
Definition Yl3:word 64:=n2w 88.
Definition YauB {F}(s:state 64 F)tab:=YVh s Yl3 tab 20 24.
Lemma YdJ4 {F}(s:state 64 F)tab stop:
Yo s stop ->aligned 3 stop ->w2n stop<=w2n Yy ->sourceBase<=w2n tab ->
YHO s stop tab 20 24(Yvl YzC tab 24) ->YauB s tab.
Proof.
intros Hp Al Hi Base(ks & ns & ord & half & pos & next & _ & Ready & Range & Count & Min & Ak & An & Ao & End).
apply(YeOr s stop Yl3 tab 20 24);try assumption.
exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End)))))))].
intros b len(-> & ->);pose proof Ready as(((Ranges & KeyStart & KeyEnd & _) & _) & _).
destruct Ranges as(NodeStart & NodeEnd & OrderEnd).
unfold Ynz,YS;change(w2n Yl3)with 88;change sourceBase with 2701131776 in Base;lia.
Qed.
Theorem Yebu {F}(s t:state 64 F)tab ptr e:
mapped s ->Ya s(strlit "written")tab ->eval s e=Some(ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
YauB s tab ->evaluate(YbrJ e,s)=(None,t) ->
YauB t tab /\ YaFv s t /\ locals t=locals s /\
(exists hp top,Yo s hp /\Yo t top /\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/ w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M W Key Lower Upper State Run.
assert(Fit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
assert(Cover:forall a,Yct ptr 20 a ->YA Yl3(w2n tab-w2n Yl3)a).
{ intros a(j & J & ->);unfold YA;rewrite(Ynn ptr 20 j Fit J);change(w2n Yl3)with 88;
change sourceBase with 2701131776 in Lower;pose proof(N.div_mod(w2n ptr+j)8 ltac:(discriminate));
pose proof(N.mod_lt(w2n ptr+j)8 ltac:(discriminate));lia. }
destruct(Ydcj s t(strlit "written")e Yl3 tab ptr 20 24 3 M Run W Key ltac:(lia)
(YbS8 _(or_introl eq_refl))eq_refl ltac:(lia) (N.le_refl 88)ltac:(change(w2n Yl3)with 88;change sourceBase with 2701131776 in Lower;lia)
Fit Cover State)as(St & Low & Grow & Loc & Dom & Byte & Code & Names).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W,Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as P L R;subst p ls rt.
match type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(T:Ya en(strlit "t")tab /\Ya en(strlit "key")ptr /\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T & K & V).
split;[exact St|split].
- intros k InK;destruct InK as[<-|[<-|[<-|[<-|[]]]]];try(apply Names;unfold Yhc;cbn[List.In];tauto).
apply(YaKP en u rv(proj1 M)Body);unfold Yv2;cbn[List.map List.In];tauto.
- split;[exact Loc|split;[exact Grow|]].
intros a[Below|High].
+ destruct(N.le_gt_cases 88(w2n a))as[InRange|Out].
* apply Low;unfold YA;change(w2n Yl3)with 88;lia.
* assert(Bad:~memaddrs en a).
{ change(~memaddrs s a);rewrite(proj2 M);intros Inside;pose proof(proj1(YBS a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia. }
exact(Ydya en u _ _ a(proj1 M)Bad(YbD0 _ _ _ _ Fn)Body).
+ destruct State as(hp & ar & H & Al & Lim & Ct & Sep).
destruct Ct as(Min & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Range & Count)]).
* apply(Ya3V en u tab(n2w 1)20 24(array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (YcT ar) (Word(n2w 1))rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia)ltac:(change(0<2*array_half ar);lia)Lay Body);unfold Y1C;lia.
* pose proof Ready as(((Ranges & _) & _) & _);destruct Ranges as(Lo & Mid & Hi).
exact(YbMB en u tab hp _ _ _ pos 20 24 _ next(Word(n2w 1))ptr rv Ready(proj1 Range)(proj2 Range)
ltac:(lia)ltac:(change(2<=2*array_half ar);lia)H ltac:(lia)Lim M T V K(YbS8 _(or_introl eq_refl))Body a High).
Qed.
End QDi.

Module Qzv.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qiu QDi QbI Qar Qbx QcV Qa4 Qaq Qdk Qad Qae QZ.
Open Scope N_scope.
Definition auth_row tab a:=Build_table_instance tab 20 3 a.
Definition Yh0 {F}(s:state 64 F)written second:=
exists hp a b,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
YdC s hp(Yr7 Yl3 written) [auth_row written a;auth_row second b].

Theorem Yacg {F}(s:state 64 F)written second stop:
sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ s Yl3 written 20 24 second ->Yyf s second stop 20 24 ->
Yh0 s written second.
Proof.
intros Base Order(hp & a & H & Al & Max & First & Apart & End)New.
pose proof(created_state s Yl3 second stop 20 24 New ltac:(change(w2n Yl3)with 88;change sourceBase with 2701131776 in Base;lia))
as(hp2 & b & H2 & _ & _ & Second & _).
unfold Yo in H,H2;rewrite H in H2;injection H2 as <-.
set(x:=auth_row written a);set(y:=auth_row second b);exists hp,a,b;split;[exact H|split;[exact Al|split;[exact Max|]]].
change(YdC s hp(Yr7 Yl3 written)[x;y]).
assert(Wid:YkQ 20)by exact(YbS8 _(or_introl eq_refl)).
assert(Wide:8<=24)by lia.
assert(B2:sourceBase<=w2n second)by lia.
assert(X:Yay s hp x)by exact(conj Base(conj Wid(conj Wide First))).
assert(Y:Yay s hp y)by exact(conj B2(conj Wid(conj Wide Second))).
assert(Ax:Yat(Yr7 Yl3 written)x).
{ apply(proj2(YeZ _ _));intros d k(-> & ->);exact Apart. }
assert(Lo:w2n Yl3<=w2n written)by(change(w2n Yl3)with 88;change sourceBase with 2701131776 in Base;lia).
assert(Ay:Yat(Yr7 Yl3 written)y).
{ intros d k c len(-> & ->)Seg;left;pose proof(proj1(Yc1 s hp y c len Y Seg))as Low;change(w2n second<=w2n c)in Low;lia. }
assert(XY:Yat(YV x)y).
{ intros d k c len Sd Sc;left;pose proof(End d k Sd);pose proof(proj1(Yc1 s hp y c len Y Sc))as Low;change(w2n second<=w2n c)in Low;lia. }
split.
- intros z[<-|[<-|[]]];auto.
- intros z v[<-|[<-|[]]][<-|[<-|[]]]Ne;try contradiction;auto using YCx.
Qed.

Theorem Yvn {F}(s t:state 64 F)written second hp top:
Yh0 s written second ->Yo s hp ->Yo t top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n written<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n written<=w2n second ->Yh0 t written second.
Proof.
intros(h & a & b & H & A & Cap & Gr)Hp Top Al Sz Dom Byte Mem Order.
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exists top,a,b;split;[exact Top|split;[exact Al|split;[lia|]]].
apply(YwA s t hp top _ _ Gr(proj1 Sz)Dom Byte).
intros row d k cell Row Seg(Lo & Hi);pose proof(proj1(proj1 Gr row Row))as Ready.
destruct(Yc1 s hp row d k Ready Seg)as(Low & End).
apply Mem;[|lia];destruct Row as[<-|[<-|[]]];cbn[auth_row Yv]in Low;lia.
Qed.

Lemma YvM {F}(s:state 64 F)written second hp:
Yh0 s written second ->Yo s hp ->w2n written+88<=w2n hp.
Proof.
intros(h & a & b & H & A & Cap & Gr)Hp;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exact(proj2(Yc1 s hp(auth_row written a)written 88
(proj1(proj1 Gr _(or_introl eq_refl)))(or_introl(conj eq_refl eq_refl)))).
Qed.
End Qzv.

Module Qayy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi QgM Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmy QhU QaG QmD Qag Qac QlG QN QJ Qk2 Qe0 Qaf.
Import lemmas.
Import QarM QaR Qbm Qa9 QaI QaO QaT QaA Qaqq Qm7 Qpp QtS Qcr.

Import QYx QbO QcA QiB QaN Qcu Qao QqG QfC Qf1 QaS Qdw Qax Qbi Qf9 Qis Qa3 Qab Qaa QJ.

Definition Yu9:=Yh guestFn_ws_get_account_optional.
Example witness_frontier_checks:
YjK[]Yu9=true /\ YhO Yu9=true /\
excludes_site YlV Yl9 Yu9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YhqJ {F}(s t:state 64 F)hp out:
code s=Yi ->base_addr s=n2w sourceBase ->Yo s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(Yu9,s)=(out,t) ->Y5D out ->
exists top,Yo t top /\ aligned 3 top /\ w2n hp<=w2n top<=w2n Yy.
Proof.
intros C Base H Low A Cap Run Resume.
destruct witness_frontier_checks as(Marks & Pure & No).
assert(Init:Yf4 s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:YWD Yu9 s 0).
{ apply(Yal0 Yu9 s C Marks);intros lower Old key sh tail st Visit Bound.
exact(YakR Yu9 s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(Yvw Yu9 s 0 C Base Rel(Yu9,s) (reached_root _ _)Pure _ t Run Resume(N.le_0_l _)Init)
as(top & Top & _ & _ & Al).
assert(Floor:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YWE _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h & Ptr & Size).
rewrite Top in Ptr;injection Ptr as <-;exists top;auto.
Qed.
End Qayy.

Module QaAD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QaA QIX Qas QA6 QgW Qcj QY QT QzQ Qa2 QsA Qdl FirstDirectRows QxC QFB QLJ Qt5 Qy3 QEK QAK QZ Qap QkV QlZ Qij QD8 QQ Qa6 Qgr Qat QaC QjK Qao QbA Qi8 Qbwp Qbf QaG QN Qaq QwO Qar Ql2 Qa3 Qaz Qby QDy QaO QeE Qcd Qav Qae QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Import QYI QjB.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x /\Yak x bs pl rows n bo arr tx log builder msg fence first /\
(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) /\Ybf x ev msg.
Hypotheses(M:mapped h)(Rh:Yak h bs pl rows n bo arr tx log builder msg fence first)
(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:YG ev)(Links:Ybf h ev msg)
(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs)
(Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)))(Order:Yah bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):Ybf x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->Ybf y ev msg.
Proof.
intros(L1 & L2)K;unfold Ybf,Y8 in *.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)),
(K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
 
Lemma link_bounds a:link_cell a ->w2n tx<=w2n a /\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite YD0 in Hy.
intros[->|[->|[->| ->]]];rewrite Yq by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):Yak x bs pl rows n bo arr tx log builder msg fence first ->
rfq x bs pl rows n bo arr tx log builder msg fence first(YEn ev kb).
Proof. intros Rx;exact(YR7 x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(YR6 x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(YR5 x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
 
Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=Yi ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall a,~W a ->memory t a=memory x a) ->(forall a,YEn ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx & Rx & Gx & Lx)C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YaRn x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.


Lemma ev_off a k:k<=184 ->(YEn ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc]N1 N2 Q;subst a.
- destruct S as(S & _);pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_ & B);rewrite Yq in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
 
Definition cold(x:state 64 F):=exists fl a b,YeH x fl ev a b /\w2n fl<=w2n Yy /\
Yat(fun c l=>c=kb /\l=32)a /\Yat(fun c l=>c=kb /\l=32)b.
Lemma ev_high k:k<=184 ->w2n Yy<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite YD0,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) ->
(forall a,link_cell a ->~W a) ->(forall a,W a ->w2n Yy<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl & a & b & (Pa & Pb & Wa & Wb & Ra & Rb & Ap & Ca & Cb) & Fl & Ka & Kb2)D B Keep Lw Ww.
assert(L168:Y8(memory t)ev 168=Y8(memory x)ev 168)by(unfold Y8;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:Y8(memory t)ev 176=Y8(memory x)ev 176)by(unfold Y8;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,YaM x fl r ->Yat(fun c l=>c=kb /\l=32)r ->YaM t fl r).
{ intros r Row Sep;pose proof Row as((Base & Width & Wide & Contents) & _).
apply(Yed x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(Ycu x fl _ _ _ _ Contents Base Wide base len Seg)as(_ & _ & End).
unfold YA,YS in *;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|exact Kb2]].
Qed.
 
Local Definition saved(x:state 64 F)ws item:=
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Definition reads(x:state 64 F)ws item:=
Ybb9 ws item x bs pl rows n bo arr tx log builder msg fence first.
Local Definition forwards(x y:state 64 F):=forall ws item,saved x ws item ->reads y ws item.

Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z /\forwards x z.
Proof.
intros(Mx & Rx & Gx & Lx)(fl & a & b & Car & _ & _ & _)E.
pose proof(proj1 Mx)as C.
pose proof Car as(_ & Pb0 & _ & Wb0 & _).
destruct(YbI _ _ x z None E Logic.I)as(vs & p & ls & rt & v & u & _ & Lk & Run & _ & ->).
unfold lookup_code in Lk;rewrite C,Yv5 in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in *.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact(proj2 Gx).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Member:List.In b((old++fresh)++warm))by(rewrite Warm;apply in_or_app;right;cbn;auto).
pose proof(Ye2H e bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b
Layout Member ltac:(rewrite Wb0;lia))as Key.
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
pose proof(YbO4 e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(YE bs)(n2w 1)v2
Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as Ru2.
assert(Keep:forall c len,YR bs pl rows n bo arr tx log builder fence first c len ->
forall w,YA c len w ->memory u2 w=memory e w).
{ intros base0 len Own w Cell.
apply(YF4 e u2 hp b _ _ v2 w(proj1 Tb2)Hp Lim Me T K V Run2).
destruct(Bounds _ _ Own)as(Lo & Size & End).
exists base0,len;split;[exact Lo|split;[exact Size|split;[exact End|split;[|exact Cell]]]].
exact(proj1(YeZ _ b)(proj2(proj1 Gr b Member))_ _ Own). }
pose proof(YcfI e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(Yoy e u2 hp v2 Me Hp Al Lim Run2)as(Keys & _).
pose proof(YbD sk_key _(Ybw sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
assert(C2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(YbjZ _ _ _ _ Er)as(Mu & Gu & Du & Bu & Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq & oq & fq & wq & Hq & _ & LimH & _ & _ & FM & MF & FH & _).
pose proof(YsU ev Fr)as(EvHi & EvLo).
unfold YcP;cbn[set_locals].
match goal with |- sinv ?zz /\_=>
assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;
assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;
set(zv:=zz)in * end.
split.
2:{ intros ws item Input.
pose proof(Yamh x e ws item kb bs pl rows n bo arr tx log builder msg fence first Input K88 KB Order
G1 D1 B1(fun addr _ _=>U1 addr))as Start.
destruct Start as(Cache & Away & _ & ht & os & fs & ws' & Lay & Apart).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _).
destruct(YSu e ht fl ev msg os fs ws' a b _ Rows Group
(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Ews & _).
assert(Bin:List.In b ws')by(rewrite Ews;cbn;auto).
pose proof(YlKH e u2 ws item bs pl rows n bo arr tx log builder msg fence first ht os fs ws' b _ _ v2
Lay Cache(fun r I=>Apart r(in_or_app _ _ _(or_introl I)))Bin
(Apart b(in_or_app _ _ _(or_intror Bin)))Me T K V Run2 Ru2)as Post.
exact(YbDu u2 zv ws item bs pl rows n bo arr tx log builder msg fence first
Post Away Order(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu)(fun addr _=>f_equal(fun mem=>mem addr)(eq_trans Mz Mu))). }
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(Yhy u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+ rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+ rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(YE bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+ apply High;exact(ev_high 168 ltac:(lia)).
+ apply High;exact(ev_high 176 ltac:(lia)).
+ apply(Keep fence(w2n first-w2n fence)ltac:(right;split;reflexivity));unfold YA;rewrite YD0 in LimH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply(Keep fence(w2n first-w2n fence)ltac:(right;split;reflexivity));unfold YA;rewrite YD0 in LimH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[YJ]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
 
Theorem YahP(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y /\(g=strlit "get_storage" ->forwards h y) /\(g=strlit "warm_storage_key" ->cold y).
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0 & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_op_sload body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[snc E0 Hc Hg|].
destruct(Yasw h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply Yl1 in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(Yh5 x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(Yhy x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply Yew in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(YbaI x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_ & Sa)Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia.
- intros a Wa;right;exact Wa. }
apply Yl1 in L;destruct L as[[E0 _]|(v4 & _ & _ & L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(Yh5 x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(Yhy x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply Yhi in L;destruct L as[[E0 _]|(b5 & ls5 & rt5 & v5 & z5 & En5 & Run5 & _ & _ & L)];[snc E0 Hc Hg|].
assert(C4:code x4=Yi)by exact(proj1(proj1 S4)).
pose proof(Qij.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 YJT)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(YE bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(YE bs)));destruct S4 as(_ & _ & Ga & _);exact(proj2 Ga). }
destruct(YKH(set_locals ls5(dec_clock x4))z5 v5(YE bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5 & D5 & B5 & C5 & M5 & R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(P5:forall ws item,saved h ws item ->saved x5 ws item).
{ intros ws item Start.
pose proof(Yamh h x2 ws item kb bs pl rows n bo arr tx log builder msg fence first
Start K88 KB Order G1 D1 B1 ltac:(intros a Low _ _;apply M1;intros ->;pose proof(ev_high 16 ltac:(lia));lia))as P2.
pose proof(Yamh x2 x4 ws item kb bs pl rows n bo arr tx log builder msg fence first
P2 K88 KB Order G3 D3 B3(fun a _ Outside _=>M3 a Outside))as P4.
exact(Yamh x4 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first
P4 K88 KB Order G5 D5 B5(fun a _ _=>M5 a)). }
assert(S5:sinv x5).
{ destruct S4 as(Ma & Ra & Ga & La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(Yhy z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order
(Yhy x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(YE bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T & _);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma & Ra & Ga & La);destruct Q4 as(fl & a & b & Car & Fl & Ka & Kb2).
destruct(YaaA(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b
(Yhy x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)
(Yh5 x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5 & _).
exists fl,a,b;split;[exact(Yh5 z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|exact Kb2]]. }
apply Yew in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[snc E0 Hc Hg| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg.
- apply Yew in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(Ybcr x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E7)as(G7 & D7 & B7 & C7 & _ & M7).
destruct(call_leaf _ _ _ _ _ L)as(Leaf & ->).
split.
2:{ split;[rewrite Leaf in Hc;destruct Hc as[<- _];discriminate|].
intros _.
refine(cold_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 D7 B7 _ _ _).
- intros a Na;apply M7;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+ intros a Na;apply M7;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6 /\forwards h x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(Ybcr x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E)as(G6 & D6 & B6 & C6 & _ & M6).
split.
2:{ intros ws item Start.
apply(Ya2J x6 ws item kb bs pl rows n bo arr tx log builder msg fence first).
refine(Yamh x5 x6 ws item kb bs pl rows n bo arr tx log builder msg fence first
(P5 ws item Start)K88 KB Order G6 D6 B6 _).
intros a Low _ _;apply M6;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+ intros a Na;apply M6;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m & Em & Ew).
destruct(Ybcr x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))Em)as(Gm & Dm & Bm & Cm & _ & Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
assert(Sm:sinv m).
{
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+ intros a Na;apply Mm;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
destruct(wsk_sinv m x6 Sm Qm Ew)as(S & Forward).
split;[exact S|].
intros ws item Start;apply(Forward ws item).
refine(Yamh x5 m ws item kb bs pl rows n bo arr tx log builder msg fence first
(P5 ws item Start)K88 KB Order Gm Dm Bm _).
intros a Low _ _;apply Mm;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
apply Yhi in L;destruct L as[[E0 ->]|(b8 & ls8 & rt8 & v8 & z8 & _ & _ & _ & _ & L)];[split;[exact(proj1 S6)|split;[intros _;exact(proj2 S6)|rewrite E0 in Hc;destruct Hc as[<- _];discriminate]]|].
exfalso;destruct Hg as[->| ->];refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
Theorem Yca7(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y /\(g=strlit "get_storage" ->forwards h y).
Proof.
intros L H G;destruct(YahP y q g args L H G)as(S & C & _);exact(conj S C).
Qed.
Theorem sload_calls(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof. intros L H G;exact(proj1(Yca7 y q g args L H G)). Qed.
End Sload.
End QaAD.

Module QaA7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QN Qap Qcj Qpb QbQ Qcf.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaG Qazm QgW QY QA6 QlT QbA QbW Qad QaA Qar Qaaf.

Import QT Qt5 Qy3 FirstDirectRows QdN Qaz Qa6 Qby Qaq Qae Qbn QQ Qa3 Qao.
Import ListNotations.

Import QaAD.

Lemma YXX {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
QaAD.cold ev kb s.
Proof.
intros((hp & old & fresh & warm & Ptr & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _)
& (bound & R) & L)Lo Hi.
destruct(YSu s hp bound ev msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
assert(Clear:forall r,List.In r[a;b] ->Yat(fun c l=>c=kb /\l=32)r).
{ intros r In base len c width[-> ->]Seg.
assert(Own:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;split;reflexivity. }
pose proof(proj2(proj1 Group r(in_or_app _ _ _(or_intror In)))_ _ _ _ Own Seg)as Apart.
unfold YS in *;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
exists hp,a,b;split.
- destruct R as(Pa & Pb & Wa & Wb & _ & _ & Rest);exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ta(conj Tb Rest)))))).
- split;[exact Limit|split;[exact(Clear a(or_introl eq_refl))|exact(Clear b(or_intror(or_introl eq_refl)))]].
Qed.

Theorem YbQh {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b q g args:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->
sinv bs pl rows n bo arr tx log builder msg fence first ev y.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
exact(sload_calls h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))
Kb Lo Hi Sk Order Ready y q g args).
Qed.
End QaA7.

Module Qaqw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import QbXE Qt5 Qav Qaeo QaC.
Import ListNotations.


Import list.
Import QFC Qfq Qb8 QhJ Qa2 QZ Qap QLx Qxu QEj Qnf Qy3 Qmt Qla QU Qbc QY.
Local Example transient_globals:
forallb(fun k=>call_global_check k(enabled(YEu k))(Yh guestFn_set_transient_storage))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaeK {F}(x z:state 64 F)args b ls rt r:
code x=Yi ->QJ.entry_call x(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C En Run k In.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
exact(YbD k _(@Yms F k)_(proj1(forallb_forall _ _)transient_globals k In)
(set_locals ls(dec_clock x))z r C Run).
Qed.

Lemma Yi3W {F}(e x z:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->Yhd e x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
Yhd e z ev rec.
Proof.
intros Fr Gap Meter Keys Words.
pose proof(proj1(proj1 Meter))as Live.
pose proof(Ycz x ev rec Live)as Low.
apply(Yph e x z ev rec Meter).
- exact(YIs x z ev rec Fr Gap Keys(fun a H=>Words a(N.le_trans _ _ _ Low H))Live).
- intros i I;unfold Yj;apply Words.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Ywn {F} fn(e x z:state 64 F)q args p ls rt r kb:
List.In fn YFM ->code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach(Yh fn)e q x ->YJ q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->globals z=globals x /\YdA x z(w2n kb)32.
Proof.
intros In C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(YcV _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YgfC fn e x q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
assert(Quiet:Yeu(strlit "u256_to_be32")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ Cu Quiet En Run Flow)as(rv & ->).
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:Ya entry YNh kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaSo entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl & W).
exact(conj Gl W).
Qed.
End Qaqw.

Module Qa6V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import QbXE Qt5 Qav Qaeo QaC.
Import ListNotations.


Import QaQ8 Qdl Qae QlZ Qij Qbe Qad QbL Qat QaB Qro QdP QxD Qag.
Import lemmas.

Lemma YaLE {F}(e s t:state 64 F)g yes no ret:
lreach Yzj e(Seq(If g yes panLang.Skip)no)s ->
evaluate(Seq(If g yes panLang.Skip)no,s)=(Some(panSem.Return ret),t) ->
(lreach Yzj e yes s /\ evaluate(yes,s)=(Some(panSem.Return ret),t)) \/
(lreach Yzj e no s /\ evaluate(no,s)=(Some(panSem.Return ret),t)) \/
(exists u,evaluate(yes,s)=(None,u)).
Proof.
intros L Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g yes panLang.Skip,s))as[[r|]u]eqn:I in Run.
- injection Run as -> ->;left.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L(l_seql _ _ _))(l_branch g yes panLang.Skip s w G))as Ly.
destruct(negb _)in I,Ly;[auto|rewrite evaluate_eqn in I;discriminate].
- right;pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ I))as Ln.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb _)in I;[right;now exists u|rewrite evaluate_eqn in I;injection I as <-;auto].
Qed.

Theorem YlCb {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->
forall a,scratchStart<=w2n a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run a High.
pose proof(YlCl e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror(N.le_trans _ _ _ Fit High))). }
rewrite <-Same.
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey a High).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & _).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
rewrite(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest a High).
destruct(Y6N _ _ _ _ E5)as(_ & _ & _ & Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YWe.
change(w2n h+8*4<=w2n a);rewrite YD0 in Lim;change scratchStart with 2952790016 in High;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qa6V.

Module QaWQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa6V Qy3 Qap Qij QtW.

Theorem YaeM {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->
forall a,scratchStart<=w2n a ->memory t a=memory y a.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(YaEO h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(YcV _ _ _ _(proj1 M)L)as C.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
exact(YlCb _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run).
Qed.
End QaWQ.

Module QaGx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa6V Qy3 Qap Qij QtW.


Import Qaqw QaWQ QLx Qxu QEj Qd1 Qis QaQ7 Qbe QEi Qnf Qag Qbr.

Import QHj Qjf Qgw Qfq Qd6 QZ QFC.

Lemma YcS0 {F}(h x z:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
Ydo h x ev rec /\Yhd h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
Ydo h z ev rec /\Yhd h z ev rec.
Proof.
intros Fr Gap((Live & Obs) & Meter)Keys Words.
pose proof(Yi3W h x z ev rec Fr Gap Meter Keys Words)as End.
split;[split;[exact(proj1(proj1 End))|]|exact End].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(Ycz x ev rec Live)as Floor.
destruct A as[[(off & Small & ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Definition YJD f:=Ytc f || arithmetic_reader 8 f ||
bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "set_transient_storage").
Example tstore_checked:YeM Ysa YJD(Yh guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YlDJ {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
YhM h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Ydo h t ev rec /\Yhd h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YaAd(Yh guestFn_op_tstore)h(fun x=>Ydo h x ev rec /\Yhd h x ev rec)
(fun x y H _ _ W=>conj(YqN h x y ev rec H(proj1 W))(Ymo h x y ev rec H(proj2 W)))YJD _ M tstore_checked r t
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Bank & Meter)En Body Flow.
exact(conj(YjI _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow)
(YaXe _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W(vs & A & L & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbP 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(conj(YqN h x z ev rec D(proj1 W))(Ymo h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(YcS0 h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YcS0 h x z ev rec Fr Gap W).
+ exact(YaeK x z args b ls rt o(YcV _ _ _ _(proj1 M)At)En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QaGx.

Module QaIr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qd6 Qbe Qxu QLx QEj Qbh4 QaA7 QaDt Qbgc QahW Qaqw QaGx QHj QaQ7 QY QT Qah Qa2 Qjf Qfq FirstDirectRows Qa21 Qt5 QZ Qap QFC Qij QaV Qnf QdN QQ Qa6 QEi QeV QhJ Qd7 Qao QJ Qd1 Qis QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YEu k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YkzK {F}(h x z:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
Ydo h x ev rec /\Yhd h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,w2n rec<=w2n a ->memory z a=memory x a) ->
Ydo h z ev rec /\Yhd h z ev rec.
Proof.
intros Fr Gap((Live & Obs) & Meter)Keys Words.
pose proof(YIs x z ev rec Fr Gap Keys Words Live)as End.
split.
- split;[exact End|].
intros a A;rewrite Words;[exact(Obs a A)|].
destruct A as[[(off & Small & ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- apply(Yph h x z ev rec Meter End).
intros i I;unfold Yj;apply Words.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition YLG f:=Ytc f || arithmetic_reader 8 f ||
bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Example sload_checked:YeM Ysa YLG(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example read_globals:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
(List.forallb(Qah.entry_ok k YaOj)(functions guestAst) &&
Qah.keeps_key k YaOj Yfg))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YbM9 {F}(x z:state 64 F)r:
code x=Yi ->evaluate(Yfg,x)=(r,z) ->
FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run Scratch k In.
pose proof(proj1(List.forallb_forall _ _)read_globals k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;now subst k.
- apply andb_true_iff in G as[A B].
exact(Qah.Yao k YaOj A(Yfg,x)C B r z Run).
Qed.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition YNs {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
Ydo h x ev rec ->
Yfkh(set_locals ls(dec_clock x))(w2n rec).

Theorem YaK3 {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
YhM h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
Ydo h t ev rec /\Yhd h t ev rec /\
(forall q x,lreach(Yh guestFn_op_sload)h q x ->Ydo h x ev rec).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
set(P:=fun x=>Ydo h x ev rec /\Yhd h x ev rec).
assert(Move:forall x y,Qag.Yx y=Qag.Yx x ->P x ->P y).
{ intros x y H W;exact(conj(YqN h x y ev rec H(proj1 W))(Ymo h x y ev rec H(proj2 W))). }
assert(Init:P h)by(exact(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))).
assert(Calls:forall site f args,YLG f=true ->YJ site f args ->
Yha(Yh guestFn_op_sload)h P site f args).
2:{ assert(End:P t).
{ refine(YaAd(Yh guestFn_op_sload)h P
(fun x y H _ _=>Move x y H)YLG Calls M sload_checked r t Init Run _).
destruct r;exact Good || contradiction. }
split;[exact(proj1 End)|split;[exact(proj2 End)|]].
intros q x L;exact(proj1(YeYn _ h P Move(proj1 M)YLG Calls q x sload_checked Init L)). }
intros site f args Ch Here.
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Bank & Meter)En Body Flow.
exact(conj(YjI _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow)
(YaXe _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W(vs & A & L & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbP 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(conj(YqN h x z ev rec D(proj1 W))(Ymo h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywn guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(YcS0 h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
apply(YcS0 h x z ev rec Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+ destruct(YbQh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
apply(YcS0 h x z ev rec Fr Gap W).
-- intros k In;exact(YbD k _(@Yms F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YbQ2(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YkzK h x z ev rec Fr Gap W).
-- exact(YbM9(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YbzI(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(Ycz x ev rec(proj1(proj1 W)))
(YbwU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(Ycz x ev rec(proj1(proj1 W)))H)Body).
Qed.

Theorem Ylec {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
YhM h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
Ydo h t ev rec /\Yhd h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(Bank & Meter & _).
exact(conj Bank Meter).
Qed.
End QaIr.

Module Qa4h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNi QagW QafN Qv2 QNA QKl Qar Qaq QdL Qbf Qmy Qcd QeE Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qbeq Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Q4s Qaf ProtectedGlobal Qqa.
Import FirstDirectRows Qc5 QQm QG7.
Import Qv2 QNA QafN Qaa.
Import Qbpg.
Import Qbwo Qbzk Qadw Qrt Qmw Qd1 Qkp QbV0 QaI7 QpH Qae Qro QCx Qbr Qav QeV.
Import combin.
Local Opaque Yi guestAst evaluate.
 
Definition mq {F}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(x:state 64 F):Prop:=
(forall a,Fp a->memory x a=m0 a) /\exists h,Yo x h /\aligned 3 h /\w2n h0<=w2n h<=w2n Yy.
 
Definition Ygqv(p:prog 64):bool:=match p with
|Assign Global k _=>negb(bool_decide(k=strlit "heap_ptr"))
|panLang.Store _ _=>true|StoreByte _ _=>true|panLang.Return _=>true|Raise _ _=>true|_=>false end.








 




Lemma standalone_no_return {F}(x z:state 64 F)g a v:evaluate(panLang.Call(Some(None,None))g a,x)<>(Some(panSem.Return v),z).
Proof. intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E. Qed.




Section MF.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.


 
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.


Theorem YjKf site args:YcC root start Q site(strlit "alloc")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct create_facts as(Qa & _ & Dal).
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- pose proof En as(vs & Args & Lk & _).
unfold lookup_code in Lk;rewrite(proj1 M),Dal in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection Lk as <- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct y as[[w]| |];cbn in Sh;try discriminate Sh.
set(e:=set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "n",One)],[ValWord w]))(dec_clock s))in Run.
assert(Hn:Ya e(strlit "n")w)by(unfold e,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK e t w v(proj1 M)Hn Run)as(hp & Hp & Room & Upper & _ & Mt & Gt).
destruct Live as(K & h & H & A & B).
assert(Ee:FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by reflexivity.
rewrite Ee in Hp;change(Yo s hp)in Hp;pose proof(Yc7 s h hp H Hp)as ->.
split;[intros a Fa;rewrite Mt;exact(K a Fa)|exists(Yaa h w);split;[|split;[unfold Yaa;apply aligned_align|pose proof(Room(proj2 B));split;[lia|exact Upper]]]].
unfold Yo;rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)].
- subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock s))(proj1 M)(Yrw s _ args _ ls rt(proj1 M)En Qa)_ _ Run exn eq_refl).
Qed.
Theorem YjKg site args:YcC root start Q site(strlit "trap_with")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(YCH s _ args p ls rt(proj1 M)En)as Eb.
assert(Bd:Ym9(strlit "trap_with")=Yh guestFn_trap_with)by(vm_compute;reflexivity).
rewrite Bd in Eb;subst p.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- exfalso;exact(YNE _ _ _ Run).
- subst tag;exfalso;exact(Yffw(set_locals ls(dec_clock s))t exn(proj1 M)Run).
Qed.
Hypothesis RelP:forall site a x p ls rt,reached root start site x ->YJ site(strlit "heap_release")a ->Q x ->
QJ.entry_call x(strlit "heap_release")a p ls rt ->
forall w,Ya(set_locals ls(dec_clock x))(strlit "m")w ->aligned 3 w /\w2n h0<=w2n w<=w2n Yy.


 




 




 


End MF.
End Qa4h.

Module QaTL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNi QagW QafN Qv2 QNA QKl Qar Qaq QdL Qbf Qmy Qcd QeE Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qbeq Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Q4s Qaf ProtectedGlobal Qqa.
Import FirstDirectRows Qc5 QQm QG7.
Import Qv2 QNA QafN Qaa.
Import Qbpg.
Import Qbwo Qbzk Qadw Qrt Qmw Qd1 Qkp QbV0 QaI7 QpH Qae Qro QCx Qbr Qav QeV.
Import Qa4h Qaff QaB QgM.
Import combin.
Local Opaque Yi guestAst evaluate.
Definition leaf_shape:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")])
(DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")[panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]);Var Local(strlit "h")]
(Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "r"))))))).
Definition wsB0:=gallow["alloc";"trap_with"].
Example leaf_facts:Ym9(strlit "ws_account_leaf")=leaf_shape /\Ym9(strlit "heap_mark")=panLang.Return(Var Global(strlit "heap_ptr")) /\
Ym9(strlit "heap_release")=Yh guestFn_heap_release /\
FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)) /\
Yeu(strlit "ws_account_leaf")=true /\
YDL(effect_function2 Ygqv wsB0 6)(strlit "keccak256")=true /\YDL(effect_function2 Ygqv wsB0 6)(strlit "trie_lookup")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9 effect_function2.
 


Lemma mark_run {F}(x z:state 64 F)b ls rt v:code x=Yi ->QJ.entry_call x(strlit "heap_mark")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "heap_ptr")=Some v /\Yx z=Yx x.
Proof.
intros C En Run;destruct leaf_facts as(_ & Bm & _).
pose proof(YCH x _ _ b ls rt C En)as Eb;rewrite Bm in Eb;subst b.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval lookup_kvar]in Run.
destruct(FLOOKUP(globals _)_)as[g|]eqn:G in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as -> <-|discriminate Run].
split;[exact G|reflexivity].
Qed.
Section Leaf.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Lemma W0 site f args:wsB0 f=true ->YJ site f args ->YcC root start Q site f args.
Proof.
intros Bf Hc;unfold wsB0,gallow in Bf;simpl in Bf.
repeat(apply orb_true_iff in Bf as[Bf|Bf];[apply bool_decide_spec in Bf;subst f|]);try discriminate Bf.
- exact(YjKf Fp m0 h0 root start Ms site args).
- exact(YjKg Fp m0 h0 root start Ms site args).
Qed.
 


End Leaf.
End QaTL.

Module QbJP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNi QagW QafN Qv2 QNA QKl Qar Qaq QdL Qbf Qmy Qcd QeE Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qbeq Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Q4s Qaf ProtectedGlobal Qqa.
Import FirstDirectRows Qc5 QQm QG7.
Import Qv2 QNA QafN Qaa.
Import Qbpg.
Import Qbwo Qbzk Qadw Qrt Qmw Qd1 Qkp QbV0 QaI7 QpH Qae QCx Qbr Qav QeV.
Import Qa4h Qiz Qaff QaB Qro Qim Qx2.
Local Opaque Yi guestAst evaluate.
 
Lemma YlM1 {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yrm s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->Yo s hp ->
Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n hp.
Proof.
intros Before After Live H Fp.
pose proof Live as(rn & prior & L & N & Cap & D & Tg & R & O & E & Cv).
pose proof R as(hq & old & fresh & warm & Lay).
pose proof Lay as(Hq & Al & Lim & BsTx & TxF & FM & MF & FH & _).
pose proof(Yc7 s hp hq H Hq)as Eq;subst hq.
destruct Fp as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]];[unfold YA in C;lia..|].
unfold YA in C.
destruct Lr as[(hp' & o' & f' & w' & L' & Lay' & Ie & I)|[(hp' & off & H' & Io & Gc & Tr)|(hp' & outer & rws & Dir & Ir)]].
- pose proof Lay' as(H'' & _);pose proof(Yc7 s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' & _).
destruct(proj1(proj1 Gr' r I))as(Bq & Wq & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep Bq Wide b len Sg)as(_ & _ & B3);lia.
- pose proof(Yc7 s hp hp' H H')as Eq;subst hp'.
pose proof(Yil s hp r b len Tr Sg);lia.
- pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(Yc7 s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO & _ & Rows & _).
destruct Ir as[->|I];[pose proof(Yil s hp outer b len TrO Sg);lia|].
pose proof(Yil s hp r b len(proj1(Rows r I))Sg);lia.
Qed.
 
Lemma stores_above ws:forall(dst:word 64)m m' y,mem_stores dst ws ordinaryDomain m=Some m' ->w2n y+8<=w2n dst ->misses_words y dst ws.
Proof.
induction ws as[|w ws IH];intros dst m m' y E Ab;cbn[mem_stores misses_words]in *;[exact Logic.I|].
unfold mem_store in E;destruct(classical_dec _)as[Dd|];[|discriminate E].
destruct(YBS dst Dd)as(Lo & Hi);change heapEnd with 33806089704 in Hi.
split;[intro Eq;subst y;lia|].
apply(IH _ _ _ y E).
assert(W:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64).
rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
rewrite W;lia.
Qed.
Lemma Yhc7 {F}(x z:state 64 F)de dv:evaluate(panLang.Store de dv,x)=(None,z) ->memaddrs x=ordinaryDomain ->
locals z=locals x /\globals z=globals x /\memaddrs z=memaddrs x /\be z=be x /\
forall y,(forall dst,eval x de=Some(ValWord dst) ->w2n y+8<=w2n dst) ->memory z y=memory x y.
Proof.
intros E Dm;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x de)as[vv|]eqn:De;[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl as[dst].
destruct(eval x dv)as[v|]eqn:Dv;[|discriminate E].
destruct(mem_stores _ _ _ _)as[m|]eqn:Ms;[|discriminate E];injection E as <-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
intros y Ab;cbn[set_memory memory].
rewrite Dm in Ms;exact(YBi y dst _ _ _ _(stores_above _ dst _ _ y Ms(Ab dst eq_refl))Ms).
Qed.




Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.


 
End QbJP.

Module Qdrj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNi QagW QafN Qv2 QNA QKl Qar Qaq QdL Qbf Qmy Qcd QeE Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qbeq Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Q4s Qaf ProtectedGlobal Qqa.
Import FirstDirectRows Qc5 QQm QG7.
Import Qv2 QNA QafN Qaa.
Import Qbpg.
Import Qbwo Qbzk Qadw Qrt Qmw Qd1 Qkp QbV0 QaI7 QpH Qae Qro QCx Qbr Qav QeV.
Import Qa4h QaTL.
Local Opaque Yi guestAst evaluate.












Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9 effect_function2.
Section Ws.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 




End Ws.
Section Upgrade.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 






 


End Upgrade.
End Qdrj.

Module QcYn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNi QagW QafN Qv2 QNA QKl Qar Qaq QdL Qbf Qmy Qcd QeE Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qbeq Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Q4s Qaf ProtectedGlobal Qqa.
Import FirstDirectRows Qc5 QQm QG7.
Import Qv2 QNA QafN Qaa.
Import Qbpg.
Import Qbwo Qbzk Qadw Qrt Qmw Qd1 Qkp QbV0 QaI7 QpH Qae Qro QCx Qbr Qav QeV.
Import Qa4h Qaff QaB QgM.
Import combin.
Import QaTL QbJP Qw3 Qff Qee Qbc QlG Q9z.
Local Opaque Yi guestAst evaluate.
Definition YdHu:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global(strlit "mpt_nib_scratch")].
Definition YfhB:prog 64:=TailCall(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)].
Example lookup_facts:Ym9(strlit "trie_lookup")=Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")YdHu)YfhB /\
FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)) /\
arithmetic_reader 8(strlit "trie_walk")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
 
Lemma Yhki {F}(s t:state 64 F)ret dst:code s=Yi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst) ->
w2n dst+64<=w2n Yy ->
evaluate(Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")YdHu)YfhB,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n dst+64<=w2n a ->memory t a=memory s a.
Proof.
intros C G Lim Run;destruct lookup_facts as(_ & Dk & Rw).
pose proof(fun Hf=>YaB _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Fill & Walk).
destruct(call_none _ _ _ _ Fill)as(body & ls & rt & value & mid & Enter & Body & ->).
destruct(Ydi s(strlit "key_to_nibbles")YdHu body ls rt _ _ _ 2%nat(strlit "out")(Var Global(strlit "mpt_nib_scratch"))C Enter Dk eq_refl eq_refl)
as(d & -> & Addr & Dst).
cbn[eval]in Addr;rewrite G in Addr;injection Addr as <-.
destruct(Ydi s(strlit "key_to_nibbles")YdHu _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))C Enter Dk eq_refl eq_refl)
as(nn & _ & [= <-] & Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(YbuY _ mid dst(n2w 32)value Dst Len ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)
as(Globals & Outside).
assert(Cu:code(set_locals(locals s)mid)=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Body)as Cm;cbn[set_locals code]in Cm|-*;exact(eq_trans Cm C). }
unfold YfhB in Walk;rewrite evaluate_eqn in Walk;cbn[evaluate_body]in Walk.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Walk;[|discriminate Walk].
destruct(lookup_code _ _ _)as[[b[ls2 rt2]]|]eqn:Lk in Walk;[|discriminate Walk].
destruct(clock _=?0)eqn:Tick in Walk;[discriminate Walk|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Walk.
assert(En2:QJ.entry_call(set_locals(locals s)mid)(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)]b ls2 rt2)
by(exists vs;auto).
destruct(evaluate(b,set_locals ls2(dec_clock(set_locals(locals s)mid))))as[[r|]z]eqn:E in Walk;[destruct r|];try discriminate Walk.
destruct(negb _)in Walk;[discriminate Walk|].
injection Walk as _ <-.
destruct(reader_entry _ z _ _ b ls2 rt2 _ Cu Rw En2 E)as(Mz & Gz & _).
cbn[empty_locals set_locals memory globals]in Mz,Gz|-*.
split;[rewrite Gz;exact Globals|].
intros a Ab;rewrite Mz;apply Outside;right;change(w2n dst+64<=w2n a);lia.
Qed.
Local Transparent Ym9.


Local Opaque Ym9.


 


Import Qdrj QvL Qww QBt Qaw QDo Qag.


Definition no_account:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))panLang.Skip.


Local Transparent Ym9.


Local Opaque Ym9.
Section WsDirect.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 




End WsDirect.
End QcYn.

Module QaS7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaIr QahW QaYJ QT Qfq QQH QcYn Qij Qjk QQ Qh7 Qaf Qao QJ QNg Qaa QN Qa3 QG QJW Qaw Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.

Lemma YhrV input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys YIa s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
forall site x,lreach YIa s site x ->
QJ.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
Yuy x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ L))as Site.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Site))as C.
destruct(Yac9 input ctxt s0 k sys site x D Sys Site)as(bs' & nib & B & N & Bound).
destruct(YF9 input ctxt s0 k sys D Sys)as(base & Bg & All).
rewrite G in Bg;injection Bg as <-.
destruct(All _ _ Site)as(Bx & _);rewrite B in Bx;injection Bx as <-.
assert(Fn:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yhki(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_ & Keep).
intros a A;change scratchStart with(w2n Yy)in A;exact(Keep a ltac:(lia)).
Qed.


Definition YlRS {F}(x:state 64 F) (floor:N):=
(forall site y args,lreach YIa x site y ->YJ site(strlit "rlp_decode_fully")args ->Y7 y) /\
forall site y f args b ls rt z v,
lreach YIa x site y ->YJ site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
Yuy y z floor.

Definition Yfkj {F}(h:state 64 F)(rec:word 64):=
forall x z v sp,reached(Yh guestFn_op_sload)h YIa x ->
Yll sp(globals x) ->w2n sp<=w2n rec ->
evaluate(YIa,x)=(Some(panSem.Return v),z) ->
YlRS x(w2n rec).

Theorem YaHR input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
Yfkj h rec ->YNs h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms & _)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base & cap & top & _ & _ & Ptr & Bound & _).
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(Qh7.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(YhrT(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(Yn _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena & Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(YhrV input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(Yn _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _(Ycz s ev rec(proj1 Bank))A)).
Qed.
End QaS7.

Module QaS8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qiq QaYJ QaS7 QT Qax QxC QQ Qai QcL Qf9 Qao QJ QaW QNg Qaa QN Qa3 QG QJW.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.



Definition Ya8P:=YZD(strlit "rlp_decode_fully").
Example rlp_excluded:
forallb(YaE Ya8P YlE)(functions guestAst)=true /\
forallb(YaE Ya8P Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition YhrX {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach YIa x site y ->YJ site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
Yuy y z floor.


Theorem YaE1 {F}(start h:state 64 F)rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_op_sload)h ->
lower<=clock(snd(evaluate(Yh guestFn_op_sload,h))) ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
(forall x z v sp,reached(Yh guestFn_op_sload)h YIa x ->
Yll sp(globals x) ->w2n sp<=w2n rec ->
evaluate(YIa,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
YhrX x(w2n rec)) ->
Yfkj h rec.
Proof.
intros M Base H Time U P Writers x z v sp At Ptr Low Run.
pose proof(YaN _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
split;[|exact(Writers x z v sp At Ptr Low Run ltac:(lia))].
intros site y args L Here.
pose proof(Yac _ _ _ _ L)as LocalSite.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaN _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:Ya8P site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(YkX Ya8P start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QaS8.

Module QaSw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaS8 QaYJ QT QaCl Qbw Qw6 QnU Qadn Qaf Qao QJ Qaa QN Qa3 QLN QG QJW QbU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Local Opaque guestAst.



Theorem YlRL input ctxt s0 k en p s args b ls rt t v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YIa en ->
lreach YIa en p s ->YJ p(strlit "keccak256")args ->
QJ.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
Yuy s t scratchStart.
Proof.
intros D start Origin Lex Here Enter Run addr High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YN _ _ C0 _ _ Origin).
pose proof(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))as At.
pose proof(YcV _ _ _ _ C Lex)as Cs.
pose proof Enter as(vs & Av & _).
destruct(Qadn.entry3 s _ _ _ _ _ args vs b ls rt Cs k_decls Av Enter)as(src & nw & out & -> & -> & _).
assert(W:YeI(Yh guestFn_keccak256)(set_locals ls(dec_clock s))addr).
{ refine(YeAH input ctxt s0 k p s args _ ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- exact(Yjl4 YIa en s p args 32 eq_refl ltac:(vm_compute;reflexivity)Lex Here _ nw Av eq_refl).
- refine(YgHH(strlit "keccak256")2 YIa en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(YaBO input ctxt s0 k y sh xs tl u D
(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Alloc)))as(hp & Ptr & Lo & Hi & Al).
exists hp;auto. }
exact(YgH _(set_locals ls(dec_clock s))addr Cs W
(Yh guestFn_keccak256,set_locals ls(dec_clock s))(reached_root _ _)ltac:(vm_compute;reflexivity)_ t Run).
Qed.

Definition Yfkk {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach YIa x site y ->YJ site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
Yuy y z floor.

Theorem Yaum input ctxt s0 k x floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YIa x ->scratchStart<=floor ->
Yfkk x floor ->YhrX x floor.
Proof.
intros D start At Low Reads site y f args b ls rt z v L Here[R|[T| ->]]En Run.
- exact(Reads site y f args b ls rt z v L Here(or_introl R)En Run).
- exact(Reads site y f args b ls rt z v L Here(or_intror T)En Run).
- intros a A;exact(YlRL input ctxt s0 k x site y args b ls rt z v D At L Here En Run a(N.le_trans _ _ _ Low A)).
Qed.
End QaSw.

Module Qain.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbw QN QJ Qaf Qaa QaN QqC QjC QU4 Qdd QqB QdH Qax QiB Qiq Qao Qj5.
Open Scope N_scope.
Import QVl QQP Qcp Qmc QabH Qfc Qag.
Example witness_outside_arena_writers:
forallb(YaE YRs YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Y5k {F}(en st:state 64 F)cap:
code en=Yi ->YdS cap(globals en) ->
reached YaX en after_block_read st ->YdS cap(globals st).
Proof.
intros Code Init To.
assert(Prior:YbnW en cap 0).
{ intros u sh tail At _;exact(YaGC en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached YaX en p s ->
(YpF p /\YdS cap(globals s)) \/excludes_site YRs YlE p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(YaiG _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(Ydry en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(Yeh YRs YlE witness_outside_arena_writers _ _ _ _ _ _ C Enter(YbnA f In)).
+ right;exact(YDk YRs YlE witness_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(YaT _ _ witness_outside_arena_writers _ st _ st(YN _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.

Theorem YeNt {F}(start after depth st:state 64 F)frame:
code start=Yi ->reached QG.entry_call start YaX depth ->
Yx depth=Yx after ->opened_child_layout after frame ->
reached YaX depth after_block_read st ->
exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168.
Proof.
intros C At Eq(_ & _ & r & Cr & Gap)To.
destruct(YFU start depth C At)as(_ & rec & Name & Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as <-.
destruct(Y5k depth st _(YN _ _ C _ _ At)Order To)as(fp & sp & Fp & Sp & Range).
exists sp;split;[exact Sp|lia].
Qed.
End Qain.

Module QaJP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA8 QcG QcI Qdg Qd8.

Import alignment.

Import extra.

Import Qao QtD Qtg QCi Qa0 Qw3 Qee Qff QbY Qan QZ QhG QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBp Qawk QjH Qjr Qah Qdv.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).

Import Ql7 QFT QCv QaxO Qaq7 QaDk.
Theorem YhqG {F}(s caller:state 64 F)low:
code s=Yi ->YjF(Ykk low)s ->reached query s YI0 caller ->
exists dst,Ya caller(strlit "h")dst /\low<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
apply(YdVt query s caller low YI0 Qxk.hash_tail(strlit "h")32 hash_site Yb0g YbHE);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|vm_compute;reflexivity|reflexivity|vm_compute;discriminate].
Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached query en p s ->
YJ p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(YaT _ _(proj1 only_lookup_hash)query en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with YaIT ?p=false=>change(negb(hash_site p)=false)in Good end;
exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem YhqH {F}(en u t:state 64 F)(low:N)ret:
code en=Yi ->YjF(Ykk low)en ->
(forall v,reached query en YI0 v ->YbY v Yc3 Yc2 YF) ->
reached query en Yt1 u ->
evaluate(Yt1,u)=(Some(panSem.Return ret),t) ->
forall a,w2n YF<=w2n a ->w2n a+8<=low ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(Ygb Ycbu(fun _=>false)Ydaj Decl Parents query en u Yt1 C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply Yduc in Mat;subst site;cbn[YJ]in Here;destruct Here as[_ <-].
destruct(YhqG en caller _ C Initial Visit)as(dst & Out & Low & End).
destruct(Layout _ Visit)as(St & Pad & As_ & Ap & Rs & Rp).
destruct Enter as(vs & A & L & Tick).
change(extra.OPT_MMAP(eval caller)YalT=Some vs)in A;cbn[YalT extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ Visit),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
intros a Floor Pos.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Yazs entry t Yc3 Yc2 dst 20 ret
(YN _ _ C _ _ Visit)St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia)As_ Ap
ltac:(pose proof(w2n_lt YF);lia)ltac:(pose proof(w2n_lt YF);lia)
ltac:(pose proof(w2n_lt Yy);lia)Run(Yij a(memory entry a)))end.
- unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QaJP.

Module Qbh5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU.
Import Qr5 Qh7 QmX Qj0 QkK.
Import Qc9 Qra Qk9 QlN Qds QkN Qfi.
Import QlZ.
Import QOt QaIe Qja Qki QawE QMS QiL Qea Qd0 QaI QY QU Qe0 QaG Qa4 QHy QcD Qad Qcw Qro Qd9 Qi8 QjK Qtd QJK Qa3 QdP Qar QAb Qso.
Import QxD QMh QX4 QDq QayG Qat QaX QgP QnO Qdk QaP QpH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem YjNp {F}(s t:state 64 F)tab keys nodes order pos size stride cap free next heap ret:
Yan3 s tab keys nodes order pos size stride cap free next heap ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists idx keys' nodes' order' cap',ret=ValWord idx /\Yzb t tab idx size stride keys' nodes' order' pos cap' /\cap<=cap' /\
((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool)Run.
pose proof Lay as((NL & NR & OR) & KL & KR & PB & SW & S0 & S8 & S32 & S40 & S24 & S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+ assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w /\Yj s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(YaiE s t tab next(n2w cap)ret T Hd Bn Run)as(-> & _ & Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(YdDn s t _ _ _ _ _ _ _ _ _(YcUx s _ _ _ _ _ _ _ _ next Lay Le Sz)).
* exact(proj1(evaluate_invariants _ _ _ _ Run)).
* intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+ destruct(Gr Gt)as(Ub & Pb).
destruct(YaSt s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> & _).
assert(Sl:YaHB s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(Yf4o s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl
(conj Gt Ub)Pb SW Sz Run)as(nodes' & order' & L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|split;[lia|right]]].
pose proof L' as((NL' & NR' & OR') & _ & _ & KL' & KR' & _);lia.
- destruct(Pool Fz)as(frontier & live & rest & Pl & Sep & Fr0 & Acc).
destruct(YgD4 s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> & _ & _ & _ & _ & Fr).
pose proof Pl as(_ & _ & All & _);inversion All as[|? ? [In0 _]_];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(YdDn s t _ _ _ _ _ _ _ _ _(YcUx s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.
Lemma YjPt {F}(e:state 64 F)tab keys nodes order pos size stride cap free next heap vs bd ls rt:
Yan3 e tab keys nodes order pos size stride cap free next heap ->
extra.OPT_MMAP(eval e)[Var Local(strlit "t")]=Some vs ->lookup_code(code e)(strlit "htab_new_node")vs=Some(bd,(ls,rt)) ->
bd=Yh guestFn_htab_new_node /\Yan3(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool)Args Lk.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T;rewrite T in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite C,YeLj in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr & live & rest & (H72 & Nd & All & Links) & Sep & Fr & Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(YakF e(set_locals(FEMPTY |++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma YdWt {F}(s t:state 64 F)de dv q v:evaluate(Seq(panLang.Store de dv)q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(panLang.Store de dv,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Store de dv,s))as[[r|]u]eqn:Es;[|exists u;split;[reflexivity|exact E]].
exfalso;injection E as -> _;rewrite evaluate_eqn in Es;cbn[evaluate_body]in Es.
destruct(eval s de)as[[[w]| |]|];try discriminate Es;destruct(eval s dv);try discriminate Es;destruct(mem_stores _ _ _ _);discriminate Es.
Qed.
Lemma ret_var {F}(s t:state 64 F)k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->
FLOOKUP(locals s)k=Some v /\memory t=memory s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as <- <-;split;reflexivity.
Qed.
Lemma YjNj {F}(s:state 64 F)nk ik nodes i c:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord(YbJ nodes i c)).
Proof. intros Hn Hi;cbn[eval extra.OPT_MMAP];rewrite Hn,Hi;cbn;unfold YbJ;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YdHM {F}(s u:state 64 F)nk ik dv tab nodes order cap i c(y:word 64):
evaluate(panLang.Store(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const(n2w c)])dv,s)=(None,u) ->
FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->(exists x,eval s dv=Some(ValWord x)) ->
YlR tab nodes order cap ->w2n i<=cap ->c<32 ->y=(tab+n2w 40)%w ->
memory u y=memory s y /\locals u=locals s.
Proof.
intros E Hn Hi V Ar I C ->;split;[|exact(proj1(Ya96 _ _ _ _ E))].
apply(YhdG s u _ _ _ E);[|exact V].
exists(YbJ nodes i(n2w c));split;[exact(YjNj s nk ik nodes i _ Hn Hi)|exact(YexE tab nodes order cap 40 i c Ar ltac:(lia)I C)].
Qed.
Theorem YjhN {F}(c z:state 64 F)tab keys nodes order pos size stride cap free next heap bw v:
Yan3 c tab keys nodes order pos size stride cap free next heap ->FLOOKUP(locals c)(strlit "bit")=Some(ValWord bw) ->
evaluate(Yh guestFn_htab_new_internal,c)=(Some(panSem.Return v),z) ->
exists idx nodes' cap',v=ValWord idx /\w2n idx<=cap' /\cap<=cap' /\memory z(tab+n2w 40)%w=Word nodes' /\
w2n nodes'+(cap'+1)*32<=w2n Yy /\((nodes',cap')=(nodes,cap) \/w2n heap<=w2n nodes').
Proof.
intros Rd Bt E;pose proof Rd as(C & T & _);unfold Ya in T.
cbn[Yh guestFn_htab_new_internal body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & bd & ls & rt & val & z1 & u & A & Lk & Run & Tail & ->).
destruct(YjPt c _ _ _ _ _ _ _ _ _ _ _ vs bd ls rt Rd A Lk)as(-> & Rd').
destruct(YjNp _ z1 _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx & keys' & nodes' & order' & cap' & -> & Lay' & Le & Arr).
pose proof Lay' as(Ar' & Ix & _ & _ & _ & _ & _ & _ & _ & S40 & _ & _).
set(s1:=set_var(strlit "n")(ValWord idx)(set_locals(locals c)z1))in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(vn & u2 & Evn & Run2 & Zu).
assert(Ts1:FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab))by(unfold s1;lk;exact T).
pose proof(tab_ld s1 tab _ vn Ts1 Evn)as Vn;change(memory s1)with(memory z1)in Vn;unfold Yaj,Yj in S40;rewrite(proj2 S40)in Vn;subst vn.
set(s2:=set_var(strlit "nodes")(Val(Word nodes'))s1)in Run2.
assert(Ln:FLOOKUP(locals s2)(strlit "nodes")=Some(ValWord nodes'))by(unfold s2;lk;reflexivity).
assert(Li:FLOOKUP(locals s2)(strlit "n")=Some(ValWord idx))by(unfold s2,s1;lk;reflexivity).
assert(Lb:FLOOKUP(locals s2)(strlit "bit")=Some(ValWord bw))by(unfold s2,s1;lk;exact Bt).
pose proof Ar' as(_ & NR & OrderFit).
destruct(YdWt _ _ _ _ _ _ Run2)as(s3 & E3 & Run3).
destruct(YdHM _ _ _ _ _ _ _ _ _ _ _ _ E3 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M3 & L3).
destruct(YdWt _ _ _ _ _ _ Run3)as(s4 & E4 & Run4).
rewrite<-L3 in Ln,Li,Lb.
destruct(YdHM _ _ _ _ _ _ _ _ _ _ _ _ E4 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M4 & L4).
destruct(YdWt _ _ _ _ _ _ Run4)as(s5 & E5 & Run5).
rewrite<-L4 in Ln,Li,Lb.
destruct(YdHM _ _ _ _ _ _ _ _ _ _ _ _ E5 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M5 & L5).
destruct(YdWt _ _ _ _ _ _ Run5)as(s6 & E6 & Run6).
rewrite<-L5 in Ln,Li,Lb.
destruct(YdHM _ _ _ _ _ _ _ _ _ _ _ _ E6 Ln Li ltac:(exists bw;cbn[eval];exact Lb)Ar' Ix ltac:(lia)eq_refl)as(M6 & L6).
rewrite<-L6 in Ln,Li,Lb.
destruct(ret_var _ _ _ _ Run6)as(Rv & Mu);rewrite Li in Rv;injection Rv as <-.
exists idx,nodes',cap';split;[reflexivity|split;[exact Ix|split;[exact Le|split]]].
- unfold YcP;cbn[set_locals memory];rewrite Zu;cbn[set_locals memory];rewrite Mu,M6,M5,M4,M3;exact(proj2 S40).
- split;[lia|].
destruct Arr as[Eq|(_ & Hn & _)];[left;injection Eq as _ -> _ ->;reflexivity|right;exact Hn].
Qed.
Lemma guardA {F}(s t:state 64 F)k A:
evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))A panLang.Skip,s)=(None,t) ->ends_path A=true ->
t=s /\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E Ep;split;[exact(Ybj0 s t _ A Ep E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
exact(Y5r A Ep s t E).
Qed.
Lemma YiI8:FLOOKUP Yi(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(Yh guestFn_htab_first_diff,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YiI7 {F}(y:state 64 F)k ex m b ls rt:code y=Yi ->
QJ.entry_call y(strlit "htab_first_diff")[Var Local k;ex;Var Local m]b ls rt ->
b=Yh guestFn_htab_first_diff /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "key_len")=FLOOKUP(locals y)m.
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,YiI8 in Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval y(Var Local k))as[v0|];[|discriminate Args];destruct(eval y ex)as[v1|];[|discriminate Args];
destruct(eval y(Var Local m))as[v2|]eqn:E2;[|discriminate Args];cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;cbn[eval]in E2;rewrite E2;reflexivity].
Qed.
Lemma YjMr:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YjMq {F}(y:state 64 F)b ls rt:code y=Yi ->
QJ.entry_call y(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]b ls rt ->
b=Yh guestFn_htab_new_internal /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "bit")=FLOOKUP(locals y)(strlit "d") /\
FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,YjMr in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "d"))as[v1|];[|discriminate Args];
cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Lemma assign_eval {F}(s t:state 64 F)k ex:evaluate(Assign Local k ex,s)=(None,t) ->exists v,eval s ex=Some v /\t=set_var k v s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;exists v;split;reflexivity.
Qed.
Definition not_store(q:prog 64):bool:=match q with panLang.Store _ _=>false |_=>true end.
Lemma YjM1 {F} t(s:state 64 F)de dv y:forallb not_store(subs t)=true ->lreach t s(panLang.Store de dv)y ->False.
Proof. intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;discriminate K. Qed.
Lemma YjNo {F}(s:state 64 F)jk nodes0 nodes' j c cap0 cap'(a dst hp:word 64):
FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes') ->FLOOKUP(locals s)jk=Some(ValWord j) ->w2n j<=cap' ->
eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local jk;panLang.Const(n2w 32)];panLang.Const(n2w c)])=Some(ValWord dst) ->c<=24 ->
w2n nodes'+(cap'+1)*32<=w2n Yy ->(w2n a+8<=w2n hp \/ w2n Yy<=w2n a) ->
((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/w2n hp<=w2n nodes') ->a<>dst.
Proof.
intros Hn Hj J D C Fit Ah Cs;rewrite(Yb4j s _ _ nodes' j _ dst Hn Hj D).
assert(Cw:w2n(n2w c:word 64)<=24)by(rewrite w2n_n2w,N.mod_small;[exact C|change(dimword 64)with 18446744073709551616;lia]).
pose proof(w2n_lt Yy)as Limit;destruct Ah as[Ah|Above].
2:{ intro Eq;apply(f_equal w2n)in Eq;rewrite YqO with(cap:=cap')in Eq by lia;lia. }
destruct(YeLs a nodes0 nodes' j(n2w c)cap0 cap'(w2n hp)ltac:(lia)J Cw Ah Cs)as[Lo|Hi];intro Q;subst a;lia.
Qed.
Lemma YkXM {F}(s:state 64 F)tab ns i dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord i) ->
memaddrs s(tab+n2w 40)%w ->memory s(tab+n2w 40)%w=Word ns ->
eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])=Some(ValWord dst) ->
dst=YbJ ns i(n2w 8).
Proof.
intros Lt Li Dm Mm E;cbn[eval extra.OPT_MMAP]in E;rewrite Lt,Li in E;cbn in E.
rewrite(proj1 WORD_ADD_0)in E;unfold mem_load,mem_load_f in E;cbn in E.
destruct(classical_dec _)as[_|N];[|contradiction].
rewrite Mm in E;cbn in E;injection E as <-;unfold YbJ;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YjUi {F}(s t:state 64 F)nodes bits live tag:memory t=memory s ->memaddrs t=memaddrs s ->
Yqv s nodes bits live tag ->Yqv t nodes bits live tag.
Proof. intros M D;unfold Yqv,Ykm,Yfa;rewrite M,D;exact id. Qed.
Lemma Yfkm {F}(s t:state 64 F)k:evaluate(YrD,s)=(None,t) ->walk_preserves k YrD=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k /\Yl t=Yl s.
Proof.
intros E W;destruct(Y6X k YrD W s t None E)as(Obs & _);specialize(Obs I).
unfold YbAU in Obs;split;[exact(f_equal snd Obs)|exact(f_equal fst Obs)].
Qed.
Ltac nfin L Ln Lj J D Fit Ah Cs:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);exact(YjNo _ _ _ _ _ _ _ _ _ _ _ Ln Lj J D ltac:(lia)Fit Ah Cs).
Theorem Yk8B {F}(e x:state 64 F)hp r(a:word 64)de dv dst:
YKf e hp r ->sok(params(strlit "htab_set"))e ->(w2n a+8<=w2n hp \/ w2n Yy<=w2n a) ->
YaFr a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r)) ->
lreach(Yh guestFn_htab_set)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->a<>dst.
Proof.
intros Sr So Ah Ap L Hd D.
pose proof Sr as(M & T & Hpe & _ & _ & Kw & _ & Ct);unfold Ya in T.
destruct(YdWx e hp r Sr)as(pos & next & live0 & slots & Rd & Pool & Bal & Nx & C2 & Sbb & Al & S8).
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv & Lv & Sv);destruct(YcBi _ Sv)as(value & ->).
assert(Ce:code e=Yi)by exact(proj1 M).
set(tab:=Yv r)in *;set(ar:=table_arrays_at r)in *.
unfold YWK in Ct;cbv zeta in Ct.
destruct Ct as(_ & _ & _ & _ & _ & cur & next1 & live & slots1 & _ & _ & _ & _ & _ & _ & Cases).
set(ns:=array_nodes ar)in *;set(ord:=array_order ar)in *;set(cap:=YcT ar)in *.
set(size:=Yas r)in *.
cbn[Yh guestFn_htab_set body]in L.
apply Yl1 in L;destruct L as[[E0 _]|(v1 & Ev1 & _ & L)];[discriminate E0|].
apply Yl1 in L;destruct L as[[E0 _]|(v2 & _ & _ & L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply Yhi in L;destruct L as[[E0 _]|(bd1 & ls1 & rt1 & val1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(YbOI e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1 & G1 & D1 & C1).
destruct(YfZn e2 _ _ _ _ Ce En1)as(-> & Tl).
set(c1:=set_locals ls1(dec_clock e2))in *.
assert(Tc1:Ya c1(strlit "t")tab)by(unfold Ya;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply Yl1 in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[discriminate E0|].
set(x2:=set_var(strlit "keys")v3 x1)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply Yhi in L;destruct L as[[E0 _]|(bdx & lsx & rtx & vx & zx & _ & _ & _ & _ & L)];[discriminate E0|].
apply Yew in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
destruct(guardA _ _ _ _ E3 ltac:(vm_compute;reflexivity))as(-> & NZ).
destruct Cases as[(_ & Rk & _)|(Pos & root & tag & RI)].
{ pose proof(Yeqt c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x2,x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR & _ & _);destruct IR as(Ar & Cc & S0 & S24 & S40 & S48 & S56 & Tree & Index).
pose proof Tree as(O & Vr & B & Lf).
destruct(Yakb c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i & -> & Li & Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x2,x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Ib:w2n i<=cap)by exact(B i Li).
assert(Lt2:FLOOKUP(locals x2)(strlit "t")=Some(ValWord tab))by(unfold x2,x1,e2;lk;exact T).
assert(Li2:FLOOKUP(locals x2)(strlit "leaf")=Some(ValWord i))by(unfold x2,x1;lk;reflexivity).
apply Yhi in L;destruct L as[[E0 _]|(bd4 & ls4 & rt4 & val4 & z4 & En4 & Run4 & _ & _ & L)];[discriminate E0|].
assert(C2x:code x2=Yi)by exact(eq_trans C1 Ce).
destruct(YbOI x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C2x En4 Run4)as(M4 & G4 & D4 & C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4;lk;exact Lt2).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4;lk;exact Li2).
apply Yew in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply Yew in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[discriminate E0| |nostore L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
unfold Yaj,Yj in S40.
assert(Dm:memaddrs x4(tab+n2w 40)%w)by(rewrite Dx4;exact(proj1 S40)).
assert(Mm:memory x4(tab+n2w 40)%w=Word ns)by(rewrite Mx4;exact(proj2 S40)).
rewrite(YkXM x4 tab ns i dst Lt4 Li4 Dm Mm D).
apply(Yfrn tab ns ord cap a _ Ar Ap);left;exists i,8;split;[exact Ib|split;[lia|reflexivity]]. }
assert(X5:x5=x4).
{ refine(Ybj0 x4 x5 _(Seq(panLang.Store(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);
Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])(Var Local(strlit "value")))(panLang.Return(panLang.Const(n2w 0))))eq_refl E5). }
subst x5.
assert(V1:v1=ValWord(n2w size)).
{ pose proof(tab_ld e tab _ v1 T Ev1)as V;unfold Yaj,Yj in S0;rewrite(proj2 S0)in V;exact V. }
subst v1.
assert(Sz:size<=60)by(destruct Kw as[[H|[H|[H|H]]]|H];rewrite H;lia).
apply Yhi in L;destruct L as[[E0 _]|(bd6 & ls6 & rt6 & val6 & z6 & En6 & Run6 & _ & _ & L)];[discriminate E0|].
assert(C4x:code x4=Yi)by exact(eq_trans C4 C2x).
destruct(YbOI x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4x En6 Run6)as(M6 & G6 & D6 & C6).
destruct(YiI7 x4 _ _ _ _ _ _ C4x En6)as(-> & Kl).
assert(Kl4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size)))by(unfold x4,x2,x1,e2;lk;reflexivity).
destruct(YfYT _ z6 size val6(eq_trans Kl Kl4)ltac:(change(dimword 64)with 18446744073709551616;lia)Run6)as(dw & -> & Dw).
set(x6:=set_var(strlit "d")(ValWord dw)(set_locals(locals x4)z6))in L.
assert(Mx6:memory x6=memory e)by exact(eq_trans M6 Mx4).
assert(Dx6:memaddrs x6=memaddrs e)by exact(eq_trans D6 Dx4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply Yl1 in L;destruct L as[[E0 _]|(v7 & Ev7 & _ & L)];[discriminate E0|].
pose proof(tab_ld x6 tab _ v7 Lt6 Ev7)as V7;rewrite Mx6 in V7;unfold Yaj,Yj in S40;rewrite(proj2 S40)in V7;subst v7.
apply Yl1 in L;destruct L as[[E0 _]|(v8 & Ev8 & _ & L)];[discriminate E0|].
cbn in Ev8;injection Ev8 as <-.
apply Yl1 in L;destruct L as[[E0 _]|(v9 & Ev9 & _ & L)];[discriminate E0|].
assert(Lt8:FLOOKUP(locals(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))(strlit "t")=Some(ValWord tab))
by(lk;exact Lt6).
pose proof(tab_ld _ tab _ v9 Lt8 Ev9)as V9;change(memory(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))with(memory x6)in V9.
rewrite Mx6 in V9;unfold Yaj,Yj in S56;rewrite(proj2 S56)in V9;subst v9.
set(xl:=set_var(strlit "n")(Val(Word root))(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))in L.
apply Yew in L;destruct L as[[E0 _]|[L|(xw & Ew & L)]];[discriminate E0| |].
{ exfalso;refine(YjM1 _ _ _ _ _ _ L);vm_compute;reflexivity. }
assert(Ew':evaluate(YrD,xl)=(None,xw))by(rewrite<-Ew;f_equal;f_equal;vm_compute;reflexivity).
assert(Mxl:memory xl=memory e)by exact Mx6.
assert(Dxl:memaddrs xl=memaddrs e)by exact Dx6.
pose proof(YjUi e xl ns _ live tag Mxl Dxl O)as Oxl.
assert(Bits:w2n dw<=w2n(n2w size*n2w 8:word 64)).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Lnl:Ya xl(strlit "nodes")ns)by(unfold Ya,xl;lk;reflexivity).
assert(Ldl:Ya xl(strlit "d")dw)by(unfold Ya,xl,x6;lk;reflexivity).
assert(W0:YbaO xl live).
{ exists root,(n2w 0);unfold Ya,xl;lk;split;[reflexivity|split;[exact Vr|split;[reflexivity|left;reflexivity]]]. }
destruct(Yjgt xl xw ns _ live tag dw Oxl Lnl Ldl Bits W0 Ew')as(nw & pw & Lnw & Lvn & Lpw & Lvp).
destruct(Yfkm xl xw(strlit "t")Ew' ltac:(vm_compute;reflexivity))as(Ktw & Fr).
assert(Mw:memory xw=memory e)by(rewrite<-Mxl;exact(f_equal(@memory 64 F)Fr)).
assert(Dw':memaddrs xw=memaddrs e)by(rewrite<-Dxl;exact(f_equal(@memaddrs 64 F)Fr)).
assert(Cxw:code xw=Yi)by exact(eq_trans(f_equal(@code 64 F)Fr)(eq_trans C6 C4x)).
assert(Gw:FLOOKUP(globals xw)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr")).
{ assert(Gq:globals xw=globals xl)by exact(f_equal(@globals 64 F)Fr);rewrite Gq;change(FLOOKUP(globals z6)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G6.
change(FLOOKUP(globals z4)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G4;exact G1. }
assert(Ttw:FLOOKUP(locals xw)(strlit "t")=Some(ValWord tab))by(rewrite Ktw;unfold xl,x6;lk;exact Lt4).
assert(Vxw:FLOOKUP(locals xw)(strlit "value")=Some(Val value)).
{ rewrite(proj1(Yfkm xl xw(strlit "value")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6,x4,x2,x1,e2;lk;exact Lv. }
assert(Dxw:FLOOKUP(locals xw)(strlit "d")=Some(ValWord dw)).
{ rewrite(proj1(Yfkm xl xw(strlit "d")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6;lk;reflexivity. }
apply Yhi in L;destruct L as[[E0 _]|(bdl & lsl & rtl & vall & zl & Enl & Runl & _ & _ & L)];[discriminate E0|].
destruct(YghG xw bdl lsl rtl Cxw Enl)as(-> & Vl & Tlx).
set(cl:=set_locals lsl(dec_clock xw))in *.
assert(Tcl:Ya cl(strlit "t")tab)by(unfold Ya;rewrite Tlx;exact Ttw).
pose proof(YdHL e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cxw(eq_sym Ce))Mw Dw' Gw Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cxw|change(memaddrs xw=ordinaryDomain);rewrite Dw';exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vxw).
pose proof(YdMw e cl _ _ _ _ _ Pool Mw Dw')as Poolcl.
set(xnl:=set_var(strlit "nl")vall(set_locals(locals xw)zl))in L.
apply Yhi in L;destruct L as[[E0 _]|(bdn & lsn & rtn & valn & zn & Enn & Runn & _ & _ & L)];[discriminate E0|].
assert(Cz:code zl=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cxw).
destruct(YjMq xnl bdn lsn rtn Cz Enn)as(-> & Bit & Tn).
set(c3:=set_locals lsn(dec_clock xnl))in *.
assert(Tc3:Ya c3(strlit "t")tab)by(unfold Ya;rewrite Tn;unfold xnl;lk;exact Ttw).
destruct(YeEP cl zl r hp pos next live0 slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sbb Al S8 Runl c3 Cz eq_refl eq_refl eq_refl Tc3)
as((nlw & -> & Nlb) & pos' & free' & next' & Rd3).
assert(Bit':FLOOKUP(locals c3)(strlit "bit")=Some(ValWord dw))by(rewrite Bit;unfold xnl;lk;exact Dxw).
destruct(YjhN c3 zn tab _ _ _ _ _ _ _ _ _ hp dw valn Rd3 Bit' Runn)as(idx & nodes' & cap' & -> & Ixb & Le & M40 & Fit' & Cs0).
change(YcT(table_arrays_at r))with cap in Le,Nlb,Cs0.
set(xni:=set_var(strlit "ni")(ValWord idx)(set_locals(locals xnl)zn))in L.
apply Yew in L;destruct L as[[E0 _]|[L|(xa & Ea & L)]];[discriminate E0|nostore L|].
destruct(assign_eval _ _ _ _ Ea)as(va & Eva & ->).
assert(Ltni:FLOOKUP(locals xni)(strlit "t")=Some(ValWord tab))by(unfold xni,xnl;lk;exact Ttw).
pose proof(tab_ld xni tab _ va Ltni Eva)as Va;change(memory xni)with(memory zn)in Va;rewrite M40 in Va;subst va.
set(xa:=set_var(strlit "nodes")(Val(Word nodes'))xni)in L.
assert(Ln:FLOOKUP(locals xa)(strlit "nodes")=Some(ValWord nodes'))by(unfold xa;lk;reflexivity).
assert(Lni:FLOOKUP(locals xa)(strlit "ni")=Some(ValWord idx))by(unfold xa,xni;lk;reflexivity).
assert(Lnlf:FLOOKUP(locals xa)(strlit "nl")=Some(ValWord nlw))by(unfold xa,xni,xnl;lk;reflexivity).
assert(Lnn:FLOOKUP(locals xa)(strlit "n")=Some(ValWord nw))by(unfold xa,xni,xnl;lk;exact Lnw).
assert(Lpp:FLOOKUP(locals xa)(strlit "p")=Some(ValWord pw))by(unfold xa,xni,xnl;lk;exact Lpw).
assert(Jn:w2n nw<=cap')by(pose proof(B nw Lvn);lia).
assert(Jp:w2n pw<=cap')by(destruct Lvp as[->|Lv'];[rewrite w2n_n2w;cbn;lia|pose proof(B pw Lv');lia]).
assert(Jl:w2n nlw<=cap')by lia.
assert(Cs:(nodes',cap')=(ns,cap) /\(w2n a+8<=w2n ns \/w2n ns+(cap+1)*32<=w2n a) \/w2n hp<=w2n nodes').
{ destruct Cs0 as[Eq|H];[left;split;[exact Eq|exact(proj1 Ap)]|right;exact H]. }
clear -L Hd D Ln Lni Lnlf Lnn Lpp Ixb Jn Jp Jl Fit' Ah Cs.
apply Yew in L;destruct L as[[E0 _]|[L|(y1 & E1 & L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|].
destruct(Ya96 _ _ _ _ E1)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply Yew in L;destruct L as[[E0 _]|[L|(y2 & E2 & L)]];[discriminate E0|nfin L Ln Lnlf Jl D Fit' Ah Cs|].
destruct(Ya96 _ _ _ _ E2)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply Yew in L;destruct L as[[E0 _]|[L|(y3 & E3 & L)]];[discriminate E0|nfin L Ln Lnn Jn D Fit' Ah Cs|].
destruct(Ya96 _ _ _ _ E3)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply Yew in L;destruct L as[[E0 _]|[L|(y4 & E4 & L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));
(apply Yew in L;destruct L as[[E0 _]|[L|(y5 & E5 & L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|];
destruct(Ya96 _ _ _ _ E5)as(Q & _ & _);rewrite<-Q in Ln,Lni;nfin L Ln Lni Ixb D Fit' Ah Cs). }
rewrite<-(kl _ _(strlit "nodes")_ E4 ltac:(vm_compute;reflexivity))in Ln.
rewrite<-(kl _ _(strlit "ni")_ E4 ltac:(vm_compute;reflexivity))in Lni.
rewrite<-(kl _ _(strlit "p")_ E4 ltac:(vm_compute;reflexivity))in Lpp.
apply Yew in L;destruct L as[[E0 _]|[L|(y6 & E6 & L)]];[discriminate E0| |nostore L].
apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[hdr_bad L Hd|].
apply YFo in L;destruct L as[[E0 _]|(w' & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w'=n2w 0)));
nfin L Ln Lpp Jp D Fit' Ah Cs.
Qed.

 
Example YbyV:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_set"))(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbfU:FLOOKUP Yi(strlit "htab_set")=Some(params(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End Qbh5.

Module QahX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QcA Qdw QiB Qjv Qf9 QcS Qbi Qau Qaj Qax QG QQ QN QT QJ Qaf Qao Qao0 QbI Qa4 Qe0 Qar QaG Qiu QlZ Qbh5 QlG QU QdP Qab Qcr Qdk.
Open Scope N_scope.
Local Opaque evaluate.

Definition Ya29(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_new")|_=>false end.
Example constructor_heap_checks:
forallb(YaE Ya29 QiB.writer_family)(functions guestAst)=true /\
forallb(YaE Ya29 Yjl)(functions guestAst)=true /\
excludes_site Ya29 Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YjbM input ctxt s0 k name q s body ls rt rv fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(DecCall name One(strlit "htab_new")Y9O q)s ->
QJ.entry_call s(strlit "htab_new")Y9O body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
exists tab stop,rv=ValWord tab /\sourceBase<=w2n tab /\Yyf fin tab stop 20 24.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W & I & B).
destruct(Ya0j start s Ya29(DecCall name One(strlit "htab_new")Y9O q)M(Yad _ _ _ D)W I eq_refl eq_refl B eq_refl At)
as(tab & Ptr & Base & High & Align).
destruct(YbCv _ _ _ _(proj1 Ms)Enter)as(-> & K & Cap).
destruct(Y4k(set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(Id & stop & New).
exists tab,stop;auto.
Qed.

Lemma Ydiu {F}(s:state 64 F)name key value tab lo b ls rt:
mapped s ->sourceBase<=w2n tab ->Ya s name tab ->YVh s lo tab 20 24 ->
QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,YKf(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
destruct(Ydi s _ _ b ls rt _ _ _ 0%nat(strlit "t")(Var Local name)
(proj1 M)Enter YbfU eq_refl eq_refl)as(t & _ & Arg & T).
change(FLOOKUP(locals s)name=Some(ValWord t))in Arg;rewrite Tab in Arg;injection Arg as <-.
destruct New
as(hp & a & Ptr & _ & Lim & Contents & _).
exists hp,({|Yv:=tab;Yas:=20;table_lanes:=3;table_arrays_at:=a|}).
split;[exact M|split;[exact T|split;[exact Ptr|split;[exact Lim|]]]].
split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|]]].
apply(YJM(set_locals ls(dec_clock s))hp tab 20 24 a).
exact(Yfr s _ hp hp tab 20 24 3 a Contents(N.le_refl _) (YbS8 _(or_introl eq_refl))eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma YiRO {F}(s:state 64 F)name key value tab stop b ls rt:
mapped s ->sourceBase<=w2n tab ->Ya s name tab ->Yyf s tab stop 20 24 ->
QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,YKf(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
apply(Ydiu s name key value tab(n2w 0)b ls rt M Base Tab);[|exact Enter].
apply(created_state s(n2w 0)tab stop 20 24 New).
change(24<=w2n tab);change(2701131776<=w2n tab)in Base;lia.
Qed.
End QahX.

Module QSP.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import Qao0 QtS Qj6 Qjn.
Import Qbl Qbg Qao Q3N QrW QbD QjZ.
Import asm.
Import panLang.
Local Opaque evaluate Yi.
Definition Yazt:prog 64:=match Ycy with Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition Y7g:exp 64:=panLang.Load One(Op Add[Var Global(strlit "ev");Const(n2w 112)]).
Definition YbnI off:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w off)]).
Example written_prefix_shape:Ycy=
Dec(strlit "msg")One Y7g(Dec(strlit "te")One(YbnI 8)
(Dec(strlit "benv")One(YbnI 0)(DecCall(strlit "written")One(strlit "htab_new")Y9O Yazt))).
Proof. reflexivity. Qed.
Local Opaque Yazt.

Lemma YbrF {F} root(start s t:state 64 F)key e q raised ret:
reached root start(Dec key One e q)s ->evaluate(Dec key One e q,s)=(Ydq raised ret,t) ->
exists w u,eval s e=Some(ValWord w) /\reached root start q(set_var key(ValWord w)s) /\
evaluate(q,set_var key(ValWord w)s)=(Ydq raised ret,u) /\Yl t=Yl u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[x|]eqn:X in E;[|destruct raised;discriminate].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|destruct raised;discriminate].
destruct(Ye4 x(eq_sym Sh))as(w & ->).
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists w,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.

Theorem YhFw {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y7g=Some(ValWord msg) ->
reached root start Ycy s ->evaluate(Ycy,s)=(Ydq raised ret,t) ->
exists hp stop next last te ben,Yo s hp /\Ya next(strlit "written")hp /\
Yyf next hp stop 20 24 /\scan next /\reached root start Yazt next /\
evaluate(Yazt,next)=(Ydq raised ret,last) /\Yl t=Yl last /\
YaFv s next /\memaddrs next=memaddrs s /\be next=be s /\Yj s msg 8=Word te /\Yj s msg 0=Word ben /\
Ya next(strlit "msg")msg /\Ya next(strlit "te")te /\Ya next(strlit "benv")ben /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Msg At Run;rewrite written_prefix_shape in At,Run.
destruct(YbrF _ _ _ _ _ _ _ _ _ At Run)as(m & u & V & At1 & R1 & F1).
rewrite Msg in V;injection V as <-.
destruct(YbrF _ _ _ _ _ _ _ _ _ At1 R1)as(te & v & ReadTe & At2 & R2 & F2).
destruct(YbrF _ _ _ _ _ _ _ _ _ At2 R2)as(ben & w & ReadBen & At3 & R3 & F3).
destruct(YJb _ _ _ _ ReadTe)as(m & Local & Te).
unfold Ya in Local;cbn[set_var set_locals locals]in Local;rewrite FLOOKUP_UPDATE in Local;injection Local as <-.
destruct(YJb _ _ _ _ ReadBen)as(m & Local & Ben).
unfold Ya in Local;cbn[set_var set_locals locals]in Local;rewrite !FLOOKUP_UPDATE in Local;injection Local as <-.
match type of R3 with evaluate(_,?x)=_=>set(caller:=x)in * end.
assert(Gc:scan caller)by(exact(Yyt s caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M eq_refl eq_refl eq_refl eq_refl Own Gr)).
destruct(Yfr3 root start caller w _ Yazt raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
M Gc Own At3 R3)as(hp & stop & next & last & Ptr & Written & New & G & Vis & End & F4 & Names & Loc & Keep).
exists hp,stop,next,last,te,ben;split;[exact Ptr|split;[exact Written|split;[exact New|split;[exact G|split;[exact Vis|split;[exact End|]]]]]].
split;[now rewrite F1,F2,F3,F4|split;[exact Names|]].
pose proof(YbN _ _ _ _ Vis)as Dom;pose proof(YbN _ _ _ _ At)as D0.
pose proof(reached_byte_order _ _ _ _ Vis)as Byte;pose proof(reached_byte_order _ _ _ _ At)as B0.
split;[congruence|split;[congruence|split;[exact Te|split;[exact Ben|]]]].
repeat split;try exact Keep;unfold Ya;rewrite Loc by discriminate;unfold caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QSP.

Module QaiG.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import Qao0 QtS Qj6 Qjn.
Import Qao Q3N QrW QbD QjZ.
Import asm.
Import panLang.
Import Qa8 QSP Qap1 Qpp Qap QfL Qe2 QaB.
Local Opaque evaluate Yi.
Definition sender_read:exp 64:=panLang.Load One(Op Add[Var Local(strlit "te");Const(n2w 0)]).
Definition Ybnl:prog 64:=match Yazt with Seq _ q=>q|_=>Skip end.
Example written_first_site:Yazt=Seq(YbrJ sender_read)Ybnl.
Proof. reflexivity. Qed.
Local Opaque Ybnl.
Local Example setter_safe:evm_safe_callee 12(strlit "htab_set")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiML {F}(s t:state 64 F)e q raised ret:
code s=Yi ->evaluate(Seq(YbrJ e)q,s)=(Ydq raised ret,t) ->
exists u,evaluate(YbrJ e,s)=(None,u) /\evaluate(q,u)=(Ydq raised ret,t).
Proof.
intros C E;destruct raised;[|exact(YaB(YbrJ e)q s t ret eq_refl E)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YbrJ e,s))as[[r|]u]eqn:B;[|exists u;auto].
injection E as -> _;exfalso;exact(YcfY _ _ _(YmM 12 _ setter_safe)s u ret C B).
Qed.

Theorem YlTj {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y7g=Some(ValWord msg) ->
reached root start Ycy s ->evaluate(Ycy,s)=(Ydq raised ret,t) ->
exists tab stop next last te ben,Yo s tab /\Yo next stop /\aligned 3 stop /\w2n tab+88<=w2n stop<=w2n Yy /\
Ya next(strlit "written")tab /\YHO next stop tab 20 24(Yvl YzC tab 24) /\scan next /\
reached root start Ybnl next /\evaluate(Ybnl,next)=(Ydq raised ret,last) /\Yl t=Yl last /\
YaFv s next /\Yj s msg 8=Word te /\Yj s msg 0=Word ben /\
Ya next(strlit "msg")msg /\Ya next(strlit "te")te /\Ya next(strlit "benv")ben /\
forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Rd Root Run.
destruct(YhFw root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab & stop & gate & last & te & ben & H & Written & New & G & Vis & Tail & Frame & Names & D & B & Tv & Bv & Lm & Lt & Lb & Keep).
assert(Mg:mapped gate).
{ split;[|rewrite D;exact(proj2 M)].
pose proof(YlG _ _ _ _ Vis)as V;pose proof(YlG _ _ _ _ Root)as R;pose proof(proj1 M);congruence. }
rewrite written_first_site in Vis,Tail.
destruct(YiML _ _ _ _ _ _(proj1 Mg)Tail)as(next & Insert & End).
destruct(YcQG _ _ _ _ _ Mg Written New Insert)as(Gl & Loc & Ptr & Ready & Kept).
pose proof New as(Hp & Al & Size & _).
destruct(evaluate_invariants _ _ _ _ Insert)as(D1 & _ & B1 & _).
assert(Old:forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory next a=memory s a).
{ intros a Out;rewrite Kept by exact Out;apply Keep;lia. }
assert(Scan:scan next).
{ refine(Yad5 s next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab stop 48
ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H Ptr Al ltac:(lia)_(eq_trans D1 D) (eq_trans B1 B)_).
- intros k InK;rewrite Gl;exact(Names k InK).
- intros;apply Old;tauto. }
exists tab,stop,next,last,te,ben;split;[exact H|split;[exact Ptr|split;[exact Al|split;[exact Size|]]]].
assert(Vn:reached root start Ybnl next)by(eapply reached_child;[exact Vis|apply seq_right_run;exact Insert]).
assert(NamesEnd:YaFv s next)by(intros key I;rewrite Gl;exact(Names key I)).
unfold Ya in *;rewrite Loc;exact(conj Written(conj Ready(conj Scan(conj Vn(conj End(conj Frame(conj NamesEnd(conj Tv(conj Bv(conj Lm(conj Lt(conj Lb Old)))))))))))).
Qed.
End QaiG.

Module QamL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Definition YaD6(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "te") &&
(w2n off=?0) &&(w2n v=?1)
|_=>false end.
Definition YNw:=Eval vm_compute in fwd_iter 30(callees Ycy).
Definition YaRC f:=existsb(fun g=>bool_decide(f=g))YNw.
Example sender_scope:
forallb(YaE YaD6 YaRC)(functions guestAst)=true /\
forallb YaRC(callees Ycy)=true /\
excludes_site YaD6 YaRC Ybnl=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yb3t {F} mark(en s:state 64 F)site:
forallb(YaE mark YaRC)(functions guestAst)=true ->
code en=Yi ->reached Ycy en site s ->mark site=true ->lreach Ycy en site s.
Proof.
intros Closed C Visit Mark;destruct(YajC _ _ _ _ Visit)as[R|(p & u & f & args & bd & ls & sh & L & Call & E & Path)];[exact R|].
pose proof((proj1(forallb_forall _ _))(proj1(proj2 sender_scope))_(YI6 _ _ _ _(lreach_sub _ _ _ _ L)Call))as Member.
pose proof(YcV _ _ _ _ C L)as Cu.
pose proof(YaT mark YaRC Closed bd(set_locals ls(dec_clock u))_ _ Cu
(Yeh mark YaRC Closed _ _ _ _ _ _ Cu E Member)Path)as Off;congruence.
Qed.

Lemma YeWn input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->lreach Ycy en site s ->YJ site(strlit "htab_set")xs ->
exists gate tab stop,sourceBase<=w2n tab /\Ya gate(strlit "written")tab /\Yyf gate tab stop 20 24 /\
lreach Ycy en Yazt gate /\lreach Yazt gate site s.
Proof.
intros D start Root R Here.
pose proof(lr0 Ycy en)as P.
rewrite written_prefix_shape in R.
change(lreach Ycy en(Dec(strlit "msg")One Y7g
(Dec(strlit "te")One(YbnI 8)(Dec(strlit "benv")One(YbnI 0)
(DecCall(strlit "written")One(strlit "htab_new")Y9O Yazt))))en)in P.
do 3(adv P R Here).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(cb & cl & cr & created_value & fin & NewEntry & Run & _ & P1 & R1)];[notsite Here|].
destruct(YjbM input ctxt s0 k _ _ _ _ _ _ _ _ D
(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ P))NewEntry Run)as(tab & stop & -> & Base & New).
lazymatch type of R1 with lreach _ ?gate _ _=>exists gate,tab,stop end;split;[exact Base|split;[apply Yr9|split;[exact New|exact(conj P1 R1)]]].
Qed.

Theorem Yg4n input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->reached Ycy en site s ->YaD6 site=true ->
YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,YKf(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct sender_scope as(Closed & Children & Tail).
destruct(YeWn input ctxt s0 k en site s xs D Root
(Yb3t YaD6 en s site Closed(proj1 Me)Visit Mark)Here)
as(gate & tab & stop & Base & Written & New & P1 & R1).
rewrite written_first_site in P1,R1.
destruct(tseq _ _ _ _ _ _ _ P1 R1)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[discriminate Mark| |].
2:{ pose proof(YaT YaD6 YaRC Closed _ _ _ _(YcV _ _ _ _(proj1 Me)P2)Tail(Yac _ _ _ _ R2));congruence. }
destruct(lreach_first _ _ _ _ At)as[(-> & ->)|(p & u & L & _)];[|inversion L].
destruct Here as[_ <-].
eapply YiRO;[exact Ms|exact Base|exact Written|exact New|exact Enter].
Qed.
End QamL.

Module Q3u.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import Qao0 QtS Qj6 Qjn.
Import Qao Q3N QrW QbD QjZ.
Import asm.
Import panLang.
Import Qa8 QSP Qap1 Qpp Qap QfL Qe2 QaB.
Import extra.
Import QDi QaiG Qiu Qdk.
Local Opaque evaluate Yi.
Definition YaxR:=YbnI 32.
Definition recipient_guard:exp 64:=Cmp asm.Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Definition Yaw5:=If recipient_guard(YbrJ YaxR)Skip.
Definition YaFC:=match Ybnl with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Definition value_args:=match Ybnl with DecCall _ _ _ args _=>args|_=>[]end.
Example recipient_prefix_shape:Ybnl=
DecCall(strlit "vz")One(strlit "u256_is_zero")value_args(Seq Yaw5 YaFC).
Proof. reflexivity. Qed.
Local Opaque YaFC value_args.
Definition YSS {F}(s t:state 64 F) (tab:word 64):=
YaFv s t /\memaddrs t=memaddrs s /\be t=be s /\
(exists hp top,Yo s hp /\Yo t top /\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Lemma Ydiq {F}(s t:state 64 F)tab:
YauB s tab ->sourceBase<=w2n tab ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->exists top,Yo t top /\aligned 3 top /\w2n h<=w2n top<=w2n Yy /\
forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->YauB t tab.
Proof.
intros(h & ar & H & A & Max & Ct & Sep)Base D B Move;destruct(Move h H)as(top & Ptr & Al & Size & Keep).
exists top,ar;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|split;[|exact Sep]]]].
refine(Yfr s t h top tab 20 24 3 ar Ct(proj1 Size) (YbS8 _(or_introl eq_refl))eq_refl D B _).
intros b n a Seg In;apply Keep;pose proof(YgU s h tab 20 24 ar Ct Base ltac:(lia)b n Seg)as(_ & _ & Bound).
unfold YA in In;lia.
Qed.
Lemma YiLO {F} root(start s t:state 64 F)raised ret tab ptr:
mapped s ->YauB s tab ->Ya s(strlit "written")tab ->(forall v,eval s YaxR=Some v ->v=ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
reached root start(Seq Yaw5 YaFC)s ->
evaluate(Seq Yaw5 YaFC,s)=(Ydq raised ret,t) ->
exists v,reached root start YaFC v /\evaluate(YaFC,v)=(Ydq raised ret,t) /\
locals v=locals s /\YauB v tab /\YSS s v tab.
Proof.
intros M State W Read Base Fit At E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yaw5,s))as[[r|]v]eqn:Opt.
{ injection E as -> _;destruct raised.
- exfalso;unfold Yaw5 in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate Opt;destruct(negb _);[|rewrite evaluate_eqn in Opt;discriminate Opt].
exact(YcfY(strlit "htab_set") [Var Local(strlit "written");YaxR;Const(n2w 1)]None
(YmM 12(strlit "htab_set")ltac:(vm_compute;reflexivity))s v ret(proj1 M)Opt).
- exfalso;unfold Yaw5 in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _);[exact(YlT(YbrJ YaxR)eq_refl s v ret Opt)|rewrite evaluate_eqn in Opt;discriminate]. }
exists v;split;[eapply reached_child;[exact At|apply seq_right_run;exact Opt]|split;[exact E|]].
unfold Yaw5 in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt;destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- assert(Key:eval s YaxR=Some(ValWord ptr)).
{ destruct(Qav.YbI _ _ _ _ _ Opt Logic.I)as(vs & p & ls & rt & rv & mid & Args & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YaxR;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YaxR)as[a|]eqn:R in Args;[rewrite(Read a R)in R;exact R|discriminate Args]. }
destruct(Yebu s v tab ptr _ M W Key Base Fit State Opt)as(Sv & G & L & Grow & Keep).
destruct(evaluate_invariants _ _ _ _ Opt)as(D & _ & B & _);exact(conj L(conj Sv(conj G(conj D(conj B(conj Grow Keep)))))).
- rewrite evaluate_eqn in Opt;injection Opt as <-;split;[reflexivity|split;[exact State|]].
destruct State as(h & ar & H & _);split;[intros k In;reflexivity|split;[reflexivity|split;[reflexivity|split;[exists h,h;auto using N.le_refl|intros;reflexivity]]]].
Qed.
End Q3u.

Module Qaog.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Definition YaDy(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "msg") &&
(w2n off=?32) &&(w2n v=?1)
|_=>false end.
Example recipient_scope:
forallb(YaE YaDy YaRC)(functions guestAst)=true /\
excludes_site YaDy YaRC YaFC=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YgOU input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->reached Ycy en site s ->YaDy site=true ->
YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,YKf(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct recipient_scope as(Closed & Tail).
destruct(YeWn input ctxt s0 k en site s xs D Root
(Yb3t YaDy en s site Closed(proj1 Me)Visit Mark)Here)
as(gate & tab & stop & Base & Written & New & P & R).
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[discriminate Mark| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> & _)|(? & ? & L & _)];[discriminate Mark|inversion L]. }
destruct(YcQG _ _ _ _ _ Mg Written New Run1)as(_ & Loc & Ptr & Owned & _).
pose proof New as(_ & Al & Size & _).
pose proof(YdJ4 z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YP _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(rd & rl & rr & rv & mid & Call & Read & _ & P3 & R3)];[discriminate Mark|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in *.
destruct Call as(vs & Args & Look & _);rewrite(proj1 Mz)in Look.
pose proof(YbP 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look
(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yo cond stop)by(unfold Yo;rewrite Gl;exact Ptr).
assert(Sc:YauB cond tab).
{ apply(Ydiq z cond tab State Base Dom Byte).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> & _)|[At|(u & _ & P4 & R4)]];[discriminate Mark| |].
2:{ pose proof(YaT YaDy YaRC Closed _ _ _ _(YcV _ _ _ _(proj1 Me)P4)Tail(Yac _ _ _ _ R4));congruence. }
unfold Yaw5 in At.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> & _)|(w & _ & _ & In)];[discriminate Mark|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? & L & _)];try solve[inversion L|discriminate Mark].
destruct Here as[_ <-];eapply Ydiu;[exact Ms|exact Base|exact Wc|exact Sc|exact Enter].
Qed.
End Qaog.

Module Qbzp.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import Qao0 QtS Qj6 Qjn.
Import Qao Q3N QrW QbD QjZ.
Import asm.
Import panLang.
Import Qa8 QSP Qap1 Qpp Qap QfL Qe2 QaB.
Import extra.
Import QDi QaiG Qiu Qdk.
Import Qbl Qbg Q3u QyY Qbe.
Local Opaque evaluate Yi.
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example zero_safe:evm_safe_callee 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YhJa {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y7g=Some(ValWord msg) ->
Ysb s msg bs ->reached root start Ycy s ->evaluate(Ycy,s)=(Ydq raised ret,t) ->
exists tab gate last te ben,Yo s tab /\YauB gate tab /\scan gate /\YSS s gate tab /\
reached root start YaFC gate /\evaluate(YaFC,gate)=(Ydq raised ret,last) /\Yl t=Yl last /\
Yj s msg 8=Word te /\Yj s msg 0=Word ben /\
Ya gate(strlit "written")tab /\Ya gate(strlit "msg")msg /\Ya gate(strlit "te")te /\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd(ptr & Lower & Upper & _ & Recipient)Root Run.
destruct(YlTj root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab & stop & gate & outer & te & ben & H & Hp & Al & Size & W & Ready & Sg & Visit & Tail & Frame & Names & Tv & Bv & Lm & Lt & Lb & Keep).
pose proof(proj1(proj1 Gr))as(base & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(C:code gate=Yi)by(rewrite(YlG _ _ _ _ Visit),<-(YlG _ _ _ _ Root);exact(proj1 M)).
assert(D:memaddrs gate=memaddrs s)by(rewrite(YbN _ _ _ _ Visit),(YbN _ _ _ _ Root);reflexivity).
assert(B:be gate=be s)by(rewrite(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(YdJ4 gate tab stop Hp Al(proj2 Size)ltac:(lia)Ready)as State.
rewrite recipient_prefix_shape in Visit,Tail.
destruct(Ya4j raised root start gate outer(strlit "vz")One _ _ _ ret C
(YmM 2 _ zero_safe)Visit Tail)as(vs & p & ls & rt & val & mid & last & Args & Look & Call & E & Next & RunIf & Finish).
set(v:=set_var(strlit "vz")val(set_locals(locals gate)mid))in *.
rewrite C in Look.
pose proof(YbP 2 _ zero_reader vs p ls rt Look(set_locals ls(dec_clock gate))mid _ C E)as Data.
assert(Mem:memory v=memory gate)by(exact(f_equal fst Data)).
assert(Gl:globals v=globals gate)by(exact(f_equal snd Data)).
destruct(evaluate_invariants _ _ _ _ E)as(Dv & _ & Bv' & _).
assert(Mv:mapped v)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|change(memaddrs mid=ordinaryDomain);rewrite Dv;change(memaddrs gate=ordinaryDomain);rewrite D;exact(proj2 M)]).
assert(Hv:Yo v stop)by(unfold Yo;rewrite Gl;exact Hp).
assert(Sv:YauB v tab).
{ apply(Ydiq gate v tab State ltac:(lia)Dv Bv').
intros h Hh;unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as <-.
exists stop;split;[exact Hv|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Loc:forall k,k<>strlit "vz" ->FLOOKUP(locals v)k=FLOOKUP(locals gate)k).
{ intros k Ne;unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Msg:Ya v(strlit "msg")msg)by(unfold Ya;rewrite Loc by discriminate;exact Lm).
assert(Wv:Ya v(strlit "written")tab)by(unfold Ya;rewrite Loc by discriminate;exact W).
assert(Rv:forall z,eval v YaxR=Some z ->z=ValWord ptr).
{ change(forall z,eval v(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some z ->z=ValWord ptr).
intros z E0;change(match eval v(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs v)(memory v)(structs v)|_=>None end=Some z)in E0.
rewrite(Ybc _ _ _ _ Msg)in E0;cbn[mem_load mem_load_f]in E0.
cbn[ValWord]in E0;destruct(classical_dec _)in E0;try discriminate E0.
unfold Yj in Recipient;rewrite Mem,Keep in E0 by(left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia).
rewrite Recipient in E0;injection E0 as <-;reflexivity. }
destruct(YiLO root start v last raised ret tab ptr Mv Sv Wv Rv Lower ltac:(lia)Next RunIf)
as(z & At & End & Lz & Sz & Gz & Dz & Bz & (hv & hz & Pv & Pz & Growth) & Kept).
unfold Yo in Hv,Pv;rewrite Hv in Pv;injection Pv as <-.
pose proof Sz as(h & ar & Ph & Az & Hz & _);unfold Yo in Ph,Pz;rewrite Pz in Ph;injection Ph as <-.
assert(Old:forall a,w2n a+8<=w2n tab \/ w2n Yy<=w2n a ->memory z a=memory s a).
{ intros a Out;rewrite Kept by exact Out;rewrite Mem;apply Keep;lia. }
assert(G:YaFv s z)by(intros k I;rewrite(Gz k I),Gl;exact(Names k I)).
assert(Dend:memaddrs z=memaddrs s)by(exact(eq_trans Dz(eq_trans Dv D))).
assert(Bend:be z=be s)by(exact(eq_trans Bz(eq_trans Bv' B))).
assert(Scan:scan z).
{ refine(Yad5 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab hz 48 ltac:(lia)ltac:(lia)ltac:(lia)
M(proj1 Gr)(proj2 Gr)Own H Pz Az ltac:(lia)G Dend Bend _);intros;apply Old;tauto. }
exists tab,z,last,te,ben;split;[exact H|split;[exact Sz|split;[exact Scan|split]]].
- split;[exact G|split;[exact Dend|split;[exact Bend|split;[exists tab,hz;split;[exact H|split;[exact Pz|lia]]|exact Old]]]].
- split;[exact At|split;[exact End|split;[exact(eq_trans Frame Finish)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in *;rewrite Lz;repeat split;rewrite Loc by discriminate;assumption.
Qed.
End Qbzp.

Module Q6t.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import Qao0 QtS Qj6 Qjn.
Import Qao Q3N QrW QbD QjZ.
Import asm.
Import panLang.
Import Qa8 QSP Qap1 Qpp Qap QfL Qe2 QaB.
Import extra.
Import QDi QaiG Qiu Qdk.
Import Qbl Qbg Q3u QyY Qbe.
Import Qbzp.
Local Opaque evaluate Yi.
Definition Yjc:=match YaFC with DecCall _ _ _ _ q=>q|_=>Skip end.
Example second_binding_shape:YaFC=DecCall(strlit "set_for")One(strlit "htab_new")Y9O Yjc.
Proof. reflexivity. Qed.
Local Opaque Yjc.

Theorem Yf1g {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y7g=Some(ValWord msg) ->
Ysb s msg bs ->reached root start Ycy s ->evaluate(Ycy,s)=(Ydq raised ret,t) ->
exists written second stop gate last te ben,Yo s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
YEZ gate Yl3 written 20 24 second /\Yyf gate second stop 20 24 /\scan gate /\YSS s gate written /\
reached root start Yjc gate /\evaluate(Yjc,gate)=(Ydq raised ret,last) /\Yl t=Yl last /\
Yj s msg 8=Word te /\Yj s msg 0=Word ben /\
Ya gate(strlit "written")written /\Ya gate(strlit "set_for")second /\
Ya gate(strlit "msg")msg /\Ya gate(strlit "te")te /\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd Rec Root Run.
destruct(YhJa root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec Root Run)
as(tab & gate & outer & te & ben & H & State & Sg & (Names & D & B & Grow & Keep) & At & Tail & Frame & Tv & Bv & W & Lm & Lt & Lb).
assert(Mg:mapped gate).
{ split;[rewrite(YlG _ _ _ _ At),<-(YlG _ _ _ _ Root);exact(proj1 M)|rewrite D;exact(proj2 M)]. }
pose proof(proj1(proj1 Gr))as(base & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Rec as(ptr & Lower & Upper & _).
assert(Base:sourceBase<=w2n tab)by lia.
rewrite second_binding_shape in At,Tail.
destruct(Yfr3 root start gate outer(strlit "set_for")Yjc raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
Mg Sg Own At Tail)as(second & stop & z & last & Hp & Sf & New & Sz & Atz & End & Fz & Nz & Loc & Kept).
pose proof New as(Pz & Az & Size & _).
pose proof(YcCo gate Yl3 tab 20 24 second State Base ltac:(lia)Hp)as Within.
assert(Dz:memaddrs z=memaddrs gate)by(rewrite(YbN _ _ _ _ Atz),(YbN _ _ _ _ At);reflexivity).
assert(Bz:be z=be gate)by(rewrite(reached_byte_order _ _ _ _ Atz),(reached_byte_order _ _ _ _ At);reflexivity).
assert(Ret:YEZ z Yl3 tab 20 24 second).
{ refine(YcCn gate z _ _ _ _ 3 second Within Base ltac:(lia) (YbS8 _(or_introl eq_refl))eq_refl Dz Bz _ _).
- intros h Hh;unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as <-;exists stop;split;[exact Pz|split;[exact Az|lia]].
- intros c _ Fit;apply Kept;now left. }
assert(Order:w2n tab+88<=w2n second).
{ destruct Within as(h & ar & _ & _ & _ & Ct & _ & Bound).
exact(Bound tab 88(or_introl(conj eq_refl eq_refl))). }
exists tab,second,stop,z,last,te,ben;split;[exact H|split;[exact Base|split;[exact Order|split;[exact Ret|split;[exact New|split;[exact Sz|split]]]]]].
- split;[intros k I;rewrite(Nz k I);exact(Names k I)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|split]]].
+ exists tab,stop;split;[exact H|split;[exact Pz|lia]].
+ intros a Out;rewrite Kept;[now apply Keep|destruct Out;[left|right];lia].
- split;[exact Atz|split;[exact End|split;[exact(eq_trans Frame Fz)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in *;repeat split;try exact Sf;rewrite Loc by discriminate;assumption.
Qed.
End Q6t.

Module Qauq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QcA Qdw QiB Qjv Qf9 QcS Qbi Qau Qaj Qax QG QQ QN QT QJ Qaf Qao Qao0 QbI Qa4 Qe0 Qar QaG Qiu QlZ Qbh5 QlG QU QdP Qab Qcr Qdk.
Open Scope N_scope.
Local Opaque evaluate.

Import QahX Qzv QDi Q3u Q6t QacU Qac Qad.
Theorem Yg2Z input ctxt s0 k s b ls rt rv fin written:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaFC s ->
YauB s written ->sourceBase<=w2n written ->Ya s(strlit "written")written ->
QJ.entry_call s(strlit "htab_new")Y9O b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
let gate:=set_var(strlit "set_for")rv(set_locals(locals s)fin)in
exists second,rv=ValWord second /\w2n written+88<=w2n second /\Yh0 gate written second /\
Ya gate(strlit "written")written /\Ya gate(strlit "set_for")second.
Proof.
intros D start At State Base Named Enter Run gate.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite second_binding_shape in At;destruct constructor_heap_checks as(W & I & B).
destruct(Ya0j start s Ya29(DecCall(strlit "set_for")One(strlit "htab_new")Y9O Yjc)M(Yad _ _ _ D)W I eq_refl eq_refl B eq_refl At)
as(second & Ptr & Base2 & High & Align).
destruct(YbCv s b ls rt(proj1 Ms)Enter)as(-> & K & Cap).
destruct(Y4k(set_locals ls(dec_clock s))fin second 20 24 4 rv Ms Ptr Base2 High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(-> & stop & New).
pose proof New as(End & Al & Size & _).
pose proof(YcCo s Yl3 written 20 24 second State Base ltac:(lia)Ptr)as Within.
assert(Order:w2n written+88<=w2n second).
{ destruct Within as(h & ar & _ & _ & _ & _ & _ & Bound);exact(Bound written 88(or_introl(conj eq_refl eq_refl))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:YEZ gate Yl3 written 20 24 second).
{ refine(YcCn s gate _ _ _ _ 3 second Within Base ltac:(lia) (YbS8 _(or_introl eq_refl))eq_refl Dom Byte _ _).
- intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;exists stop;split;[exact End|split;[exact Al|lia]].
- intros cell _ Low;exact(Yafw(set_locals ls(dec_clock s))fin second _ Ms Ptr High Run cell Low). }
exists second;split;[reflexivity|split;[exact Order|split;[exact(Yacg gate written second stop Base Order Old New)|]]].
unfold gate,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Named|reflexivity].
Qed.
End Qauq.

Module QaoD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Definition Yc4z {F}(en:state 64 F):=forall u tab value,
lreach Ycy en(Seq Yaw5 YaFC)u ->Ya u(strlit "written")tab ->
eval u YaxR=Some value ->exists ptr,value=ValWord ptr /\sourceBase<=w2n ptr /\w2n ptr+27<=w2n tab.

Lemma YguD {F}(s t:state 64 F)tab:
mapped s ->YauB s tab ->Ya s(strlit "written")tab ->
(forall v,eval s YaxR=Some v ->exists ptr,v=ValWord ptr /\sourceBase<=w2n ptr /\w2n ptr+27<=w2n tab) ->
evaluate(Yaw5,s)=(None,t) ->Ya t(strlit "written")tab /\YauB t tab.
Proof.
intros M State W Keys Opt;unfold Yaw5 in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(Qav.YbI _ _ _ _ _ Opt Logic.I)as(vs & p & ls & rt & rv & mid & Args & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YaxR;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YaxR)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr & -> & Lo & Hi).
destruct(Yebu s t tab ptr _ M W R Lo Hi State Opt)as(Sv & _ & Names & _).
split;[unfold Ya;rewrite Names;exact W|exact Sv].
- rewrite evaluate_eqn in Opt;injection Opt as <-;auto.
Qed.

Theorem Yks1 input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->lreach Ycy en site s ->
YJ site(strlit "htab_set")xs ->YaD6 site=false ->YaDy site=false ->
Yc4z en ->exists gate written second,
lreach Ycy en Yjc gate /\lreach Yjc gate site s /\
w2n written+88<=w2n second /\Yh0 gate written second /\
Ya gate(strlit "written")written /\Ya gate(strlit "set_for")second.
Proof.
intros D start Root Lex Here Sender Recipient Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.

destruct(YeWn input ctxt s0 k en site s xs D Root
Lex Here)
as(gate & tab & stop & Base & Written & New & P & R).
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[notsite Here| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> & _)|(? & ? & L & _)];[discriminate Sender|inversion L]. }
destruct(YcQG _ _ _ _ _ Mg Written New Run1)as(_ & Loc & Ptr & Owned & _).
pose proof New as(_ & Al & Size & _).
pose proof(YdJ4 z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YP _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(rd & rl & rr & rv & mid & Call & Read & _ & P3 & R3)];[notsite Here|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in *.
destruct Call as(vs & Args & Look & _);rewrite(proj1 Mz)in Look.
pose proof(YbP 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look
(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yo cond stop)by(unfold Yo;rewrite Gl;exact Ptr).
assert(Sc:YauB cond tab).
{ apply(Ydiq z cond tab State Base Dom Byte).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }

destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> & _)|[At|(u & Opt & P4 & R4)]];[notsite Here| |].
{ unfold Yaw5 in At;destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> & _)|(w & _ & _ & In)];[notsite Here|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? & L & _)];try solve[inversion L|discriminate Recipient|notsite Here]. }
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ P3))as Mc.
destruct(YguD cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(Wu & Su).
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> & _)|(body & ls & rt & bound_value & fin & Enter & Run & _ & P5 & R5)];[notsite Here|].
destruct(Yg2Z input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second & Id & Order & Pair & First & Second).
eexists;exists tab,second;exact(conj P5(conj R5(conj Order(conj Pair(conj First Second))))).
Qed.
End QaoD.

Module QcsH.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfZ QaB QbL Qad QLN QcA Qae Qdw QU QT QN QJ Qao Qaf QaaY QaX QaC QaJ QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbwq QZ QMk QbU QbK Qs1 Qaj Qam Qc5.
Local Opaque guestAst Yi.


Import lemmas.
Import QaNp QaQn QbSQ Qafy Qagq Qaa Qa3 Qcr QjK Qi8 Qro QyI.

Import Qblv QXa QYb Q9V Qtg QMC Qby Qt4 Qxf Qab QbV Qau QJh QrW QQ.

Import Qays QaCl QaGX.

Import Qb23 Qtd QdP Qzo.

Import QyX QG4 QrK Qge QaMf QaK7 QxD QaD.
Local Opaque evaluate Yi guestAst.

Import Qay4 Qik QbjC Qbd Qdl QaM Qbe QbD Qay2 QbhS.
Definition YeCW del:=Dec(strlit "klen")One Ya5A(Ycjh(YcVe del)).
Lemma Yjln {F}(en u:state 64 F)del hp log count tab x y addr de dv dst v:
code en=Yi ->Yo en hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->
w2n count<YbC ->w2n log+YH<=w2n addr ->
Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(YeCW del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J N Room Fit T Old L Dest Value.
apply Yl1 in L;destruct L as[[Eq _]|(vv & Read & Sh & L)];[discriminate Eq|].
destruct(Ya0a vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in *.
apply Yhi in L;destruct L as[[Eq _]|(pc & ls & rt & val & z & Entry & Alloc & Sh1 & Got & L)];[discriminate Eq|].
destruct Entry as(vs & Av & Look & Tick).
assert(Klen:Ya e(strlit "klen")bytes)by apply YaS.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as <-.
change(code e=Yi)in C;unfold lookup_code in Look;rewrite C,Yet in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z bytes val C eq_refl Alloc)
as(base & Ptr & Bound & Limit & -> & Mem & G)end.
change(Yo en base)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in *.
apply Yew in L;destruct L as[[Eq _]|[L|(after & Copy & L)]];[discriminate Eq|sfree L|].
assert(K:Ya a(strlit "kc")hp)by apply YaS.
assert(B:Ya a(strlit "klen")bytes)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
destruct(QfZ.copy_call_range a after(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))
hp(w2n bytes)Ca K ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)
ltac:(pose proof(w2n_lt(Yaa hp bytes));lia)Copy)as(Loc & _).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ YzT Ycqg eq_refl a after _ Ca Copy).
change(globals a=globals en |+(strlit "heap_ptr",ValWord(Yaa hp bytes)))in G.
apply(Yjsz after u del log count tab hp x y addr de dv dst v);try assumption.
- rewrite Gl,G,FLOOKUP_UPDATE;exact J.
- rewrite Gl,G,FLOOKUP_UPDATE;exact N.
- unfold Ya;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold Ya;rewrite Loc;exact K.
- rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old.
Qed.
End QcsH.

Module Qs2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QeH QT Qah Qax QaU QiB Qba QaD Qbk Qbi QcS QQ Qf9 Qaf QJ QN QLN QG Qjv Qad Qae.

Open Scope N_scope.

Local Definition YZE(p:prog 64):bool:=
match p with
| DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
| _=>false
end.

Local Definition YkGI allowed:=
filter(fun d=>cut_entry Yd6 YZE(fun f=>
existsb(fun e=>bool_decide(f=fst e))allowed)d)allowed.

Local Fixpoint before_journal_functions fuel allowed:=
match fuel with O=>allowed | S n=>before_journal_functions n(YkGI allowed)end.

Local Definition YhI1:=Eval vm_compute in
List.map fst(before_journal_functions 12(filter(fun d=>YLF(fst d))(functions guestAst))).
Local Definition YaiN f:=existsb(fun n=>bool_decide(f=n))YhI1.

Local Example journal_entry_checks:
forallb(YaE YZE QiB.writer_family)(functions guestAst)=true /\
forallb(YaE YZE Yjl)(functions guestAst)=true /\
excludes_site YZE Yjl Yf2=true /\
forallb(cut_entry Yd6 YZE YaiN)(functions guestAst)=true /\
Ye0 Yd6 YZE YaiN QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_bodies_marked:
YZE(Yh guestFn_jset)=true /\
YZE(Yh guestFn_jdel)=true /\
Ye0 Yd6 YZE YaiN(Yh guestFn_jset)=false /\
Ye0 Yd6 YZE YaiN(Yh guestFn_jdel)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi guestAst.

Theorem YeWa {F}(start s:state 64 F)body:
mapped start ->base_addr start=n2w sourceBase ->
(body=Yh guestFn_jset \/body=Yh guestFn_jdel) ->
reached QG.entry_call start body s ->
exists hp log,Yo s hp /\w2n hp<=w2n Yy /\
w2n log+YH<=w2n Yy /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)).
Proof.
intros Map Base Kind At.
destruct journal_bodies_marked as(SetMarked & DeleteMarked & SetCut & DeleteCut).
destruct journal_entry_checks as(Writers & Init & First & Closed & Good).
assert(Mark:YZE body=true)by(destruct Kind as[->| ->];assumption).
assert(Bad:Ye0 Yd6 YZE YaiN body=false)
by(destruct Kind as[->| ->];assumption).
destruct(Ya0j start s YZE body Map Base Writers Init
eq_refl eq_refl First Mark At)as(hp & Heap & _ & Hi & _).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 Map)Good Bad At)
as(q & st & Q & Prefix & Suffix).
pose proof(Yc9 Yd6 _ _ _ _(proj1 Map)Prefix Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YBd start st Map Base Prefix)
as(buf & log & stop & (_ & J & Cap & _) & _ & Bounds).
pose proof(YN _ _(proj1 Map)_ _ Prefix)as Code.
assert(Keep:forall key,Y3l key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yam _ _ All _ _ _ _ Code Stable Suffix)). }
destruct journal_globals_fixed as[J0 C0].
exists hp,log;rewrite(Keep _ J0),(Keep _ C0);repeat(first[assumption|split]);lia.
Qed.
End Qs2.

Module QaWR.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfZ QaB QbL Qad QLN QcA Qae Qdw QU QT QN QJ Qao Qaf QaaY QaX QaC QaJ QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbwq QZ QMk QbU QbK Qs1 Qaj Qam Qc5.
Local Opaque guestAst Yi.


Import lemmas.
Import QaNp QaQn QbSQ Qafy Qagq Qaa Qa3 Qcr QjK Qi8 Qro QyI.

Import Qblv QXa QYb Q9V Qtg QMC Qby Qt4 Qxf Qab QbV Qau QJh QrW QQ.

Import Qays QaCl QaGX.

Import Qb23 Qtd QdP Qzo.

Import QyX QG4 QrK Qge QaMf QaK7 QxD QaD.
Local Opaque evaluate Yi guestAst.

Import Qay4 Qik QbjC QaM Qbe QbD Qay2 QbhS.

Import QcsH Qs2.
Definition YJU(del:bool):=Yh(if del then guestFn_jdel else guestFn_jset).
Definition YjkZ(del:bool):=if del then YaAG else journal_guard.
Definition YcU8 del:=Seq(YjkZ del)(YeCW del).
Definition Ydhq(del:bool):=if del then Seq Y98(YcU8 true)else YcU8 false.

Lemma Yjk0 {F}(en u:state 64 F)del hp log tab x y addr de dv dst v:
code en=Yi ->Yo en hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
w2n log+YH<=w2n addr ->Ya en(strlit "t")tab ->
FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(YcU8 del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J Cap Fit T Old L Dest Value.
apply Yew in L;destruct L as[[Eq _]|[L|(after & Guard & L)]];[discriminate Eq|destruct del;sfree L|].
assert(Gr:after=en /\exists n,FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbC).
{ destruct del;[exact(YaUF _ _ _ C Cap Guard)|exact(YaBs _ _ _ C Cap Guard)]. }
destruct Gr as(-> & n & N & Room).
exact(Yjln en u del hp log n tab x y addr de dv dst v C Hp Hi J N Room Fit T Old L Dest Value).
Qed.

Lemma YgF8 {F}(s t:state 64 F):evaluate(Y98,s)=(None,t) ->t=s.
Proof.
intros G;rewrite evaluate_eqn in G;cbn[Y98 evaluate_body]in G;
destruct(eval s Ybu1)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;
[rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;discriminate G|rewrite evaluate_eqn in G;now injection G].
Qed.
Theorem Yjdf input ctxt s0 k del en u tab addr de dv dst v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YJU del)en ->Ya en(strlit "t")tab ->scratchStart<=w2n addr ->
lreach(YJU del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros D start Origin T High L Dest Value.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Origin)as C.
destruct(YeWa start en(YJU del)M(Yad _ _ _ D)
ltac:(destruct del;[right|left];reflexivity)Origin)as(hp & log & Hp & Hi & Log & J & Cap).
assert(Form:YJU del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](Ydhq del))by(destruct del;reflexivity).
rewrite Form in L;apply Yhi in L;destruct L as[[Eq _]|(pc & ls & rt & val & z & Entry & Get & Sh & Got & L)];[discriminate Eq|].
destruct(YKh val Sh)as(x & y & ->).
destruct Entry as(vs & Av & Look & Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YbP 8(strlit "htab_get")
ltac:(vm_compute;reflexivity)vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in *.
assert(Lex:lreach(YcU8 del)a(Store de dv)u).
{ destruct del;[|exact L]. unfold Ydhq in L;apply Yew in L.
destruct L as[[Eq _]|[L|(st & Skip & L)]];[discriminate Eq|sfree L|rewrite(YgF8 _ _ Skip)in L;exact L]. }
apply(Yjk0 a u del hp log tab x y addr de dv dst v);try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
- unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl;exact Hp.
- change(FLOOKUP(globals z)(strlit "journal")=Some(ValWord log));rewrite Gl;exact J.
- change(FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)));rewrite Gl;exact Cap.
- change(w2n log+YH<=scratchStart)in Log;lia.
- unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaWR.

Module QbSS.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import QyX Qay4 QG4 QrK QcsH Qge QaWR Qs2 Qa3 Qi8 Qcr QdP Qd9 QDK Qao.

 
Lemma YksT {F}(s u:state 64 F)fields tail slot site f args:
(forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->
Ya s(strlit "r")slot ->
(forall(v:state 64 F)off e,locals v=locals s ->List.In(off,e)fields ->exists w,eval v e=Some(Val w)) ->
lreach(Yagi fields tail)s site u ->YJ site f args ->
exists z,lreach tail z site u /\locals z=locals s /\globals z=globals s /\
memaddrs z=memaddrs s /\be z=be s /\Yva(YanB slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e]fs IH];intros s Sizes Bound R Types Path Here.
- exists s;repeat split;try assumption;try reflexivity.
- cbn[Yagi fold_right]in Path.
apply Yew in Path;destruct Path as[[-> _]|[L|(v & Write & Tail)]];[contradiction| |].
{ pose proof(Yfo _ _ _ _ _ _ L Here)as Bad;contradiction. }
destruct(Types s off e eq_refl(or_introl eq_refl))as(w & Scalar).
pose proof(Ycqd s slot off R)as Addr.
pose proof(YaR4 _ _ _ _ _ _ Addr Scalar Write)as(_ & _ & Away).
assert(Same:locals v=locals s /\globals v=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as <-;auto|discriminate Write]. }
destruct Same as(L & G);destruct(evaluate_invariants _ _ _ _ Write)as(D & _ & B & _).
destruct(IH v(fun k x H=>Sizes k x(or_intror H))Bound ltac:(unfold Ya;rewrite L;exact R)
(fun z k x Lv H=>Types z k x(eq_trans Lv L)(or_intror H))Tail Here)as(z & At & Lz & Gz & Dz & Bz & Wz).
exists z;split;[exact At|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold YanB;specialize(Sizes off e(or_introl eq_refl));rewrite Yq by lia;lia.
Qed.

Import Qs6.
Definition publication(del:bool):=if del then YJ5 else YEL.
Definition YcYw(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition YcYv(del:bool):list(exp 64):=
[Var Local(strlit "t");Var Local(strlit "key")]++(if del then[]else[Var Local(strlit "value")]).
Lemma YkjL {F}(s u:state 64 F)del site f args:
lreach(publication del)s site u ->YJ site f args ->
f=YcYw del /\args=YcYv del /\memory u=memory s /\locals u=locals s /\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros Path Here.
change(lreach(Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(YcYw del)(YcYv del))(panLang.Return(Const(n2w 0)))))s site u)in Path
|| (destruct del;cbn[publication YJ5 YEL]in Path).
all:apply Yew in Path;destruct Path as[[-> _]|[L|(v & Step & Path)]];try contradiction;
try solve[pose proof(Yfo _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(YajQ _ _ _ _ Step)as(val & _ & ->);
apply Yew in Path;destruct Path as[[-> _]|[L|(v & _ & L)]];try contradiction;
try solve[pose proof(Yfo _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(? & ? & Edge & _)];[|inversion Edge];
destruct Here as[<- <-];cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.

Lemma YksS {F}(s u:state 64 F)del log n tab key x y site f args:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->w2n log+YH<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(YcVe del)s site u ->YJ site f args ->
f=YcYw del /\args=YcYv del /\Ya u(strlit "t")tab /\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\
Yva(fun a=>w2n log<=w2n a<w2n log+YH)(memory s)(memory u).
Proof.
intros J N Room Fit T K O Path Here.
destruct(Yxp log n Room Fit)as(Pos & End).
set(slot:=YgA log n)in *.
set(fields:=if del then YckV else Ybtp).
assert(Form:YcVe del=Dec(strlit "r")One YaWs(Yagi fields(publication del)))
by(destruct del;reflexivity).
rewrite Form in Path;apply Yl1 in Path;destruct Path as[[-> _]|(v & Read & _ & Path)];[contradiction|].
rewrite(YaHY s log n J N)in Read;injection Read as <-.
set(en:=set_var(strlit "r")(ValWord slot)s)in *.
assert(Sizes:forall off e,List.In(off,e)fields ->off+8<=32)
by(unfold fields;destruct del;intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(z:state 64 F)off e,locals z=locals en ->List.In(off,e)fields ->exists w,eval z e=Some(Val w)).
{ unfold fields;destruct del;intros z i e L[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];
cbn[eval];rewrite ?L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;
first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity]. }
destruct(YksT en u fields(publication del)slot site f args Sizes ltac:(lia)
ltac:(apply YaS)Types Path Here)as(z & At & L & G & _ & _ & W).
destruct(YkjL z u del site f args At Here)as(-> & -> & Mem & Loc & Hp).
split;[reflexivity|split;[reflexivity|split;[|split]]].
- unfold Ya;rewrite Loc,L;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- rewrite Hp,G;reflexivity.
- intros a Out;rewrite Mem;apply(W a);unfold YanB;lia.
Qed.
End QbSS.

Module Qdrk.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfZ QaB QbL Qad QLN QcA Qae Qdw QU QT QN QJ Qao Qaf QaaY QaX QaC QaJ QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbwq QZ QMk QbU QbK Qs1 Qaj Qam Qc5.
Local Opaque guestAst Yi.


Import lemmas.
Import QaNp QaQn QbSQ Qafy Qagq Qaa Qa3 Qcr QjK Qi8 Qro QyI.

Import Qblv QXa QYb Q9V Qtg QMC Qby Qt4 Qxf Qab QbV Qau QJh QrW QQ.

Import Qays QaCl QaGX.

Import Qb23 Qtd QdP Qzo.

Import QyX QG4 QrK Qge QaMf QaK7 QxD QaD.
Local Opaque evaluate Yi guestAst.

Import Qay4 Qik QbjC Qbd Qdl QaM Qbe QbD Qay2 QbhS.
Import QbSS QcsH QaWR Qs2 QdP Qd9.

Definition YgqR {F}(en u:state 64 F)hp log tab del f args:=
f=YcYw del /\args=YcYv del /\Ya u(strlit "t")tab /\
exists next,Yo u next /\w2n hp<=w2n next<=w2n Yy /\YPn en u hp next log.

Lemma YlqL {F}(en u:state 64 F)del hp log count tab x y site f args:
code en=Yi ->Yo en hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->
w2n count<YbC ->w2n log+YH<=dimword 64 ->
Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(YeCW del)en site u ->YJ site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->
YgqR en u hp log tab del f args.
Proof.
intros C Hp Hi J N Room Fit T Old L Here Kind.
apply Yl1 in L;destruct L as[[-> _]|(vv & Read & Sh & L)];[contradiction|].
destruct(Ya0a vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in *.
apply Yhi in L;destruct L as[[-> _]|(pc & ls & rt & val & z & Entry & Alloc & Sh1 & Got & L)];[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct Entry as(vs & Av & Look & Tick).
assert(Klen:Ya e(strlit "klen")bytes)by apply YaS.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as <-.
change(code e=Yi)in C;unfold lookup_code in Look;rewrite C,Yet in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z bytes val C eq_refl Alloc)
as(base & Ptr & Bound & Limit & -> & Mem & G)end.
change(Yo en base)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in *.
apply Yew in L;destruct L as[[-> _]|[L|(after & Copy & L)]];[contradiction| |].
{ pose proof(Yfo _ _ _ _ _ _ L Here)as Inv;
destruct Kind as[->| ->];cbv in Inv;contradiction. }
assert(K:Ya a(strlit "kc")hp)by apply YaS.
assert(B:Ya a(strlit "klen")bytes)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
destruct(QfZ.copy_call_range a after(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))
hp(w2n bytes)Ca K ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)
ltac:(pose proof(w2n_lt(Yaa hp bytes));lia)Copy)as(Loc & CopyFrame).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ YzT Ycqg eq_refl a after _ Ca Copy).
change(globals a=globals en |+(strlit "heap_ptr",ValWord(Yaa hp bytes)))in G.

assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G,FLOOKUP_UPDATE;exact J).
assert(Na:FLOOKUP(globals after)(strlit "journal_n")=Some(ValWord count))by(rewrite Gl,G,FLOOKUP_UPDATE;exact N).
assert(Ta:Ya after(strlit "t")tab)by(unfold Ya;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ka:Ya after(strlit "kc")hp)by(unfold Ya;rewrite Loc;exact K).
assert(Oa:FLOOKUP(locals after)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))
by(rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old).
destruct(YksS after u del log count tab hp x y site f args Ja Na Room Fit Ta Ka Oa L Here)
as(-> & -> & Tu & Hu & W).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]].
exists(Yaa hp bytes);split;[unfold Yo;rewrite Hu,Gl,G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
intros addr Outside Away;rewrite(W addr Away);rewrite(CopyFrame addr)by(destruct Outside;[left|right];lia).
change(memory z addr=memory en addr);now rewrite Mem.
Qed.

Import QX5 Qax Qbi.
Definition YfgS(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")|_=>false end.
Definition YjkQ:=Eval vm_compute in fwd_iter 24(callees(YJU false)++callees(YJU true)).
Definition YdBU f:=existsb(fun k=>bool_decide(f=k))YjkQ.
Example journal_child_checks:
forallb(YaE YfgS YdBU)(functions guestAst)=true /\
forall del,forallb YdBU(callees(YJU del))=true.
Proof. split;[vm_compute;reflexivity|destruct del;vm_compute;reflexivity]. Qed.

Theorem Yjk6 {F}(en u:state 64 F)del hp log tab site f args:
code en=Yi ->Yo en hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
w2n log+YH<=dimword 64 ->Ya en(strlit "t")tab ->
reached(YJU del)en site u ->YJ site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->
YgqR en u hp log tab del f args.
Proof.
intros C Hp Hi J Cap Fit T Visit Here Kind.
destruct(YajC _ _ _ _ Visit)as[L|(p & st & g & xs & body & ls & rt & Lex & Call & Entry & Path)].
2:{ destruct journal_child_checks as(Closed & Children).
pose proof((proj1(forallb_forall _ _))(Children del)_(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Call))as Child.
pose proof(YcV _ _ _ _ C Lex)as Cs.
pose proof(YaT YfgS YdBU Closed body(set_locals ls(dec_clock st))_ _ Cs
(Yeh YfgS YdBU Closed _ _ _ _ _ _ Cs Entry Child)Path)as Off.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];
change(bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=false)in Off;
assert(On:bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=true)by(apply bool_decide_spec;exact Kind);congruence. }
assert(Form:YJU del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](Ydhq del))by(destruct del;reflexivity).
rewrite Form in L;apply Yhi in L;destruct L as[[-> _]|(pc & ls & rt & val & z & Entry & Get & Sh & Got & L)];
[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct(YKh val Sh)as(x & y & ->).
destruct Entry as(vs & Av & Look & Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YbP 8(strlit "htab_get")
ltac:(vm_compute;reflexivity)vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in *.

assert(Guard:lreach(YcU8 del)a site u).
{ destruct del;[|exact L]. unfold Ydhq in L;apply Yew in L.
destruct L as[[-> _]|[L|(st & Skip & L)]];[contradiction| |rewrite(YgF8 _ _ Skip)in L;exact L].
pose proof(Yfo _ _ _ _ _ _ L Here)as Bad;destruct Kind as[->| ->];cbv in Bad;contradiction. }
apply Yew in Guard;destruct Guard as[[-> _]|[Cut|(st & Check & Cut)]];[contradiction| |].
{ pose proof(Yfo _ _ _ _ _ _ Cut Here)as Bad;destruct Kind as[->| ->];destruct del;cbv in Bad;contradiction. }
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(CapA:FLOOKUP(globals a)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Cap).
assert(Gr:st=a /\exists n,FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbC).
{ destruct del;[exact(YaUF _ _ _ Ca CapA Check)|exact(YaBs _ _ _ Ca CapA Check)]. }
destruct Gr as(-> & n & N & Room).
assert(Ha:Yo a hp)by(unfold Yo;unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Hp).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact J).
assert(Ta:Ya a(strlit "t")tab)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(YlqL a u del hp log n tab x y site f args Ca Ha Hi Ja N Room Fit Ta
ltac:(unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Cut Here Kind)
as(-> & -> & Tu & next & Ptr & Bound & Frame).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]];exists next;split;[exact Ptr|split;[exact Bound|]].
intros addr Outside Away;rewrite(Frame addr Outside Away);change(memory z addr=memory en addr);now rewrite Mem.
Qed.
End Qdrk.

Module QcYo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsF QN QT QJ Qaf QG Qaa QbB Qax QaU Qty QiB Qf9 QhP Qbi Qae QQ Qao Qam QU Qat Qah QbO QcA QaD2 QiM Qau Qaj Qadn QbU Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnU Qa3 QdP QaGX QLN Q9V.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qcr.
Import Qavw Qvl QbU Qadn Qad Qays.

Import QJK QxD Qtd QlZ Qh7 Qso QaG Qe0 Qa4 Qar QbA QZ QXa Qblv Qro Qafy Qagq.
Example delete_calls_read:forall p,forallb(fun f=>checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f)
(callees(Yh guestFn_htab_del))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem YipP {F}(s:state 64 F)args b ls rt addr r:
code s=Yi ->QJ.entry_call s(strlit "htab_del")args b ls rt ->
YbFn(set_locals ls(dec_clock s))r ->scratchStart<=w2n addr ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High.
pose proof Enter as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Yf59 Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Ready as(_ & T & h & _ & _ & _ & Contents).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Head & Nodes & Ord) & _).
pose proof(Qso.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply Y9C;intros q u Visit.
destruct(YajC _ _ _ _ Visit)as[L|(p & st & f & xs & body & loc & sh & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v Dest Value.
match type of L with lreach _ _(Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
* refine(YdzP s u(strlit "htab_del")args _ ls rt(Yv r)addr _ _ dst v
ltac:(right;left;reflexivity)C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n Yy)with scratchStart in Ord;lia.
-- pose proof(w2n_lt Yy);lia.
* destruct(Yiod en u r _ _ dst Ready L Hdr Dest)as(Ar & Range).
apply Yb2w;[exact(YdXd(fun d=>negb(hdr_de d))_ _ _ _ _ u v del_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
apply(Yfrn(Yv r)_ _ _ addr dst Ar);[unfold YaFr;change(w2n Yy)with scratchStart in Ord;split;right;lia|exact Range].
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yh guestFn_htab_del))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(delete_calls_read p)f(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(YaMV(fun _=>false)(fun _ _=>true) (Yh guestFn_htab_del)en addr C
ltac:(intros;discriminate)12 p st f xs body loc sh(Yac _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QcYo.

Module QcYp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsF QN QT QJ Qaf QG Qaa QbB Qax QaU Qty QiB Qf9 QhP Qbi Qae QQ Qao Qam QU Qat Qah QbO QcA QaD2 QiM Qau Qaj Qadn QbU Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnU Qa3 QdP QaGX QLN Q9V.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qcr.
Import Qavw Qvl QbU Qadn Qad Qays.

Import QJK QxD Qtd QlZ Qh7 Qso QaG Qe0 Qa4 Qar QbA QZ QXa Qblv Qro Qafy Qagq.
Import Qbh5.
Definition YfpC f:=bool_decide(f=strlit "htab_new_leaf" \/ f=strlit "htab_new_internal").
Definition Yjgc {F}(en:state 64 F)addr:=
forall p st f xs b loc sh,lreach(Yh guestFn_htab_set)en p st ->YJ p f xs ->
YfpC f=true ->QJ.entry_call st f xs b loc sh ->
YeI b(set_locals loc(dec_clock st))addr.
Example insert_calls_read:forall p,forallb(fun f=>YfpC f || checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f)
(callees(Yh guestFn_htab_set))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem Yjgw {F}(s:state 64 F)args b ls rt addr hp r:
code s=Yi ->QJ.entry_call s(strlit "htab_set")args b ls rt ->
YKf(set_locals ls(dec_clock s))hp r ->scratchStart<=w2n addr ->
Yjgc(set_locals ls(dec_clock s))addr ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High Alloc.
pose proof Enter as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C YbfU Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Ready as(_ & T & _ & _ & _ & _ & _ & Contents).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Head & Nodes & Ord) & _).
pose proof(Qso.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply Y9C;intros q u Visit.
destruct(YajC _ _ _ _ Visit)as[L|(p & st & f & xs & body & loc & sh & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v Dest Value.
match type of L with lreach _ _(Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
* refine(YdzP s u(strlit "htab_set")args _ ls rt(Yv r)addr _ _ dst v
ltac:(left;reflexivity)C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n Yy)with scratchStart in Ord;lia.
-- pose proof(w2n_lt Yy);lia.
* apply Yb2w;[exact(YdXd(fun d=>negb(hdr_de d))_ _ _ _ _ u v YbyV Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
refine(Yk8B en u hp r addr _ _ dst Ready Shapes(or_intror High)_ L Hdr Dest).
unfold YaFr;change(w2n Yy)with scratchStart in Ord;split;right;lia.
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yh guestFn_htab_set))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(insert_calls_read p)f(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Read.
apply Bool.orb_true_iff in Read;destruct Read as[Writer|Read].
{ pose proof(Alloc _ _ _ _ _ _ _ Lex Here Writer Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)]. }
pose proof(YaMV(fun _=>false)(fun _ _=>true) (Yh guestFn_htab_set)en addr C
ltac:(intros;discriminate)12 p st f xs body loc sh(Yac _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QcYp.

Module QcFY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ QG Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yf6C(q:prog 64):bool:=match q with
|Store de _=>hdr_de de|StoreByte _ _=>false|_=>true end.
Lemma Yf6e {F}(s:state 64 F)f args b ls rt tab addr:
In f hfams ->code s=Yi ->QJ.entry_call s f args b ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "t")tab ->w2n tab+88<=scratchStart ->
scratchStart<=w2n addr ->forallb Yf6C(subs b)=true ->
(forall p st g xs body loc sh,lreach b(set_locals ls(dec_clock s))p st ->YJ p g xs ->
QJ.entry_call st g xs body loc sh ->YeI body(set_locals loc(dec_clock st))addr) ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros Family C Enter T Fit High Check Calls.
apply Y9C;intros q u Visit.
destruct(YajC _ _ _ _ Visit)as[L|(p & st & g & xs & body & loc & sh & Lex & Here & Entry & Path)].
- pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;refine(YdzP s u f args b ls rt tab addr _ _ dst v Family C Enter T
_ _ L Site Dest Value).
+ right;lia.
+ change scratchStart with(w2n Yy)in Fit;pose proof(w2n_lt Yy);lia.
- pose proof(Calls _ _ _ _ _ _ _ Lex Here Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Local Abbreviation Yari:=(Yh guestFn_htab_grow).
Example grow_writer_checks:forallb Yf6C(subs Yari)=true /\
forall p,forallb(fun f=>bool_decide(f=strlit "memcpy") || checked_writer_sites(fun _=>false)(fun _ _=>true)10 p f)
(callees Yari)=true.
Proof. split;[reflexivity|intro p;vm_compute;reflexivity]. Qed.
Theorem Yjc3 input ctxt s0 k s args b ls rt(tab keys nodes order:word 64)cap stride addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_grow")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->Ya en(strlit "t")tab ->
Yj en tab 80=panSem.Word(n2w cap) ->Yj en tab 8=panSem.Word(n2w stride) ->
YlR tab nodes order cap ->w2n keys+(cap+1)*stride<=w2n nodes ->
scratchStart<=w2n addr ->YeI b en addr.
Proof.
intros D start Enter en At T Cap Stride(Head & Nodes & Ord)Keys High.
assert(C:code s=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ en At).
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yari,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
change(w2n Yy)with scratchStart in Ord.
apply(Yf6e s(strlit "htab_grow")args _ ls rt tab addr ltac:(cbn;tauto)C Enter T ltac:(lia)High(proj1 grow_writer_checks)).
intros p st g xs body loc sh Lex Here Entry.
pose proof((proj1(forallb_forall _ _))(proj2 grow_writer_checks p)g(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
apply Bool.orb_true_iff in Mark;destruct Mark as[Copy|Read].
- apply bool_decide_spec in Copy;subst g.
apply(YdOY st xs body loc sh addr(YcV _ en _ st C Lex)Entry);[|exact High].
refine(Ylu5 en st p xs tab cap stride C T Cap Stride _ _ Lex Here).
+ intros w[->|[->| ->]];lia.
+ intros nm shape a tail u Alloc.
destruct(YaBO input ctxt s0 k nm shape a tail u D
(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Alloc)))as(hp & Ptr & _ & Bound & _).
exists hp;auto.
- exact(YaMV(fun _=>false)(fun _ _=>true)Yari en addr C ltac:(intros;discriminate)
10 p st g xs body loc sh(Yac _ _ _ _ Lex)Here Read Entry).
Qed.
End QcFY.

Module QcFZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qds QdP QT QU Qme Qc9 Qnf QQ Qao QJ Qd9 Qa3 QN Qaa QG QY Qad Qab Qdd Qai Q6X Qwt.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation node_body:=(Yh guestFn_htab_new_node).
Local Abbreviation Yari:=(Yh guestFn_htab_grow).

Lemma YjL9 {F}(en caller:state 64 F)tab:
Ya en(strlit "t")tab ->lreach node_body en Yt0 caller ->
Ya caller(strlit "t")tab /\memory caller=memory en.
Proof.
intros T At;rewrite YagK in At.
pose proof(YiQ(strlit "t")node_body en Yt0 caller eq_refl
ltac:(now rewrite YagK))as Same.
split;[unfold Ya;now rewrite Same|].
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(v & _ & Route)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad & _)|[Left|(m & Test & Next)]];[discriminate Bad| |].
{ pose proof(Yfo _ _ _ _ _ _ Left(conj eq_refl eq_refl:YJ Yt0(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(Yano _ _ _ _ Test)as(w & _ & [(_ & Free)|(_ & ->)]);[exfalso;eapply Ycnw;exact Free|].
unfold Yfoy in Next;destruct(lreach_dec _ _ _ _ _ _ _ Next)as[(Bad & _)|(u & _ & Route2)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route2)as[(Bad & _)|[Left|(z & _ & Rest)]];[discriminate Bad| |].
2:{ pose proof(Yfo _ _ _ _ _ _ Rest(conj eq_refl eq_refl:YJ Yt0(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(Yar0 _ _ _ _ _ _ Left)as[(Bad & _)|(flag & _ & Branch)];[discriminate Bad|].
destruct(negb _)in Branch.
- apply YGB in Branch;destruct Branch as(_ & ->);reflexivity.
- pose proof(Yfo _ _ _ _ _ _ Branch(conj eq_refl eq_refl:YJ Yt0(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I).
Qed.
End QcFZ.

Module QcYq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcFY Qwt QcFZ Qme QJK Qds Qc9 Qd9.
Local Abbreviation node_body:=(Yh guestFn_htab_new_node).
Definition Ygc9(p:prog 64):=match p with Call _ _ _|DecCall _ _ _ _ _=>true|_=>false end.
Lemma YjNe p f xs:In p(subs node_body) ->YJ p f xs ->
p=Yt0 /\f=strlit "htab_grow" /\xs=[Var Local(strlit "t")].
Proof.
intros Site Here;assert(H:Ygc9 p=true)by(destruct p;cbn[YJ]in Here;try contradiction;reflexivity).
assert(I:In p(filter Ygc9(subs node_body)))by(apply filter_In;auto).
change(In p[Yt0])in I;destruct I as[<-|[]];cbn[YJ]in Here;destruct Here as[<- <-];auto.
Qed.
Theorem Yjdo input ctxt s0 k s args b ls rt tab keys nodes order pos size stride cap free next heap addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_new_node")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->Yan3 en tab keys nodes order pos size stride cap free next heap ->
scratchStart<=w2n addr ->YeI b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C & T & ((Head & NR & Ord) & _ & Keys & _) & Header & _).
pose proof Enter as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C YeLj Look)as ->.
change(w2n Yy)with scratchStart in Ord.
apply(Yf6e s(strlit "htab_new_node")args _ ls rt tab addr ltac:(cbn;tauto)C Enter T ltac:(lia)High eq_refl).
intros p st g xs body loc sh Lex Here Entry.
destruct(YjNe p g xs(lreach_sub _ _ _ _ Lex)Here)as(-> & -> & ->).
destruct(YjL9 en st tab T Lex)as(Tst & Same).
pose proof(YcV _ en _ st C Lex)as Cst.
pose proof(YbHY st(strlit "htab_grow")(strlit "t")[]body loc sh ltac:(cbn;tauto)Cst Entry)as Arg.
assert(Inside:reached QG.entry_call start body(set_locals loc(dec_clock st)))by
exact(YQa _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
apply(Yjc3 input ctxt s0 k st _ body loc sh tab keys nodes order cap stride addr D Entry Inside).
- unfold Ya in *;now rewrite Arg.
- change(Yj st tab 80=panSem.Word(n2w cap));unfold Yj;rewrite Same;exact(proj2(Header 80 _(or_intror(or_intror(or_introl eq_refl))))).
- change(Yj st tab 8=panSem.Word(n2w stride));unfold Yj;rewrite Same;exact(proj2(Header 8 _(or_intror(or_intror(or_intror eq_refl))))).
- exact(conj Head(conj NR Ord)).
- exact Keys.
- exact High.
Qed.
End QcYq.

Module QcYr.
Import QCz.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT Qa7 QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QwW.
Import Qc9 QLC.
Import Qa0 Qex.
Import Q7t QHY QnO QfZ QmG Qad Qds Qbd.
Import Parameters.
Import Qao QJ Qa3 Qavw Q6X Qd9 QdP QkV QgM.
 
Theorem YjL3 {F}(s u:state 64 F)q f args tab size stride pos:
Ya s(strlit "t")tab ->
(forall b ls rt id z,QJ.entry_call s(strlit "htab_new_node")[Var Local(strlit "t")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return id),z) ->
exists actual ks ns ord capacity,id=ValWord actual /\ Yzb z tab actual size stride ks ns ord pos capacity) ->
lreach(Yh guestFn_htab_new_leaf)s q u ->YJ q f args ->bulk_f f=true ->Ya2D u f args.
Proof.
intros T Post R Here Bf.
destruct(YeeV f Bf)as[->| ->];[exfalso;pose proof(Yfo _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
unfold Yh in R;cbn[guestFn_htab_new_leaf body]in R.
 
destruct(Ynb _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & id & z & En & Node & Sh & R1)];[notsite Here|].
destruct(Post b ls rt id z En Node)as(actual & ks & ns & ord & capacity & -> & Layout).
set(pre:=set_var(strlit "n")(ValWord actual)(set_locals(locals s)z))in R1.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "n")actual)by exact(YaS _ _ _).
destruct Layout as(Ranges & Ix & Bound & KLow & Room & Small & Len & Str & Key & Nodes & Count & Ord).
 
destruct(QCz.tdecl _ _ _ _ _ _ _ _ _(Qa3.lr0 _ pre)R1)as[(-> & _)|(v1 & E1 & _ & R2)];[notsite Here|].
change(eval pre(YeB 0)=Some v1)in E1;rewrite(Ydn _ _ _ _ Tp(proj1 Len)(proj2 Len))in E1;injection E1 as <-.
set(one:=set_var(strlit "klen")(ValWord(n2w size))pre)in R2.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact Tp]).
destruct(QCz.tdecl _ _ _ _ _ _ _ _ _(Qa3.lr0 _ one)R2)as[(-> & _)|(v2 & E2 & _ & R3)];[notsite Here|].
change(eval one(YeB 8)=Some v2)in E2;rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in E2;injection E2 as <-.
set(two:=set_var(strlit "stride")(ValWord(n2w stride))one)in R3.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")(n2w(w2n actual)))by(rewrite n2w_w2n;repeat(apply Yav;[discriminate|]);exact Ip).
assert(S2:Ya two(strlit "stride")(n2w stride))by exact(YaS _ _ _).
assert(K2:Ya two(strlit "klen")(n2w size))by(apply Yav;[discriminate|exact(YaS _ _ _)]).
 
destruct(lreach_seq _ _ _ _ _ R3)as[(-> & _)|[Rl|(w & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
apply YGB in Rl;destruct Rl as(-> & ->).
cbn[YJ]in Here;destruct Here as[_ <-].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite K2 in A3;injection A3 as <-.
assert(D:eval two YXU=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
{ unfold YXU;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T2(proj1 Key)(proj2 Key)),I2,S2.
change(Some(ValWord(ks+((n2w(w2n actual)*n2w stride)+n2w 0))%w)=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
change(eval two YXU=Some(ValWord d))in A1;rewrite D in A1;injection A1 as <-.
destruct Ranges as(NLow & NRoom & ORoom);change(w2n Yy)with 2952790016 in ORoom.
pose proof(w2n_lt ns)as Lns;change(dimword 64)with 18446744073709551616 in *.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia.
Qed.
End QcYr.

Module Qdrl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcFY Qwt QcFZ Qme Qds Qc9 Qd9.

Import QcYq QcYr Qayt Q6X Qavw QnO QfZ QjK QJK.
Definition alloc_name leaf:=if leaf:bool then strlit "htab_new_leaf" else strlit "htab_new_internal".
Definition Ygz leaf:=Yh(if leaf:bool then guestFn_htab_new_leaf else guestFn_htab_new_internal).
Definition YhAM(q:prog 64):bool:=match q with
|Store de _=>hdr_de de || bc_de de|StoreByte _ _=>false|_=>true end.
Lemma Yfpx leaf:forallb YhAM(subs(Ygz leaf))=true /\
forall(p:prog 64),forallb(fun f=>bool_decide(f=strlit "htab_new_node") || (leaf && bool_decide(f=strlit "memcpy")))
(callees(Ygz leaf))=true.
Proof. destruct leaf;split;[reflexivity|intro;reflexivity|reflexivity|intro;reflexivity]. Qed.
Lemma YhAI {F} leaf(en st:state 64 F)p xs:
lreach(Ygz leaf)en p st ->YJ p(strlit "htab_new_node")xs ->
st=en /\xs=[Var Local(strlit "t")].
Proof.
intros Lex Here;destruct leaf;cbn[Ygz Yh guestFn_htab_new_leaf guestFn_htab_new_internal body]in Lex;
apply Yhi in Lex;destruct Lex as[[-> ->]|(bd & ls & rt & val & z & _ & _ & _ & _ & Tail)];
try solve[cbn[YJ]in Here;destruct Here as[_ <-];split;reflexivity];
pose proof(Yfo _ _ _ _ _ _ Tail Here)as Bad;vm_compute in Bad;contradiction.
Qed.
Theorem Ygap input ctxt s0 k leaf s args b ls rt tab keys nodes order pos size stride cap free next heap addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(alloc_name leaf)args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->Yan3 en tab keys nodes order pos size stride cap free next heap ->
scratchStart<=w2n addr ->YeI b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C & T & ((Head & NR & Ord) & _) & _).
assert(Fam:In(alloc_name leaf)hfams)by(destruct leaf;cbn;tauto).
assert(B:b=Ygz leaf).
{ destruct(YiZu(alloc_name leaf)ltac:(destruct leaf;[left|right];reflexivity))as(ps & rf & Fn).
pose proof Enter as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as Eq;rewrite Eq.
destruct leaf;reflexivity. } subst b.
pose proof(YhAN en tab keys nodes order pos size stride cap free next heap addr Ready High)as Layout.
pose proof(Qso.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply Y9C;intros q u Visit.
destruct(YajC _ _ _ _ Visit)as[L|(p & st & f & xs & bd & loc & sh & Lex & Here & Entry & Path)].
- pose proof((proj1(forallb_forall _ _))(proj1(Yfpx leaf))_(lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;apply Bool.orb_true_iff in Site as[Hdr|BC].
+ refine(YdzP s u _ args _ ls rt tab addr _ _ dst v Fam C Enter T _ _ L Hdr Dest Value).
* right;change(w2n Yy)with scratchStart in Ord;lia.
* pose proof(w2n_lt Yy);lia.
+ destruct leaf;[exact(YjrS en u addr _ _ dst v Layout Shapes L BC Dest Value)|
exact(YjhO en u addr _ _ dst v Layout Shapes L BC Dest Value)].
- pose proof((proj1(forallb_forall _ _))(proj2(Yfpx leaf)p)f(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
assert(S:YeI bd(set_locals loc(dec_clock st))addr).
{ apply Bool.orb_true_iff in Mark;destruct Mark as[Node|Copy].
- apply bool_decide_spec in Node;subst f;destruct(YhAI leaf en st p xs Lex Here)as(-> & ->).
destruct(YdHK en _ _ _ _ _ _ _ _ _ _ _ bd loc sh Ready Entry)as(_ & Child).
exact(Yjdo input ctxt s0 k en _ bd loc sh tab keys nodes order pos size stride cap free next heap addr
D Entry(YQa _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))Here Entry _ _(reached_root _ _))Child High).
- apply Bool.andb_true_iff in Copy as[Lf Copy];subst leaf;apply bool_decide_spec in Copy;subst f.
apply(YdOY st xs bd loc sh addr(YcV _ en _ st C Lex)Entry);[|exact High].
refine(YjL3 en st p _ xs tab size stride pos T _ Lex Here eq_refl).
intros node env rt' id z E Run.
destruct(YdHK en _ _ _ _ _ _ _ _ _ _ _ node env rt' Ready E)as(-> & Child).
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Child Run)as(idx & ks & ns & ord & capacity & Ret & Lay & _).
exists idx,ks,ns,ord,capacity;auto. }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qdrl.

Module QcYs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab QQ Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QdP Qcr QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcFY Qwt QcFZ Qme Qds Qc9 Qd9.

Import QcYq QcYr Qayt Q6X Qavw QnO QfZ QjK.
Import QcYp QaG QZ Qdrl QlZ Qbh5 QJK.
Theorem YgaQ input ctxt s0 k s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_set")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->scratchStart<=w2n addr ->
(exists hp r,YKf en hp r) ->YeI b en addr.
Proof.
intros D start Enter en At High(hp & r & Ready).
pose proof Ready as(M & T & _).
pose proof(proj1 M)as C.
pose proof Enter as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C YbfU Look)as ->.
pose proof(Qso.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply(Yjgw s args _ ls rt addr hp r C Enter Ready High).
intros p st f xs body loc sh Lex Here Writer Entry.
destruct(YdWx en hp r Ready)as(pos & next & live & slots & Rd & _).
pose proof Rd as(_ & _ & ((Head & NR & Ord) & _) & _ & _ & Floor & _).
apply bool_decide_spec in Writer.
destruct(Yk8a en st hp r(n2w 0)p f xs body loc sh Ready Shapes
ltac:(change(w2n(n2w 0:word 64))with 0;lia)
ltac:(unfold YaFr;change(w2n(n2w 0:word 64))with 0;split;left;lia)Lex Here Writer Entry)
as(tab & keys & nodes & order & position & size & stride & capacity & free & n & heap & Child & _).
assert(Origin:reached QG.entry_call start body(set_locals loc(dec_clock st)))by
exact(YQa _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
destruct Writer as[->| ->];
[exact(Ygap input ctxt s0 k true st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)|
exact(Ygap input ctxt s0 k false st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)].
Qed.
End QcYs.

Module Qbey.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfZ QaB QbL Qad QLN QcA Qae Qdw QU QT QN QJ Qao Qaf QaaY QaX QaC QaJ QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbwq QZ QMk QbU QbK Qs1 Qaj Qam Qc5.
Local Opaque guestAst Yi.


Import lemmas.
Import QaNp QaQn QbSQ Qafy Qagq Qaa Qa3 Qcr QjK Qi8 Qro QyI.

Import Qblv QXa QYb Q9V Qtg QMC Qby Qt4 Qxf Qab QbV Qau QJh QrW QQ.

Import Qays QaCl QaGX.

Import Qb23 Qtd QdP Qzo.

Import QyX QG4 QrK Qge QaMf QaK7 QxD QaD.
Local Opaque evaluate Yi guestAst.

Import Qay4 Qik QbjC QaM Qbe QbD Qay2 QbhS.

Import QcsH Qs2.

Import QaWR Qayt QlG Qcr Qavw.
Definition journal_name(del:bool):=if del then strlit "jdel" else strlit "jset".
Definition YcDn f:=bool_decide(f=strlit "htab_set" \/ f=strlit "htab_del").
Definition Yhgu {F} root(en:state 64 F)addr:=forall site s f args b ls rt,
reached root en site s ->YJ site f args ->YcDn f=true ->QJ.entry_call s f args b ls rt ->
YeI b(set_locals ls(dec_clock s))addr.
Definition Yjlb(del:bool):list(varname*shape):=
[(strlit "t",One);(strlit "key",One)]++ (if del then[]else[(strlit "value",One)]).
Example jname_declaration:forall del,FLOOKUP Yi(journal_name del)=Some(Yjlb del,(YJU del,One)).
Proof. destruct del;vm_compute;reflexivity. Qed.
Example journal_sources:forall del,bodyof(journal_name del)=YJU del /\List.In(journal_name del)bulkF1.
Proof. destruct del;split;[vm_compute;reflexivity|repeat first[left;reflexivity|right]|vm_compute;reflexivity|repeat first[left;reflexivity|right]]. Qed.
Definition Ygee f:=Ydv(map strlit["htab_get";"trap_with";"alloc"])f.
Example journal_read_checks:forall p,checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "htab_get")=true /\
checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "trap_with")=true /\
checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "alloc")=true.
Proof. intro p;vm_compute;repeat split;reflexivity. Qed.
Example journal_lexical_calls:forall del,forallb(fun f=>Ygee f || YcDn f ||
bool_decide(f=strlit "memcpy"))(callees(YJU del))=true.
Proof. destruct del;vm_compute;reflexivity. Qed.

Theorem Yjlv input ctxt s0 k del p s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p s ->YJ p(journal_name del)args ->
QJ.entry_call s(journal_name del)args b ls rt ->scratchStart<=w2n addr ->
Yhgu(YJU del)(set_locals ls(dec_clock s))addr ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Sites.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ At)as C.
destruct args as[|a args].
{ exfalso;destruct Enter as(vs & Av & L & _);injection Av as <-.
unfold lookup_code in L;rewrite C,jname_declaration in L;destruct(_ && _)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_ & Shapes);apply bool_decide_spec in Shapes;destruct del;inversion Shapes. }
destruct(Ydi s _ _ b ls rt _ _ _ 0%nat(strlit "t")a C Enter(jname_declaration del)
eq_refl eq_refl)as(tab & -> & _ & T).
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Origin.
set(en:=set_locals ls(dec_clock s))in *.
apply Y9C;intros q u Visit.
destruct(YajC _ _ _ _ Visit)as[L|(site & st & f & xs & body & loc & sh & Lex & Call & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v;exact(Yjdf input ctxt s0 k del en u tab addr _ _ dst v D Origin T High L).
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(YJU del))=true)by(destruct del;reflexivity).
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(Yac _ _ _ _ Lex)as Site.
pose proof(YI6 _ _ _ _(lreach_sub _ _ _ _ Lex)Call)as In.
pose proof((proj1(forallb_forall _ _))(journal_lexical_calls del)f In)as Class.
assert(S:YeI body(set_locals loc(dec_clock st))addr).
{ apply orb_true_iff in Class as[Class|Eq].
- apply orb_true_iff in Class as[Read|Table];[|exact(Sites _ _ _ _ _ _ _ Site Call Table Entry)].
refine(YaMV(fun _=>false)(fun _ _=>true) (YJU del)en addr C _ 12
site st f xs body loc sh Site Call _ Entry);[intros;discriminate|].
unfold Ygee,Ydv in Read;apply existsb_exists in Read as(g & InG & Eq);apply bool_decide_spec in Eq;subst g.
destruct InG as[<-|[<-|[<-|[]]]];apply journal_read_checks.
- apply bool_decide_spec in Eq;subst f;destruct(journal_sources del)as(Bd & G).
exact(Yjcr input ctxt s0 k(journal_name del)en site st xs body loc sh addr D G
ltac:(now rewrite Bd)ltac:(now rewrite Bd)Call Entry High). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.

Import QcYo QcYp QcYs QlZ.
Definition YbIQ {F} root(en:state 64 F):=forall site s f args b ls rt,
reached root en site s ->YJ site f args ->YcDn f=true ->QJ.entry_call s f args b ls rt ->
if bool_decide(f=strlit "htab_del")then exists r,YbFn(set_locals ls(dec_clock s))r
else exists hp r,YKf(set_locals ls(dec_clock s))hp r.

Lemma Yjlo input ctxt s0 k root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root en ->scratchStart<=w2n addr ->YbIQ root en ->Yhgu root en addr.
Proof.
intros D start Origin High Tables site s f args b ls rt Visit Here Kind Enter.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin)as C.
specialize(Tables site s f args b ls rt Visit Here Kind Enter).
destruct(bool_decide(f=strlit "htab_del"))eqn:Del in Tables.
2:{ unfold YcDn in Kind;apply bool_decide_spec in Kind;destruct Kind as[->|Eq].
- exact(YgaQ input ctxt s0 k s args b ls rt addr D Enter
(YbQ _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Origin Visit)Here Enter)High Tables).
- subst f;discriminate Del. }
apply bool_decide_spec in Del;subst f;destruct Tables as(r & Ready).
exact(YipP s args b ls rt addr r(YN _ _ C _ _ Visit)Enter Ready High).
Qed.

Theorem YgaS input ctxt s0 k root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root en ->scratchStart<=w2n addr ->YbIQ root en ->
forall site s f args b ls rt,reached root en site s ->YJ site f args ->Yctn f=true ->
QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin High Layouts;pose proof(Yjlo input ctxt s0 k root en addr D Origin High Layouts)as Tables.
intros site s f args b ls rt Site Here Class Enter.
pose proof(Yn _ _ _ _ _ _ Origin Site)as At.
assert(J:forall del,f=journal_name del ->YeI b(set_locals ls(dec_clock s))addr).
{ intros del ->;apply(Yjlv input ctxt s0 k del site s args b ls rt addr D At Here Enter High).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof Enter as(vs & Av & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _
(YN _ _ C _ _ At)(jname_declaration del)Look)as ->.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Site Here Enter)as Inside.
intros p u g xs body loc sh Visit Call Kind Entry;exact(Tables _ _ _ _ _ _ _
(Yn _ _ _ _ _ _ Inside Visit)Call Kind Entry). }
unfold Yctn,Ydv in Class;apply existsb_exists in Class as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct In as[<-|[<-|[<-|[]]]];[exact(Tables _ _ _ _ _ _ _ Site Here eq_refl Enter)|exact(J false eq_refl)|exact(J true eq_refl)].
Qed.
End Qbey.

Module Qbzq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdrk QbSS Qbey QaWR Qs2 QaD Qge QG QQ QN QT Qab Qau Qaj QJ Qaf QaG Qbf Qk2 Qar Qaq Qad QlZ QxD Qbh5 Qae QU QlG Qbg.
Open Scope N_scope.
Local Opaque evaluate.

Definition YdB3 {F}(en:state 64 F):=exists hp log r,
Yo en hp /\FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
Ya en(strlit "t")(Yv r) /\Ybb en hp r /\
forall base size,YV r base size ->YS log YH base size.

Theorem Yjls input ctxt s0 k del en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YJU del)en ->YdB3 en ->
YbIQ(YJU del)en.
Proof.
intros D start Origin(hp & log & r & Hp & J & T & Row & Apart)site s f args b ls rt Visit Here Kind Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(YeWa start en(YJU del)M(Yad _ _ _ D)
ltac:(destruct del;[right|left];reflexivity)Origin)as(h & log' & H' & Hi & Log & J' & Cap).
unfold Yo in H',Hp;rewrite Hp in H';injection H' as <-;rewrite J in J';injection J' as <-.
unfold YcDn in Kind;apply bool_decide_spec in Kind.
destruct(Yjk6 en s del hp log(Yv r)site f args(proj1 Me)Hp Hi J Cap
ltac:(pose proof(w2n_lt Yy);lia)T Visit Here Kind)as(-> & -> & Named & next & Ptr & Bound & Frame).
set(entry:=set_locals ls(dec_clock s)).
assert(HereRow:Ybb entry next r).
{ destruct Row as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ylh en entry hp next(Yv r)(Yas r)(table_stride r)(table_lanes r)
(table_arrays_at r)Contents(proj1 Bound)Width eq_refl(eq_trans(proj2 Ms)(eq_sym(proj2 Me)))
(reached_byte_order _ _ _ _ Visit)_).
intros base size a Seg Cell;destruct(Apart base size Seg)as[Low|High];
pose proof(Ycu en hp _ _ _ _ Contents Base Wide base size Seg)as(_ & _ & End);
change(memory s a=memory en a);apply Frame;unfold YA in Cell;[left;lia|lia|left;lia|lia]. }
assert(Name:Ya entry(strlit "t")(Yv r)).
{ destruct del;cbn[YcYw YcYv]in Enter;
[destruct(Ydi s _ _ b ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter Yf59 eq_refl eq_refl)as(w & _ & V & N)|
destruct(Ydi s _ _ b ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter YbfU eq_refl eq_refl)as(w & _ & V & N)];
change(FLOOKUP(locals s)(strlit "t")=Some(ValWord w))in V;rewrite Named in V;injection V as <-;exact N. }
destruct del.
- change(exists r,YbFn entry r);exists r;split;[exact(proj1 Ms)|split;[exact Name|exists next;exact HereRow]].
- change(exists hp r,YKf entry hp r);exists next,r;split;[exact Ms|split;[exact Name|split;[exact Ptr|exact(conj(proj2 Bound)HereRow)]]].
Qed.
End Qbzq.

Module Qbt3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbzq Qbey QbSS QamL Qaog QrW QaWR Qc5 Ql1 SiteEm Qa3 Qcr QJ Qao Qaf QG QQ QT QN Qab QlZ QdP.
Open Scope N_scope.
Local Opaque evaluate.

Definition Ya4p(p:prog 64):=match p with
| panLang.Call _ f xs | DecCall _ _ f xs _ =>
bool_decide(f=strlit "htab_del") || match xs with
| Var Local t::_=>bool_decide(f=strlit "htab_set") &&bool_decide(t=strlit "t")
| _=>false end
| _=>false end.

Example delegation_update_scope:
forallb(fun f=>memb f YNw)(callees Ycy)=true /\
forallb(fun g=>forallb(fun f=>memb f YNw)(callees(bodyof g)))YNw=true /\
forallb(fun p=>negb(Ya4p p))(subs Ycy)=true /\
forallb(fun g=>bool_decide(g=journal_name false \/ g=journal_name true) ||
forallb(fun p=>negb(Ya4p p))(subs(bodyof g)))YNw=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YiPa {F}(en s:state 64 F)site:
code en=Yi ->reached Ycy en site s ->Ya4p site=true ->
exists del u,reached Ycy en(YJU del)u /\ lreach(YJU del)u site s.
Proof.
intros C Visit Mark;destruct delegation_update_scope as(A & B & No & Class).
pose(YaoY:=fun f I=>YqT f YNw(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>YqT f YNw(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YNI _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(Ya4p site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YNw).
{ destruct(YaDn Ycy en YNw C YaoY child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(YaoY g(YI6 _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YI6 _ _ _ _ Ip Here)). }
pose proof(YbQ _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;destruct K as[->| ->];[exists false|exists true];
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(Ya4p site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qbt3.

Module Qbwt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbt3 Qbzq Qbey QamL Qaog QrW QaWR Qaa QJ Qao Qaf QG QxD QcYo QlZ QdP Qcr Qa3 QQ QN QT Qays.
Open Scope N_scope.
Local Opaque evaluate.

Definition Yfr4 {F}(en:state 64 F):=
(forall del u,reached Ycy en(YJU del)u ->YdB3 u) /\
forall site s args b ls rt,reached Ycy en site s ->YJ site(strlit "htab_set")args ->
Ya4p site=false ->YaD6 site=false ->YaDy site=false ->
QJ.entry_call s(strlit "htab_set")args b ls rt ->exists hp r,YKf(set_locals ls(dec_clock s))hp r.

Theorem Yfr5 input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->Yfr4 en ->YbIQ Ycy en.
Proof.
intros D start Root(Journal & Other)site s f args b ls rt Visit Here Kind Enter.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(Ya4p site)eqn:Forward.
- destruct(YiPa en s site C Visit Forward)as(del & u & At & L).
exact(Yjls input ctxt s0 k del u D(Yn _ _ _ _ _ _ Root At)(Journal del u At)
site s f args b ls rt(Yac _ _ _ _ L)Here Kind Enter).
- unfold YcDn in Kind;apply bool_decide_spec in Kind;destruct Kind as[->| ->].
+ destruct(YaD6 site)eqn:Sender.
* exact(Yg4n input ctxt s0 k en site s args b ls rt D Root Visit Sender Here Enter).
* destruct(YaDy site)eqn:Recipient;[|exact(Other _ _ _ _ _ _ Visit Here Forward Sender Recipient Enter)].
exact(YgOU input ctxt s0 k en site s args b ls rt D Root Visit Recipient Here Enter).
+ destruct site;try contradiction;destruct Here as[-> _];discriminate Forward.
Qed.
End Qbwt.

Module Qb28.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbwt Qbt3 QamL Qaog Ql1 SiteEm Qcr Qa3 QrW QJ Qao Qaf QQ QN QT Qak.
Open Scope N_scope.
Local Opaque evaluate.

Definition YdRr(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>
if bool_decide(f=strlit "htab_set") &&negb(Ya4p p ||YaD6 p ||YaDy p)
then[xs]else[]
|_=>[]end.
Definition Ydre:=subs Ycy++List.flat_map(fun g=>subs(bodyof g))YNw.
Definition YioK:=Eval vm_compute in List.flat_map YdRr Ydre.

Definition Yenj(x:exp 64):=
x=Var Local(strlit "written") \/x=Var Local(strlit "set_for") \/
x=Ya7(strlit "bs")72 \/x=Ya7(strlit "ts")8 \/x=Ya7(strlit "ts")24 \/
x=Ya7(strlit "ts")40 \/x=Ya7(strlit "ev")168.
Example delegated_set_arguments_checked:
List.Forall(fun xs=>exists x key value,xs=[x;key;value] /\Yenj x)YioK.
Proof.
repeat(apply List.Forall_cons;[eexists;eexists;eexists;split;[reflexivity|unfold Yenj;
repeat first[left;reflexivity|right];reflexivity]|]);apply List.Forall_nil.
Qed.

Lemma Yf8F {A B}(f:A->list B)l x y:
List.In x l ->List.In y(f x) ->List.In y(List.flat_map f l).
Proof. intros I J;apply List.in_flat_map;exists x;exact(conj I J). Qed.

Theorem YgSi {F}(en s:state 64 F)site xs:
code en=Yi ->reached Ycy en site s ->YJ site(strlit "htab_set")xs ->
Ya4p site=false ->YaD6 site=false ->YaDy site=false ->
exists x key value,xs=[x;key;value] /\Yenj x.
Proof.
intros C Visit H Fw S R;destruct delegation_update_scope as(A & B & _).
assert(Node:List.In site Ydre).
{ destruct(YaDn Ycy en YNw C
(fun f I=>YqT f YNw(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>YqT f YNw(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig)f I))
_ _ Visit)as[L|(g & Ig & Ip)];apply List.in_or_app.
- left;exact(lreach_sub _ _ _ _ L).
- right;exact(Yf8F(fun n=>subs(bodyof n))YNw g site Ig Ip). }
apply(proj1(List.Forall_forall _ _)delegated_set_arguments_checked).
change(List.In xs(List.flat_map YdRr Ydre));apply(Yf8F YdRr Ydre site xs Node).
unfold YdRr;rewrite Fw,S,R;destruct site;try contradiction;destruct H as[-> ->];left;reflexivity.
Qed.
End Qb28.

Module Qb9U.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt3 QamL Qbey Qbdd QaWR Qbnb Ql1 SiteEm Qa3 Qcr QrW QJ Qao Qaf QG Qc5 QQ QT QN Qab QlZ QdP Qch Qax Qam QlG QU QaI Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import lemmas.
Definition Ydrd(args:list(exp 64)):=match args with
| panLang.Load One(Op asm.Add[Var Global g;Const off])::_ => bool_decide(g=strlit "ts") && ((w2n off=?16) || (w2n off=?48))
| _=>false end.
Lemma YioZ x xs:Ydrd(x::xs)=true ->
x=Ya5B 16 \/x=Ya5B 48.
Proof.
cbn[Ydrd];intros K.
repeat lazymatch type of K with(match ?q with _=>_ end = true)=>destruct q;try discriminate end.
apply andb_true_iff in K as[G O];apply bool_decide_spec in G;subst.
apply orb_true_iff in O as[O|O];apply N.eqb_eq in O;[left|right];
match type of O with w2n ?off=_=>rewrite <-(n2w_w2n off),O end;reflexivity.
Qed.
Definition Yend(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>negb(bool_decide(f=strlit "jset")) ||Ydrd xs
|_=>true end.
Example delegation_jset_check:
forallb Yend(subs Ycy)=true /\
forallb(fun g=>forallb Yend(subs(bodyof g)))YNw=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yipk {F}(en u:state 64 F)tx:
code en=Yi ->reached Ycy en(YJU false)u ->
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
exists tab,Ya u(strlit "t")tab /\(Yaj u tx 16 tab \/Yaj u tx 48 tab).
Proof.
intros C Visit Ts;destruct journal_origin_checks as(Names & Parents & _).
destruct(Ygb Ycqf(fun _=>false)Qbdd.journal_name Names Parents
Ycy en u(YJU false)C eq_refl eq_refl Visit eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
pose proof(YN _ _ C _ _ Prior)as Cs.
assert(Name:f=strlit "jset").
{ unfold Qbdd.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[reflexivity|].
pose proof Enter as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs(jname_declaration true)Look)as Bad;discriminate Bad. }
subst f;destruct delegation_update_scope as(A & B & _);destruct delegation_jset_check as(R & All).
assert(Ok:Yend p=true).
{ destruct(YaDn Ycy en YNw C
(fun f I=>YqT f YNw(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>YqT f YNw(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig)f I))
_ _ Prior)as[L|(g & Ig & Ip)].
- exact(proj1(forallb_forall _ _)R _(lreach_sub _ _ _ _ L)).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)All _ Ig)_ Ip). }
assert(K:Ydrd xs=true).
{ destruct p;try contradiction;destruct Here as[-> ->];exact Ok. }
destruct xs as[|x xs];[discriminate K|];apply YioZ in K.
destruct(Ydi s _ _ _ ls rt _ _ _ 0%nat(strlit "t")x Cs Enter
(jname_declaration false)eq_refl eq_refl)as(tab & _ & V & T).
exists tab;split;[exact T|];destruct K as[->| ->];[left|right];apply(YeGq s);assumption.
Qed.
End Qb9U.

Module Qbnk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb9U Qbzq QaWR QJ Qaf QG QrW QaR Qaqq QaA QaG QaT Qae Qad Qao QaO QU Qge QaD QaI QlZ QdP QQ QT QN Qar Qaq.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YchJ {F}(en:state 64 F)bs tx msg fence first owns tab:
YZ en bs tx msg fence first owns ->
YbO3 en bs tx msg tab ->exists hp r,
Yo en hp /\w2n hp<=w2n Yy /\Yv r=tab /\Ybb en hp r /\Yat owns r.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & Fit & _ & _ & _ & _ & _ & _ & _ & B & T & W & Group & _)
(base & specs & spec & Which & Member & Slot).
assert(Row:exists r,List.In r((old++fresh)++warm) /\Yv r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(YboN en bs _ _ spec tab B Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YboN en tx _ _ spec tab T Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YboN en msg _ _ spec tab W Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;auto|exact E]. }
destruct Row as(r & I & Address);destruct(proj1 Group r I)as(Ready & Apart).
exists hp,r;auto.
Qed.

Theorem Yjlm {F}(en:state 64 F)bs tx msg fence first owns log tab:
YZ en bs tx msg fence first owns ->owns log YH ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "t")tab ->
YbO3 en bs tx msg tab ->YdB3 en.
Proof.
intros Tables Log G T Slot;destruct(YchJ en bs tx msg fence first owns tab Tables Slot)
as(hp & r & Ptr & Fit & <- & Ready & Apart).
exists hp,log,r;exact(conj Ptr(conj G(conj T(conj Ready(fun b n S=>Apart _ _ _ _ Log S))))).
Qed.

Theorem YioB {F}(en u:state 64 F)bs tx msg fence first owns log:
code en=Yi ->reached Ycy en(YJU false)u ->
YZ u bs tx msg fence first owns ->owns log YH ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YdB3 u.
Proof.
intros C Visit Tables O G.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(Yipk en u tx C Visit Ts)as(tab & Named & Slots).
apply(Yjlm u bs tx msg fence first owns log tab Tables O G Named).
destruct Slots as[Slot|Slot];[exists tx,tx_rows,(Build_record_table 16 20 24 32)|exists tx,tx_rows,(Build_record_table 48 32 32 8)];
split;[right;left;auto|split;[cbn;tauto|exact Slot]|right;left;auto|split;[cbn;tauto|exact Slot]].
Qed.
End Qbnk.

Module QasU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb28 Qbnk QahX QamL Qaog Qbt3 QrW QlZ QdP QQ QT QN QJ Qao Qaf QaR Qaqq QaA QaG QaT QaO QU QaI Qbh5 Qak QY QcT Qbb QlG Qab Qiu QG.
Open Scope N_scope.
Local Opaque evaluate.

Definition YdWM {F}(s e:state 64 F)(x:exp 64):=match x with
|Var Local name=>exists tab lo,sourceBase<=w2n tab /\Ya s name tab /\YVh s lo tab 20 24
|_=>exists bs tx msg fence first owns,YZ e bs tx msg fence first owns /\
(x=Ya7(strlit "ev")168 ->forall tab,eval s x=Some(ValWord tab) ->Yaj e msg 152 tab)
end.

Lemma Yb2U {F}(s:state 64 F)g p off tab:
FLOOKUP(globals s)g=Some(ValWord p) ->eval s(Ya7 g off)=Some(ValWord tab) ->Yaj s p off tab.
Proof.
intros G Read;destruct(Ybai s g off _ Read)as(holder & w & Gl & Dom & Slot & E).
rewrite G in Gl;injection Gl as <-;injection E as <-;exact(conj Dom Slot).
Qed.

Theorem YgSj {F}(en s:state 64 F)site xs b ls rt:
mapped en ->reached Ycy en site s ->YJ site(strlit "htab_set")xs ->
Ya4p site=false ->YaD6 site=false ->YaDy site=false ->
QJ.entry_call s(strlit "htab_set")xs b ls rt ->
(forall x key value,xs=[x;key;value] ->YdWM s(set_locals ls(dec_clock s))x) ->
exists hp r,YKf(set_locals ls(dec_clock s))hp r.
Proof.
intros M Visit Here Fw S R Enter Input;pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YgSi en s site xs(proj1 M)Visit Here Fw S R)as(x & key & value & -> & Cases).
specialize(Input x key value eq_refl).
destruct Cases as[->|[->|Fields]].
- destruct Input as(tab & lo & Base & T & St);exact(Ydiu s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct Input as(tab & lo & Base & T & St);exact(Ydiu s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct(Ydi s _ _ b ls rt _ _ _ 0%nat(strlit "t")x(proj1 Ms)Enter YbfU eq_refl eq_refl)
as(tab & _ & V & T).
set(e:=set_locals ls(dec_clock s))in *.
assert(Facts:exists bs tx msg fence first owns,YZ e bs tx msg fence first owns /\YbO3 e bs tx msg tab).
{ destruct Fields as[->|[->|[->|[->| ->]]]];destruct Input as(bs & tx & msg & fence & first & owns & Tables & Warm);
exists bs,tx,msg,fence,first,owns;split;try exact Tables;
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
- exists bs,(block_rows++[YaC]),YaC;split;[auto|split;[apply List.in_or_app;right;now left|exact(Yb2U s _ bs 72 tab Bs V)]].
- exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(Yb2U s _ tx 8 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 24 52 56 32);split;[right;left;auto|split;[cbn;tauto|exact(Yb2U s _ tx 24 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(Yb2U s _ tx 40 tab Ts V)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Warm eq_refl tab V)]]. }
destruct Facts as(bs & tx & msg & fence & first & owns & Tables & Slot).
destruct(YchJ e bs tx msg fence first owns tab Tables Slot)as(hp & r & Ptr & Fit & <- & Ready & Apart).
exists hp,r;exact(conj Ms(conj T(conj Ptr(conj Fit Ready)))).
Qed.
End QasU.

Module Qdrm.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qd1 Qbv Qdf Qh2 QJ Qaf Qao Qbr Qag QN Qa3 Qf2 QaV QCx.


Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qis Qqw Ql1 SiteEm Qcr.
Section Prefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variables(leaf callee_mark:prog 64->bool)(callee:funname->bool).
Hypothesis same:forall x y,Yx y=Yx x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qis.YvX root start P p.
Hypothesis calls:forall p f xs,callee f=true ->YJ p f xs ->Yha root start P p f xs.
Hypothesis scope:forallb(fun p=>negb(leaf p) || forallb(fun q=>negb(callee_mark q))(subs p))(subs root)=true.
Theorem YjC0 q t:
YeM leaf callee root=true ->P start ->lreach root start q t ->callee_mark q=true ->P t.
Proof.
intros Check Init At Mark.
assert(Both:forall p s,lreach root start p s ->lreach p s q t ->YeM leaf callee p=true /\ P s).
{ intros p s Path;induction Path as[|p s x v Path IH Edge];intros Tail;[auto|].
pose proof(Yqt _ _ _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Edge)Tail)as From.
destruct(IH From)as(Q & Own).
assert(Off:leaf p=false).
{ pose proof(proj1(forallb_forall _ _)scope _(lreach_sub _ _ _ _ Path))as G.
apply orb_true_iff in G as[G|G];[exact(proj1(negb_true_iff _)G)|].
pose proof(proj1(forallb_forall _ _)G _(lreach_sub _ _ _ _ From))as Bad.
change(negb(callee_mark q)=true)in Bad;rewrite Mark in Bad;discriminate. }
clear IH From Tail;rename x into next.
destruct Edge;cbn[YeM]in Q;rewrite Off in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(Yawx root start P same leaf callee leaves calls p A s None u
(lrs _ _ _ _ _ _ Path(l_seql p q0 s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s(dec_clock s)eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[YeM];rewrite Off,Ord,B;reflexivity|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+ exact(Yawx root start P same leaf callee leaves calls p B(dec_clock s)None u
(lrs _ _ _ _ _ _ Path(l_wbody g p s w H H0 H1))(same s(dec_clock s)eq_refl Own)H2 Logic.I).
+ pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u(set_var key val(set_locals(locals s)u))eq_refl).
exact(calls(DecCall key sh f args _)f args Ready(conj eq_refl eq_refl)
s body ls rt(Some(panSem.Return val))u Path Own H H0 Logic.I). }
exact(proj2(Both q t At(lr0 _ _))).
Qed.
End Prefix.
End Qdrm.

Module Qavx.
Import Base.
Import panLang.
Import panSem panProps.
Import Qis Qd1 QJ Qaf Qag QQ Qaa QNI QN Qa3 Qiw Qao Qab.
Import Qdrm Ql1 SiteEm Qcr Qbr.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variables(leaf mark:prog 64->bool)(callee:funname->bool).
Theorem Ygtk q t:
mapped start ->YeM leaf callee root=true ->
forallb(fun p=>negb(leaf p) || forallb(fun q=>negb(mark q))(subs p))(subs root)=true ->
(forall p,leaf p=true ->ProofBatch0063.Qis.YvX root start P p) ->
(forall p f args,callee f=true ->YJ p f args ->Yha root start P p f args) ->
P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Check Scope Leaves Calls Init At Mark.
set(Q:=fun s:state 64 F=>forall u,Yx u=Yx s ->memaddrs u=memaddrs start ->be u=be start ->P u).
assert(Same:forall s t,Yx t=Yx s ->Q s ->Q t).
{ intros s v E Hold u Eu;rewrite E in Eu;exact(Hold u Eu). }
assert(Domain:forall p z,lreach root start p z ->memaddrs z=memaddrs start /\be z=be start).
{ intros p z R;pose proof(Yac _ _ _ _ R)as Path;split;[rewrite(proj2(path_mapped _ _ _ _ M Path));exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ Path)]. }
assert(Work:forall p f args,callee f=true ->YJ p f args ->Yha root start Q p f args).
{ intros p f args A H s body ls rt r z Site Inv Enter E Flow u Obs Dom Byte.
destruct(Domain _ _ Site)as(D & B).
pose proof(Calls p f args A H s body ls rt r z Site(Inv s eq_refl D B)Enter E Flow)as End.
destruct(evaluate_invariants _ _ _ _ E)as(Dz & _ & Bz & _).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
assert(Leaf:forall p,leaf p=true ->ProofBatch0063.Qis.YvX root start Q p).
{ intros p On s o z Path Live Run Flow u Obs Dom Byte.
destruct(Domain _ _ Path)as(D & B).
pose proof(Leaves p On s o z Path(Live s eq_refl D B)Run Flow)as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
pose proof(YjC0 root start Q leaf mark callee Same Leaf Work Scope q t Check
(fun u MG D B=>locality start u MG D B Init)At Mark)as Finish.
exact(Finish t eq_refl(proj1(Domain _ _ At))(proj2(Domain _ _ At))).
Qed.
End Heap.
End Qavx.

Module Qaty.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Definition YaP0(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with Var Local n::_=>
bool_decide(f=strlit "htab_set") &&(bool_decide(n=strlit "written")||bool_decide(n=strlit "set_for"))
|_=>false end|_=>false end.
Example pair_local_scope:
forallb(YaE YaP0 YaRC)(functions guestAst)=true /\
(keeps_local(strlit "written")Yjc && nobind(strlit "written")Yjc=true) /\
(keeps_local(strlit "set_for")Yjc && nobind(strlit "set_for")Yjc=true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YgBf {F}(s e:state 64 F)written second name tab:
Yh0 s written second ->(tab=written \/tab=second) ->Ya s name tab ->
YdWM s e(Var Local name).
Proof.
intros(hp & a & b & Ptr & Al & Max & Gr)InTab Named.
assert(I:exists ar,List.In(auth_row tab ar)[auth_row written a;auth_row second b]).
{ destruct InTab as[->| ->];[exists a;now left|exists b;right;now left]. }
destruct I as(ar & Member);pose proof(proj1(proj1 Gr _ Member))as Ready.
pose proof Ready as(Base & _ & _ & Contents).
exists tab,tab;split;[exact Base|split;[exact Named|]].
exists hp,ar;split;[exact Ptr|split;[exact Al|split;[exact Max|split;[exact Contents|]]]].
assert(A:Yat(Yr7 tab tab)(auth_row tab ar)).
{ intros d len c k(-> & ->)Seg;left;pose proof(proj1(Yc1 s hp _ c k Ready Seg))as Low;
change(w2n tab<=w2n c)in Low;lia. }
exact(proj1(YeZ _ _)A tab(w2n tab-w2n tab)(conj eq_refl eq_refl)).
Qed.

Definition Ygkx {F}(en:state 64 F):=forall gate written second site s xs,
lreach Ycy en Yjc gate ->lreach Yjc gate site s ->
YaP0 site=true ->YJ site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
Yh0 gate written second ->Yh0 s written second.

Theorem Yjwg input ctxt s0 k en site s name key value e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->Yc4z en ->Ygkx en ->
reached Ycy en site s ->YJ site(strlit "htab_set")[Var Local name;key;value] ->
YaD6 site=false ->YaDy site=false ->(name=strlit "written" \/name=strlit "set_for") ->
YdWM s e(Var Local name).
Proof.
intros D start Root Keys Carry Visit Here S R Names.
assert(M:YaP0 site=true)by(destruct site;try contradiction;destruct Here as[-> ->];destruct Names as[->| ->];reflexivity).
destruct pair_local_scope as(Closed & KW & KS).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
pose proof(Yb3t YaP0 en s site Closed C Visit M)as Lex.
destruct(Yks1 input ctxt s0 k en site s _ D Root Lex Here S R Keys)
as(gate & tab & second & P & Path & Order & Pair & First & Second).
pose proof(Carry gate tab second site s _ P Path M Here Order First Second Pair)as Live.
destruct Names as[->| ->].
- apply(YgBf s e tab second _ tab Live(or_introl eq_refl));unfold Ya;rewrite(YiQ _ _ _ _ _ KW Path);exact First.
- apply(YgBf s e tab second _ second Live(or_intror eq_refl));unfold Ya;rewrite(YiQ _ _ _ _ _ KS Path);exact Second.
Qed.

Lemma Yj5o site x key value:
YJ site(strlit "htab_set")[x;key;value] ->YaP0 site=true ->
exists name,x=Var Local name /\(name=strlit "written" \/name=strlit "set_for").
Proof.
destruct site;cbn[YJ];try contradiction;intros[-> ->];destruct x;try discriminate;
match goal with |- context[Var ?sc _]=>destruct sc end;try discriminate;
cbn[YaP0];intros P;apply andb_true_iff in P as(_ & N);apply orb_true_iff in N;
eexists;split;first[reflexivity|destruct N as[N|N];apply bool_decide_spec in N;auto].
Qed.
End Qaty.

Module QalT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QsF QN QT QJ Qaf QQ Qam Qab Qaa Qac Qat Qbr QaV Qd7 Qadw QaL Qao Qae Qad Qiu QbM QX5 Qdl QaY Qah QU QZ QaM Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QrW Qbg QO6 Qom Qbs Qbc QaIH QnG Qap.
Import Qa3.
Lemma YkkQ {F}(s t:state 64 F)r:
mapped s ->evaluate(Yafu,s)=(r,t) ->YaU r ->
exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "code")val(set_locals(locals s)z)in
lchild Yafu s first_tail mid /\
evaluate(first_tail,mid)=(r,last) /\Yl t=Yl last.
Proof.
intros M E Flow;unfold Yafu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
destruct(evaluate(first_tail,_))as[o last]eqn:Rest in E;injection E as <- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply l_cont;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as <- <-;destruct(YcG s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.

Lemma YkkR {F}(s t:state 64 F)r:
mapped s ->evaluate(copy_tail,s)=(r,t) ->YaU r ->
exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")copy_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yl mid=Yl z /\
evaluate(YaT1,s)=(None,mid) /\evaluate(YUZ,mid)=(r,t).
Proof.
intros M E Flow;unfold copy_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaT1,s))as[o mid]eqn:C in E.
assert(Out:YaU o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
pose proof C as Run;unfold YaT1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];injection Run as <- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as <- <-;destruct(YcG s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.

Lemma Ycox {F}(s t:state 64 F)dst i n tail r:
mapped s ->Ya s YS8 dst ->i<3 ->w2n dst+23<=dimword 64 ->
evaluate(Seq(prefix_byte i n)tail,s)=(r,t) ->YaU r ->
exists u,evaluate(prefix_byte i n,s)=(None,u) /\evaluate(tail,u)=(r,t) /\
locals u=locals s /\globals u=globals s /\YdA s u(w2n dst)23.
Proof.
intros M D Off Fit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(prefix_byte i n,s))as[o u]eqn:B in E.
assert(Out:YaU o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
assert(Done:o=None).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QO6.YdbC _ _ _ _ _ B).
- change(tag=strlit "EvmErr")in Out;subst tag;exfalso.
exact(YjP _(Yju 0) (prefix_byte i n)eq_refl s u _(proj1 M)B). }
subst o.
assert(Addr:eval s(YbWk i)=Some(ValWord(dst+n2w i)%w)).
{ unfold YbWk;destruct(N.eqb_spec i 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact D|exact(Ybc _ _ _ _ D)]. }
exists u;split;[exact B|split;[exact E|]].
apply(YDQ(YbWk i) (Const(n2w n))s u(dst+n2w i)%w(w2n dst)23 Addr);[rewrite Yq by lia;lia|exact B].
Qed.

Lemma YgIp {F}(s t:state 64 F)dst:
mapped s ->Ya s YS8 dst ->w2n dst+23<=dimword 64 ->evaluate(YaT1,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\YdA s t(w2n dst)23.
Proof.
intros M D Room Run;destruct(YcW s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
change(extra.OPT_MMAP(eval s)[increment YS8(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Ybc s _ dst _ D)in Args.
destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Addr:w2n(dst+n2w 3)%w=w2n dst+3)by(rewrite Yq by lia;reflexivity).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YVH en z(dst+n2w 3)%w 20 ret eq_refl eq_refl ltac:(reflexivity)ltac:(lia)Body)as Cells;pose proof(YMn en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[exact(eq_trans(f_equal(@globals _ _)Frame)Globals)|]].
intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;apply Cells;lia.
Qed.

Theorem YgIq {F}(s t:state 64 F)hp r:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(Yafu,s)=(r,t) ->YaU r ->
exists mid last,lreach Yafu s YUZ mid /\Ya mid YS8 hp /\
evaluate(YUZ,mid)=(r,last) /\Yl t=Yl last /\
Yo mid(Yaa hp(n2w 24)) /\w2n hp+24<=w2n(Yaa hp(n2w 24))<=w2n Yy /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s /\be mid=be s /\YdA s mid(w2n hp)23.
Proof.
intros M H Max Eval Flow.
destruct(YkkQ s t r M Eval Flow)as(b & ls & rt & val & z & last & En & Alloc & Edge & Tail & End).
destruct(Yae3 s z _ b ls rt val(proj1 M)En Alloc)as(dst & nb & Hd & Arg & -> & Mem & Dom & Byte & Code & Keys & Top & Fit & Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as <-;injection Arg as N;subst nb.
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Room:w2n hp+23<=dimword 64)by(pose proof(w2n_lt(Yaa hp(n2w 24)));lia).
set(entry:=set_var YS8(ValWord hp)(set_locals(locals s)z))in *.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Edge)as Lex.
pose proof(Yac _ _ _ _ Lex)as Path.
change(reached Yafu s first_tail entry)in Path.
assert(Dst:Ya entry YS8 hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycox entry last hp 0 239 YbyM r(path_mapped _ _ _ _ M Path)Dst ltac:(lia)Room Tail Flow)
as(u0 & B0 & R0 & L0 & G0 & F0).
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ B0))as P0.
assert(D0:Ya u0 YS8 hp)by(unfold Ya;rewrite L0;exact Dst).
destruct(Ycox u0 last hp 1 1 Ybz8 r(path_mapped _ _ _ _ M P0)D0 ltac:(lia)Room R0 Flow)
as(u1 & B1 & R1 & L1 & G1 & F1).
pose proof(reached_child _ _ _ _ _ _ P0(seq_right_run _ _ _ _ B1))as P1.
assert(D1:Ya u1 YS8 hp)by(unfold Ya;rewrite L1;exact D0).
destruct(Ycox u1 last hp 2 0 copy_tail r(path_mapped _ _ _ _ M P1)D1 ltac:(lia)Room R1 Flow)
as(u2 & B2 & R2 & L2 & G2 & F2).
pose proof(reached_child _ _ _ _ _ _ P1(seq_right_run _ _ _ _ B2))as P2.
assert(D2:Ya u2 YS8 hp)by(unfold Ya;rewrite L2;exact D1).

pose proof(path_mapped _ _ _ _ M P2)as Mu.
destruct(YkkR u2 last r Mu R2 Flow)as(p & loc & sh & v & fin & mid & Call & Copy & Fr & Copied & Rest).
pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run _ _ _ _ Copied))as Reached.
destruct(YgIp u2 mid hp Mu D2 Room Copied)as(L & G & Fcopy).
assert(Named:Ya mid YS8 hp)by(unfold Ya;rewrite L;exact D2).
assert(Gl:globals mid=globals z)by(rewrite G,G2,G1,G0;reflexivity).
pose proof(reached_byte_order _ _ _ _ Reached)as Order.
exists mid,last;split;[exact(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Lex(l_seqr _ _ _ _ B0))(l_seqr _ _ _ _ B1))(l_seqr _ _ _ _ B2))(l_seqr _ _ _ _ Copied))|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yo;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[rewrite(proj2(path_mapped _ _ _ _ M Reached)),(proj2 M);reflexivity|split;[exact Order|]]].
intros a Away;rewrite(Fcopy a Away),(F2 a Away),(F1 a Away),(F0 a Away);exact(f_equal(fun m=>m a)Mem).
Qed.

Import Qm9 Qes Qfn.
Theorem Ybxn {F}(s t:state 64 F)r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->evaluate(Yafu,s)=(r,t) ->YaU r ->
exists hp mid last,Yo s hp /\lreach Yafu s YUZ mid /\
Ya mid YS8 hp /\evaluate(YUZ,mid)=(r,last) /\Yl t=Yl last /\scan mid /\
Yo mid(Yaa hp(n2w 24)) /\w2n hp+24<=w2n(Yaa hp(n2w 24))<=w2n Yy /\
YdA s mid(w2n hp)23 /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
Proof.
intros scan M Gr Own E Out;pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
destruct(YgIq s t hp r M Ptr Cap E Out)as(mid & last & At & Dst & Tail & Frame & Top & Size & Names & Dom & Byte & Mem).
exists hp,mid,last;split;[exact Ptr|split;[exact At|split;[exact Dst|split;[exact Tail|split;[exact Frame|]]]]].
split;[|exact(conj Top(conj Size(conj Mem Names)))].
refine(Yad5 s mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp _ 48
ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own Ptr Top(Ymq _ _)ltac:(lia)_ Dom Byte _).
- intros k InK;apply Names;destruct InK as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- intros a Fit _;exact(Mem a(or_introl Fit)).
Qed.
End QalT.

Module QLQ.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import Qbf QacU QbI QaQ2 QmF Qah Qgt Qe0 Qac.
Import Parameters SourceSemantics.
Import QaL Qbgd Qamp Qes Qm9 Qfn.

Import Qao0 QtS Qj6 Qjn.
Import Qao Q3N QrW QbD QjZ.
Import asm.
Import panLang.
Import Qa8 QSP Qap1 Qpp Qap QfL Qe2 QaB.
Import extra.
Import QDi QaiG Qiu Qdk.
Import Qbl Qbg Q3u QyY Qbe.
Import Qbzp.
Import Q6t Qbr QaW.
Local Opaque evaluate Yi.
Definition Ygk:prog 64:=match Yjc with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq loop _)))=>loop|_=>Skip end.
Definition Yd1V n:exp 64:=panLang.Load One(increment(strlit "te")(n2w n)).
Example authorization_loop_shape:Yjc=
Dec(strlit "auths")One(Yd1V 144)(Dec(strlit "n")One(Yd1V 152)(Dec(strlit "i")One(Const(n2w 0))
(Seq Ygk(panLang.Return(Const(n2w 0)))))).
Proof. reflexivity. Qed.
Local Opaque Ygk.

Theorem Yebr {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y7g=Some(ValWord msg) ->
Ysb s msg bs ->evaluate(Ycy,s)=(Ydq raised ret,t) ->
exists written second stop head last te ben auths count r,Yo s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
YEZ head Yl3 written 20 24 second /\Yyf head second stop 20 24 /\scan head /\YSS s head written /\
reached Ycy s Ygk head /\evaluate(Ygk,head)=(r,last) /\YaU r /\clock t<=clock last /\Yl t=Yl last /\
Yj s msg 8=Word te /\Yj s msg 0=Word ben /\Yj head te 144=Word auths /\Yj head te 152=Word count /\
Ya head(strlit "written")written /\Ya head(strlit "set_for")second /\
Ya head(strlit "msg")msg /\Ya head(strlit "te")te /\Ya head(strlit "benv")ben /\
Ya head(strlit "auths")auths /\Ya head(strlit "n")count /\Ya head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(Yf1g Ycy s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec(reached_root _ _)Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
rewrite authorization_loop_shape in Site,Tail.
destruct(YbrF _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(YbrF _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(YbrF _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached Ycy s Ygk head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(Ygk,head))as[r z]eqn:E.
assert(Exit:YaU r /\Yl t=Yl z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first[reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(YaN _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(YJb _ _ _ _ ReadA)as(a & La & A);change(Ya gate(strlit "te")a)in La;unfold Ya in La,Lt;rewrite Lt in La;injection La as <-.
destruct(YJb _ _ _ _ ReadN)as(a & La & Nn);unfold Ya in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(Yyt gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold Ya in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End QLQ.

Module Q5V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.
Import Qqw Qa3.
Definition Ya2d(f:funname):bool:=existsb(fun g=>bool_decide(f=g))
(List.map strlit["recover_authority";"warm_address";"validate_authorization_checks";"account_exists";
"charge_state_gas";"charge_gas";"htab_set";"get_pre_state_account";"get_code";"set_code";"increment_nonce"]).
End Q5V.

Module Qamv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.


Import QrW QLQ.

Import QbB QalT QZ.
Definition YjfM:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "set_for");Var Local(strlit "authority");Const(n2w 1)].
Example publisher_parent:Ypz Yal1(Seq YjfM Yafu).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ya7x {F}(start s:state 64 F)q:
code start=Yi ->reached QG.entry_call start q s ->Yal1 q=true ->q=Yafu.
Proof.
intros C At Pass;destruct(Yks _ _ _ _ _ publisher_parent C At Pass)as(u & Site & Child).
inversion Child;subst;try reflexivity;discriminate Pass.
Qed.
End Qamv.

Module Qat7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qqw Qag Qac Qbr Qbg QbL.
Definition Ycvc(q:prog 64):=Yal1 q || Yk6 q.
Definition Yc1f f:=Ya2d f || arithmetic_reader 8 f.



Lemma YWj {F}(s t:state 64 F)written second:
w2n written<=w2n second ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yh0 s written second ->Yh0 t written second.
Proof.
intros Order Data Dom Byte Pair;pose proof Pair as(hp & a & b & H & A & Cap & _).
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(Top:Yo t hp)by(unfold Yo;rewrite G;exact H).
exact(Yvn s t written second hp hp Pair H Top A ltac:(lia)Dom Byte
(fun c _ _=>f_equal(fun m=>m c)(f_equal fst Data))Order).
Qed.




Lemma Yj5j {F}(start en:state 64 F)root written second:
mapped start ->reached QG.entry_call start root en ->w2n written<=w2n second ->
let P:=fun t:state 64 F=>Yh0 t written second in
(forall site f xs,Ya2d f=true ->YJ site f xs ->
Yha root en P site f xs) ->
(forall q,Ycvc q=true ->ProofBatch0063.Qis.YvX root en P q) /\
(forall q f args,Yc1f f=true ->YJ q f args ->Yha root en P q f args).
Proof.
intros M At Order P Writers;pose proof(path_mapped _ _ _ _ M At)as Mg;split.
- intros q Leaf x o t Lex Live Run Flow;pose proof(Yac _ _ _ _ Lex)as Visit;pose proof(path_mapped _ _ _ _ Mg Visit)as Mx.
apply orb_true_iff in Leaf as[Code|Pure].
+ pose proof(Ya7x start x q(proj1 M)(Yn _ _ _ _ _ _ At Visit)Code)as ->.
pose proof Live as(hp & a & b & H & Al & Max & _).
destruct(YgIq x t hp o Mx H Max Run Flow)as(mid & last & Sub & Name & Pub & End & Top & Size & _ & Dom & Byte & Mem).
assert(Lm:P mid).
{ apply(Yvn x mid written second hp _ Live H Top(Ymq _ _)ltac:(lia)Dom Byte);[intros;apply Mem;left;lia|lia]. }
pose proof(Yqt _ _ _ _ _ _ Lex Sub)as Within.
assert(Final:P last).
{ refine(YEG YUZ mid P(fun _=>false)Ya2d
(path_mapped _ _ _ _ Mx(Yac _ _ _ _ Sub))
(fun x y _=>YWj x y written second ltac:(lia))_ _ _ o last Lm Pub Flow).
- intros p Bad;discriminate Bad.
- intros p f args Write Call u body loc sh r v V Inv Enter E Out;
exact(Writers p f args Write Call u body loc sh r v(Yqt _ _ _ _ _ _ Within V)Inv Enter E Out).
- vm_compute;reflexivity.
}
exact(YWj last t written second ltac:(lia)(f_equal(@Yx _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Final).
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YWj x t written second ltac:(lia)(Ydf no_reads YgZ q Pure x t o(proj1 Mx)Run)D B Live).
- intros q f args Allow Call;apply orb_true_iff in Allow as[Write|Read];[exact(Writers q f args Write Call)|].
intros x body ls rt r z Lex Live(vs & Args & Look & _)Run _;pose proof(YcV _ _ _ _(proj1 Mg)Lex)as C.
rewrite C in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YWj x z written second ltac:(lia)(YbP 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z r C Run)D B Live).
Qed.
End Qat7.

Module Qaur.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Example charge_heap_check:forallb(entry_ok(strlit "heap_ptr")fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qaur.

Module Q6G.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi QgM Qcd QbI QaV Qm7 QVI Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qmy QhU QaG QmD Qag Qac QlG QN QJ Qk2 Qe0 Qaf.
Import lemmas.
Import QarM QaR Qbm Qa9 QaI QaO QaT QaA Qaqq Qm7 Qpp QtS Qcr.

Import QYx QbO QcA QiB QaN Qcu Qao QqG QfC Qf1 QaS Qdw Qax Qbi Qf9 Qis Qa3 Qab Qaa QJ.

Example recovery_frontier_checks:
YjK[]YkB=true /\ YhO YkB=true /\
excludes_site YlV Yl9 YkB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YaJU {F}(s t:state 64 F)hp out:
code s=Yi ->base_addr s=n2w sourceBase ->Yo s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(YkB,s)=(out,t) ->Y5D out ->
exists top,Yo t top /\ aligned 3 top /\ w2n hp<=w2n top<=w2n Yy.
Proof.
intros C Base H Low A Cap Run Resume.
destruct recovery_frontier_checks as(Marks & Pure & No).
assert(Init:Yf4 s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:YWD YkB s 0).
{ apply(Yal0 YkB s C Marks);intros lower Old key sh tail st Visit Bound.
exact(YakR YkB s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(Yvw YkB s 0 C Base Rel(YkB,s) (reached_root _ _)Pure _ t Run Resume(N.le_0_l _)Init)
as(top & Top & _ & _ & Al).
assert(Floor:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YWE _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h & Ptr & Size).
rewrite Top in Ptr;injection Ptr as <-;exists top;auto.
Qed.

Definition YgPH {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt out t hp,lreach root gate site u ->
QJ.entry_call u(strlit "recover_authority")xs b ls rt ->
Yh0 u written second ->Yo u hp ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->
forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell.

Theorem YgPJ {F} root(gate:state 64 F)site xs written second:
mapped gate ->base_addr gate=n2w sourceBase ->w2n written<=w2n second ->
YgPH root gate site xs written second ->
Yha root gate(fun t=>Yh0 t written second)site(strlit "recover_authority")xs.
Proof.
intros M Base Order Cells u b ls rt out t Path Pair Enter Run Good.
pose proof(Yac _ _ _ _ Path)as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
change(b=YkB)in Id;subst b.
pose proof Pair as(hp & a & d & H & A & Cap & Group).
pose proof(proj1(proj1(proj1 Group _(or_introl eq_refl))))as BaseW.
change(sourceBase<=w2n written)in BaseW.
pose proof(YvM u written second hp Pair H)as Floor.
assert(Res:Y5D out)by(destruct out as[[| | | |v|tag err|event]|];cbn in *;tauto).
destruct(YaJU(set_locals ls(dec_clock u))t hp out(proj1 Mu)
(eq_trans(YOq _ _ _ _ At)Base)H ltac:(lia)A Cap Run Res)as(top & Top & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Yvn u t written second hp top Pair H Top Al Size D B
(Cells u _ ls rt out t hp Path Enter Pair H Run Good)Order).
Qed.
End Q6G.

Module QadC.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qiu QDi QbI Qar Qbx QcV Qa4 Qaq Qdk Qad Qae QZ.
Open Scope N_scope.

Import QYx QaiF QT QU QJ Qfv QQ QG Qaf Qab QbT.

Definition Ykn(owns:word 64->N->Prop) (key b:word 64)n :=
owns b n \/ (b=key /\ n=24).




Theorem Yk8n {F}(s t:state 64 F)hp owns prefix row suffix key value ret:
YdC s hp(Ykn owns key)(prefix++row::suffix) ->
List.NoDup(map Yv(prefix++row::suffix)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n key ->w2n key+24<=w2n hp ->Yas row=20 ->
(forall a,Yct key 20 a ->YA key 24 a) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->
Ya s(strlit "t")(Yv row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YdC t stop(Ykn owns key)(prefix++Ydt row new::suffix) /\
forall b n a,Ymx(Ykn owns key)(prefix++suffix)b n ->
YA b n a ->memory t a=memory s a.
Proof.
intros Group Unique Bounds Base Room Width Query Hp Al Cap M Tab K V Run.
apply(Yapa s t hp(Ykn owns key)prefix row suffix key value ret Group Unique).
- intros b n[Owned|(-> & ->)];[exact(Bounds b n Owned)|lia].
- intros cell Q;exists key,24;split;[left;right;auto|apply Query;rewrite <-Width;exact Q].
- rewrite Width;pose proof(w2n_lt hp);lia.
- exact Hp.
- exact Al.
- exact Cap.
- exact M.
- exact Tab.
- exact K.
- exact V.
- exact Run.
Qed.
End QadC.
