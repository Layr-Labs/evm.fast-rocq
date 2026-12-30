From Candidate Require Import ProofBatch0128 ProofBatch0126 ProofBatch0123 ProofBatch0078 ProofBatch0093 ProofBatch0092 ProofBatch0100 ProofBatch0080 ProofBatch0054 ProofBatch0120 ProofBatch0067 ProofBatch0081 ProofBatch0034 ProofBatch0090 ProofBatch0014 ProofBatch0007 ProofBatch0023 ProofBatch0058 ProofBatch0001 ProofBatch0121 ProofBatch0000 ProofBatch0021 ProofBatch0066 ProofBatch0024 ProofBatch0084 ProofBatch0039 ProofBatch0002 ProofBatch0127 ProofBatch0131 ProofBatch0124 ProofBatch0125 ProofBatch0013 ProofBatch0057 ProofBatch0122 ProofBatch0149 ProofBatch0138 ProofBatch0076 ProofBatch0062 ProofBatch0157 ProofBatch0156 ProofBatch0158 ProofBatch0130 ProofBatch0129 ProofBatch0114 ProofBatch0091 ProofBatch0104 ProofBatch0035 ProofBatch0077 ProofBatch0022 ProofBatch0089 ProofBatch0118 ProofBatch0087 ProofBatch0053 ProofBatch0047 ProofBatch0003 ProofBatch0006 ProofBatch0026 ProofBatch0012 ProofBatch0004 ProofBatch0059 ProofBatch0018 ProofBatch0036 ProofBatch0037 ProofBatch0088 ProofBatch0019 ProofBatch0095 ProofBatch0134 ProofBatch0106 ProofBatch0083 ProofBatch0063 ProofBatch0056 ProofBatch0011 ProofBatch0085 ProofBatch0055 ProofBatch0043 ProofBatch0051 ProofBatch0065 ProofBatch0046 ProofBatch0073 ProofBatch0052 ProofBatch0040 ProofBatch0064 ProofBatch0045 ProofBatch0082 ProofBatch0028 ProofBatch0025 ProofBatch0061 ProofBatch0146 ProofBatch0136 ProofBatch0144 ProofBatch0044 ProofBatch0119 ProofBatch0154 ProofBatch0072 ProofBatch0155 ProofBatch0075 ProofBatch0086 ProofBatch0159 ProofBatch0164 ProofBatch0096 ProofBatch0101 ProofBatch0060 ProofBatch0102 ProofBatch0069 ProofBatch0010 ProofBatch0098 ProofBatch0099 ProofBatch0111 ProofBatch0147 ProofBatch0109 ProofBatch0103 ProofBatch0009 ProofBatch0005 ProofBatch0008 ProofBatch0097 ProofBatch0140 ProofBatch0167 ProofBatch0032 ProofBatch0160 ProofBatch0171 ProofBatch0148 ProofBatch0151 ProofBatch0139 ProofBatch0142 ProofBatch0152 ProofBatch0153 ProofBatch0041 ProofBatch0015 ProofBatch0017 ProofBatch0042 ProofBatch0020 ProofBatch0150 ProofBatch0070 ProofBatch0049 ProofBatch0050 ProofBatch0038 ProofBatch0074 ProofBatch0071 ProofBatch0029 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0068 ProofBatch0115 ProofBatch0105 ProofBatch0132 ProofBatch0116 ProofBatch0117 ProofBatch0113 ProofBatch0137 ProofBatch0079 ProofBatch0141 ProofBatch0170 ProofBatch0176 ProofBatch0163 ProofBatch0161 ProofBatch0112.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia NArith.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module Qdzv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6.
Import QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7 QZy Qax Qtp Ql0 QAr QP0.
Import byte.
Import Qjt QOM QOi QiA QMk QDc QLB QhC QpQ QdN Qbn Qbe QEy QD4 QPB QKp QgK QxR Qb7 Qa6 Qc9 QdT QzQ Qts QN7 Qaq Qbv QmR QOF QGq QPq QNm QMf QcZ QiZ Qgp Qo1 QiW Qkl Qxv Qx9 QQF Qbo QOy QPh QOz QQT QI1 Qty QbD QAZ QPn QDe QRy Qny QRz QRA QRs QRB QaW Qug QNg QOj Qbm QRQ QRd QxN QJj Qmv Qa2 Qmy Qao QaL QaG QqA QvA QCd.
Import QFa QSc Q2m Qqi Qk5 QPc Q2L Qth QcH MessageFields.
Import Qaw Qa4 QeD Qa5 QpL Qgk QaZ QMK Qyf QQG QBp QRw QO1 QNP QB9 QeH Qkd QQg QIo QEJ QQa QR2 QyZ Qvc Qm5 QjX QBm QDh QbJ QT3 Qvy QUb QUw QUc QUd QRT Qom Ql8 QaO QkU QuB Qjq QtM QqV Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Q3T QbH Qix QRg Qdk QfR QJe QQQ QaN Qbp QbU QfI Qbt Qgy QaY QuG Qby Qe3 QNn QGz QhI QNj QnT QuE Qhe Qxo QNW QNr Qkg Qbg Qf1 Qrs QPZ QvE QDt QO5 Qm3 Qks Qbf QiK.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QuO Qp6 Qtv Qfa Qn9 QjN QqQ QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QpG QjB QzC Qwn Qgf QeI QdC QBU Qwf Qlz QrJ QfO Qm4 QrC Qvf Qr6 QuS QrS Qfo QaA Qb5 Qhr Qdz QoG Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qq0 QuV Qu8 QtC Qj3 QkG QkN QhQ QtS Qsy Qra QrY QuZ QrA QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw Qkq Qad Qap QiJ QfQ Qu5 QlT QjT.
Import Qja SiteTracker QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX.
Import QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP Qs8 QU Qbk Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre QrN QeX QtR QoH Qn4.
Import QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD.
Import QvX QvY Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2.
Import Qde QpK Qcg QAj QzB QBI QzR QBy IRBackCapBuilderShift.
Import QjK Qli QAh Qdo Qh8 Quz QfM Qee Qb6 Qar.
Import Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai.
Import QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV QyT QTF QOn QjI Qcc QDf QkC Qb0 QyW Qj0 QAC Qzr.
Import QHO QD7 Q2c Qtp Ql0 Qyg QAr QBk Qk7 QEs Qax QYp QNu.
Import Parameters SourceSemantics.
Import QbgQ Qfa Qb0 Qan QaJ Qap QS1 QFy Qaj Qgv Quu QQ QbS Qbk Qab Qai QJ Qah Q98 QTG QUV Qaa QN Qaq QkC QG Qad QdX QuA Qcr6 QAK Q1y Q7L Qee QBm Q6i QVS QaR QL9 QgB QHS Q1o QNu QBk Qyg.
Import SiteTracker.
Import Q4c Qdfe Qdfc Q6J Qag Qfm QhH Qjp Qb8 QRL QcqW QcI.
Import ListNotations.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbSl Qvu Qag QjO Qac QQ QY QT QN QaS Qeq QaVJ QaVI QbSm QEi QE5 Qau Qad Qae Qug QHO QyW Qn6 Qaw QMl Qdo8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition Ymdm n:exp 64:=RField n(Var Local(strlit "leaf")).
Definition decode_args:list(exp 64):=[Ymdm 1;Ymdm 2;Var Local(strlit "a")].
Definition no_leaf:prog 64:=panLang.If(Cmp asm.Equal(Ymdm 0)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 1)))panLang.Skip.
Example optional_parts:YFF=DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[Var Local(strlit "addr")]
(Seq no_leaf(DecCall(strlit "a")One(strlit "alloc")[panLang.Const(n2w 56)](Seq(panLang.Call(Some(None,None))(strlit "decode_account_from_leaf")decode_args)(panLang.Return(Var Local(strlit "a")))))).
Proof. vm_compute;reflexivity. Qed.
Definition Ymdn:=strlit "decode_account_from_leaf".
Lemma Ymdo:FLOOKUP Yh(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(YbVP,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma decode_table:FLOOKUP Yh Ymdn=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma three_words(v:panSem.v 64):shape_of v=Comb[One;One;One] ->exists a b c,v=panSem.RStruct[ValWord a;ValWord b;ValWord c].
Proof.
intro H;destruct v as[w|fs|nm fs];try discriminate H.
cbn[shape_of]in H.
destruct fs as[|x fs];[discriminate H|].
destruct fs as[|y fs];[discriminate H|].
destruct fs as[|z fs];[discriminate H|].
destruct fs as[|z2 fs];[|discriminate H].
cbn[List.map]in H.
assert(X:shape_of x=One/\shape_of y=One/\shape_of z=One)by(injection H as A B C;auto).
destruct X as(X&Y&Z).
destruct x as[[xw]| |],y as[[yw]| |],z as[[zw]| |];try discriminate X;try discriminate Y;try discriminate Z.
exists xw,yw,zw;reflexivity.
Qed.
Lemma Ymdp {F}(m t:state 64 F)present ptr len:FLOOKUP(locals m)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len]) ->evaluate(no_leaf,m)=(None,t) ->t=m/\present<>n2w 0.
Proof.
intros L E;unfold no_leaf in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
assert(G:eval m(Cmp asm.Equal(Ymdm 0)(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(present=n2w 0)then n2w 1 else n2w 0))).
{ unfold Ymdm;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. }
rewrite G in E;cbn[ValWord]in E.
destruct(bool_decide(present=n2w 0))eqn:P.
- assert(X:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by(apply Bool.negb_true_iff,Bool.not_true_iff_false;intro B;pose proof(f_equal w2n(proj1(bool_decide_spec _)B))as Bad;vm_compute in Bad;discriminate Bad).
rewrite X in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=? _)in E;discriminate E.
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-.
split;[reflexivity|intro B;pose proof(proj2(bool_decide_spec _)B)as Q;rewrite Q in P;discriminate P].
Qed.
Theorem Ymdq {F}(e c0:state 64 F)c x args b ls rt lo hi n:mapped e ->YgI2 e lo hi ->YaJ n(globals e) ->hi<=n ->lreach YFF e c x ->YN c Ymdn args ->QJ.entry_call x Ymdn args b ls rt ->Y8(set_locals ls(dec_clock x)) ->Yljb(set_locals ls(dec_clock x)).
Proof.
intros M Span(hp&Hp&Grow&Lim)Hi L Here En Ar.
rewrite optional_parts in L.
destruct(Yl0 _ _ _ _ _ _ _ _ L)as[(-> &_)|(lb&ll&lt&leaf&z&Enter&Run&Sh&Rest)];[destruct Here as(Bad&_);discriminate Bad|].
assert(Lb:lb=YbVP).
{ destruct Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk;unfold lookup_code in Lk;rewrite Ymdo in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- _ _;reflexivity|discriminate Lk]. }
subst lb;destruct(three_words leaf Sh)as(present&ptr&len& ->).
set(m:=set_var(strlit "leaf")_ _)in Rest.
pose proof(YQ _ _ _ _ Run M)as Mz.
destruct(QdDj.YK2 _ _ _ _ _ _ _ Rest Here eq_refl)as(t&Skip1&Rest1).
assert(Lf:FLOOKUP(locals m)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ymdp m t present ptr len Lf Skip1)as(-> &Present).
destruct(Span(set_locals ll(dec_clock e))z present ptr len eq_refl Run Present)as(_&Fit).
pose proof(YbVV _ _ hp _(proj1 M:code(set_locals ll(dec_clock e))=Yh)Hp Run)as Hz.
destruct(Yl0 _ _ _ _ _ _ _ _ Rest1)as[(-> &_)|(ab&al&at0&cell&w&Enter2&Alloc&_&Rest2)];[destruct Here as(Bad&_);discriminate Bad|].
destruct(Yo3 m _ _ _ _ _ _ _ _[ValWord(n2w 56)](proj1 Mz)Yew Enter2 eq_refl)as(-> & ->).
assert(N56:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 56)]))(dec_clock m))(strlit "n")(n2w 56)).
{ unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Alloc with evaluate(_,?y)=_=>set(ae:=y)in*end.
destruct(YdU ae w _ _(proj1 Mz)N56 Alloc)as(q&Q&Space&Top& -> &_&Gw).
assert(q=hp)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord q))in Q;rewrite Hz in Q;injection Q as<-;reflexivity);subst q.
set(m2:=set_var(strlit "a")_ _)in Rest2.
assert(X:x=m2/\args=decode_args).
{ destruct(QdDj.lreach_seq _ _ _ _ _ _ _ Rest2 Here)as[A|(r&_&A)].
- destruct(YFC _ _ _ _ _ _ A)as(-> & ->);destruct Here as(_& <-);split;reflexivity.
- exfalso;pose proof(QdDj.Yk3C _ _ _ _ _ _ A Here)as Bad;vm_compute in Bad;discriminate Bad. }
destruct X as(-> & ->).
pose proof(YQ _ _ _ _ Alloc Mz)as Mw.
assert(Args:extra.OPT_MMAP(eval m2)decode_args=Some[ValWord ptr;ValWord len;ValWord hp]).
{ assert(A1:FLOOKUP(locals m2)(strlit "leaf")=Some(panSem.RStruct[ValWord present;ValWord ptr;ValWord len])).
{ unfold m2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lf. }
assert(A2:FLOOKUP(locals m2)(strlit "a")=Some(ValWord hp))by(unfold m2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold decode_args,Ymdm;cbn[extra.OPT_MMAP eval];rewrite A1,A2;reflexivity. }
destruct(Yo3 m2 _ _ _ _ _ _ _ _ _(proj1 Mw)decode_table En Args)as(_& ->).
destruct Ar as(h1&fp&sp&Ap&Oa).
exists h1,fp,sp,ptr,len;split;[exact Ap|split;[exact Oa|split;[|split]]].
- unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len) |+ (strlit "acct_out",ValWord hp))(strlit "p")=Some(ValWord ptr));rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len) |+ (strlit "acct_out",ValWord hp))(strlit "n")=Some(ValWord len));rewrite !FLOOKUP_UPDATE;reflexivity.
- pose proof(proj1 Ap)as H1;change(FLOOKUP(globals w)(strlit "heap_ptr")=Some(ValWord h1))in H1.
rewrite Gw,FLOOKUP_UPDATE in H1;destruct(decide _)in H1;[|contradiction];injection H1 as<-;specialize(Space Lim);lia.
Qed.
End Qdzv.
Module Qdzw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Lia.
Import QG Qaa Qav Qaj Qaf QJ QT QaM Qai Qch Qc8 QN QQ Qb2 Qet Qjv Qvp Qagy QlA QuC QyI.
Import Qj6 QLI QdEL.
Import QdFD QdGC QdGD.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QMt Qb2 QT Qca Qai QJ QeT Qaa QN QG Qlg.
Import words.
Import Q7d QG Qahn QqW Qsh Qa7 Qag QQ Qaf QJ QN QT QU Qlg Qany Qane Qu7 QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3 Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qca Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
Import QKN Q9b.
Import Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU Qacu Qw4 Qayn Qnz QbD QbG Qayo QGF Qayp Qe7 Qayq.
Import option.
Import Qat QaE QcS Ql8 Qc5 QaP QbX Qbt Qauy Qc0 QbF Qav2 QYi Qca Qez Qar QiV Qfc QtD Qr7 Q6H Qaz2 QazI QazJ QCB QcQ QazK.
Import SiteTracker QaL QgE Qi7 QanC QaG.
Import asm.
Import list.
Import alist.
Import QcF Qci QcR QzM Qgx Qe5 QnZ Qd2 QxC Qf5 Qxy QFu QazO Qfh Qcp QeQ QjS QiN Qlx Q5C Qb0N Qb0O Q6c.
Import Q8M QaiJ Quk QvS QaiK Q4v Qcl QdM QcP QgP Qfe QlW QaO Qa8 Qa5 Qfn Qhi Qnh QoL Qbb QoV QmT Qdr QiY QdU Qdd QmS QkR Qfs QpN QdH QaRa QaRb Qsb QgM QSW.
Import QjG Qch Qc8 Qb0Q.
Import QaC QbJ QaY QfN QcX Qgy Qtl QmJ QjL Qhm QZB QZP QcD Qe8 Qfv QzF QcJ QaF2 Qw3 Q2q QAl QV1 QiW QCb QdG Qgp Qby QiZ Qcx Qaan QgQ Qbf Qto Q52 Qac3.
Import Qzz Q85 QuT QeY QCW QAk QbM QcB QqM QAH QqW QaNW QaNX Qxx Qabr QaNU QTo QTu QUh Q4Q QrL Qb5 QaNb Qb0R QaY9 QHX Q1U QLV QaYC QiT QaYF Qsh Qb0S QQq QaYQ Qb0T Qb0U Qb0V QMS Qyl QjC QxM Qxj Qrh Qm2 QQK Qcz Qjg Qii QxR QZG Qb0W Qac4 QEx Qa0 Qpc QPV QaF1 QaF0 QgO QMQ QfZ QsC.
Import ffi.
Import Qkr QC0 Q50 Qabq QaKS Qc2 QPP QaN7 Qgh QaRE QaRF QaRG QAe QvB QaRI Q9V QaRY QaRZ QOb QAc QaHJ QoM QaRH QjO QlD QaRe QaYD Q28 Qabo Q0C QeM QnP Qiy QbI Qdk QbH.
Import Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QdP Qn8 Qmb Qji Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qcd Qj1 QmV Qld Qll Qi3 Qcs Qco QfX QfR Qqp Qow QqO Qv6 QiU Qfl Qy8 Qrj Qqs Qvi QwQ.
Import QlM QdA Qfu QEi QzH Qik QrU QF0 QBJ Qzp QDG QB7 Qmt QEt.
Import QjR QBY Q41 Qg1 QdR Qlj.
Import QlG QmD QmE Qjf QfU Qdi QdO QlI Qiw Qjm Qgj QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y.
Import Qlh.
Import QoX QGa QIZ Qkn Qgc Qgn Qj5 QaY5 QaY6 QaY7.
Import QaM QNN QKB QaA Qjp Qn7 QhH Qar QY QNT QK5 Qca Qbz Qax Qbg QaD QOh QHm Qb8 Qfm QcSe QeT QcSm QQC Qaq Qas Qne Qaz QOD QPv Qbo Qcj QCB QcF QcI Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QgN Qym QA4 Qdm.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbB QU QaX.
Import Qbw QjR Qaz Qdm QiH Qc2 Qb1 Qb7 QaV QBY Qvb Qcy QgN QsV Qbm Qof QFI QiQ QaM QNN QcSl QcSn Qb0b Q0x Qb0Z QcSo QaA QlS Qjp QhH QB1 QY Qky QvW Qbg QD9 QaH QQ QaK Qdj Qe2 Qmi Qab Qbl Qjz Qga QJ Qac Qah QZ6 Q7s Qc0 Qe9 Qaa QN Qae Qbo QcF.
Import Base.
Import Qav Q7s QcSw Qi0 Qjp Qcf QB1 Qar QjF QY Qky Qan Qbg QD9 QaN Qw3 Qa6 QSV Qe2 Qmi Qaf Qb8 Qe9 Qas Qaz Qbf Qad QU QaG Qak QaL QaE Qat Qg2 Qyp QbY Qbl QaV QZ6 Qbo QgP Qdj QvW Qjz QgE QVF QcSx QcSy QcSz QcT5 QaA QlS QhH QT QZ QbD QaF Qaj Qiz QbG QYU QQ QaK QAI Qab Qai QbnP Qeg Q5P QJ Qac QcSp Qc0 QbnD Qb4 Qaa QN QG Qgx Qae QcF.
Import HostMemory.
Import pan_commonProps.
Import QlS QhH Qp6 QcT9 Qc0 Qbm Qfc QcT6 QcTA Qcl QYY QcTF QTL QZG QNN Q4v Qdh QbP Qj7 QkB Qev QmQ QMt QN6 Qff Qlg Qdp Qb0Y Qc9 QMu Qpp QOT QOl Qd8 QbA QN5 QrD Qjs.
Import QcZw Qcal Qqb Qkq Qvf Qr6 QuS QrS Qb9 Qcam Q8A Qea QWP Qsj QfM Qcj QMH Q5U QcbU QcbT QcbS QcbJ QcbK Qdo Qvm Qpf QcZz QcbX Qra QcbW QcbR Qwz QaS QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 QzW QzL QBH QuM Q5E QeE Qqw Qnp QaA Qb6 Qfo Q8N QbT Qar Qdz Qca Qfm QeT QrA Q2I Qca9 Qrw Qms Qiu Qlc Qdt Qj3 QkG QkN QcN Qcb Qe9 QhQ QbN Qcu Q64 QwJ Q2o QsJ Qrf QbF QdX Qov QaI Qid QWA QcTb Qu6 QfO Qcbe Qcbb Qcbc Qcbd QdW Qlz QmA QdB Qcbg Qcc4 Qm4.
Import QcZM QMv QccB Q6Q Qie Qcc6 QcZS Qaq QccC QccW QccV Qccg Qccp Qcd6 QLD Qca3 QrC QrJ QcaB QcF Q80 Qmm Qls Qca7 QrT QqN Qjk Qln QkO Qcd7 Qcaj Qr4 QcI QcYv QYw QnM QYl QcTZ QHB QT9 Qcd8 Qu5 QBx QcP7 QJL Qwe QlT QjT Qja.
Import Qmh.
Import QMs Qk1 QOq QtU Qw3 Qg2 QgE QPW Qui QJm Qbe Q1t Qil QbNv Qmv QLN Qut Qxv QgP.
Import QQ1 Q9P QbM4 Q6f Qi0 QZp QkT QoB.
Import QPQ QCZ Q7r Q9O Qm5 QaD Qa6 Q43 QdC Qaz Qbv Q1Y Qn5 Q95 QzQ QAZ Qcy QQd Q4w.
Import QXI Qq1 QdT QbDU QbAX QbAU QjM Qfb QbAW Qb4 Qq5.
Import QjA SiteTracker.
Import Q1j QYG Qw2 QlO QcA QdN QW1 Qj4 Q8X QbQ0 QMi.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci QaP QaU Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QjG QjW QNz Q6g Qiz QqU.
Import QDl Q14 Q2g QVu.
Import QbS QbDl QT8.
Import QGX Qrg Qw4 Qxb Qd2 QnZ QBs QHE QNk QBe Qt2 Qgx QLg.
Import QHF QOX Q4h Qkf QKF QVP QAO Q83 QBh Qjc QTP Qf9 QBl QbDc Qjo QpS Qi1 QCU Q3p QbDd QbDe QbDf QQ5 QbDg QbDj.
Import Q0t.
Import QbPU Qxu QGd QrM QbPj Q7n QbQ1.
Import QwX Qvp Qrk Qyu QmZ Qer Q2D QbPZ QbPa QbPb Qv5 QkD QbPY Qia Qjd Qjj Qjv QrW Qet Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs QQv Qmy QmL Qw7 QqG QNJ QNZ Q8I QoG Qd5 Qey.
Import Qo5 Qc8 Qrv Qeh Q2E Qcg Qn4 Qvz QvN Qh4 QAF QMZ QuG Qzh Qno Qqn QJg QkK QqD QIY QFV QlQ Qqj Qec QLE QnG Qfi QyX QoA Qo8 Qsg QsR Qqd Qoe.
Import QpU.
Import Qhi.
Import Qpz Qcc QCO Qjr QbX Qrx Qcv QNY QO7 QdZ Qk9 Qfq QaF Qdv QJE QVH QBF Q9t QUJ QoR Qhr QcW Qv3 QdY QeF Qei Qbn QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi QpL Qgk QhO Qxd QBX Qmt QiO Qom QqV Ql8 Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf QcH Qe8 QkU Qth QuB QC3 QDj QgQ Qgp QiW QbD QnT QbG QCz Qqi QtM QEK QDQ QCL QbY Qo1 Qkl Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qas Qa3 Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy.
Import QHd QjI Qf1 QBP Qpa Qk7 Qbp QkI QE0 QbU Qpg QEk Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw Qdb Qbx.
Import QFm QdM QqB Qab QmX Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN Qto QwF QbM Qa1 QfN Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 Q5Y Qct.
Import QaF4 QjO Qow Qc7 QlN Qbt QV2 Qdu Q8a.
Import QeM QnP Qdk QbH.
Import Qf4 QlR QhW Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import QnL QoC Qp9 Qo2 QaN Ql4 QoK Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QiR Qsm QbQ9 Qso QbQA QiC Qqm QbQB QbQC QbQD QVj Qlr QC5 QEN QTy Qoo QZ5.
Import QKF QagN QaqQ Qut QaqS QadR QadQ Qa9P.
Import Qx9 QW2 QV5 QIT QGE QBq QpL QPz QJw Qwx QxA.
Import QIe QNw Qcs Qi3 Qj1 QfR QcU QkW QWy QbRJ QBx QbRK Qch QAP Qyu Qh4 Qiq Qns QlL Qdm Qbz QaX QaM QDm QET QaKA QDn QX0 QfZ QtU Qiz Qmh QjG QxY QkF.
Import QYC Qk5 QQJ QFf Qgp.
Import Q1I Qno.
Import Q3f Q0L QQp Q2Z QOV Q3I Q2f QbH QYT QYE.
Import QBW QwF Qsk Qx3 QG3 Qvz Qfe Qto QCo QCp QFH QGK Qju Qyi QiD Qde.
Import QGW QIN QzM QxC QqB QdM.
Import Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd Q2V QJ2 QLs Q3o QTt QnO Q36 QaS QmI QZb Q3O QyQ Q0k Q4l QYV QLN QT5 QDA QLO Qf7 Q2l.
Import QdE QQR QSA QmH QVr QVA QSJ QVI QSC QAF QBe Qt2 Qi1 QpS QBs QoS Qgq Qqy QzV QuG Q8s.
Import Qwe QlT QjT Qja QcM Qrk QXM QYX QAw Qh5 Qkf Qqn QH8 Qrz Qyx QqY Qaya QaMh QTD QWx QTn QakK QRG QNS QvL QRa QQz QDb QDC QSO Q9L QSN Qkt QsL Qwt.
Import QXc Qzh QbDZ QbbU Qwc QbNo Qbrd Qbfx QbiG QU4 QUG QQ4 QB4 Qbre QyS QBr Q8W Qbrt.
Import Q49 Q6j QEM QbA3 QbA0 QzS QAT Q87 QRV Q2k QPR Qzg Qs5 QiJ Q9m Q3X Qy7 QbQl QLT Qbf QeZ QKv QkL QiM Qdb Qte QuH QcW QjB Qbx Qkq QON QAa Qqu Qi4 Qiu Qmf QC1 QzI QZY Qwd Qkd Qqv QW6 Q46 Qr1 QwN Qwk QKY QVo QBo Qgd Qj2 Qe7 QtV QbO Quh QUU Qwo.
Import Q1Z BBCopy.
Import QRZ Qyw Qyh QVG QP7 QpY Qkx.
Import Qpi Qnm Qcx QgB Q4S QrR QpP Qsi QeI Qgl QaI Ql9 QkC Qas QVx Qgv Qjh Qfa Qh8 Qjt Qb0 QjX QdV QZm QGf QGC QUf QLP Q1P QfL QnE.
Import Qnk BBPc Q47 Q48 QpM Qm9 Qxu QP3 QZL QzT Qcr Qt3 QpF Qh9 QeX Qoz Qi8 QRe QMD QUB Q5w.
Import Qbrq Qv7 Qkv Q8Q QVb QwH QbQP Qa9c Qbri Qyk Q2w QAo Qbrj Qd5 QbV Qjo Qvo QGD QGh.
Import QbN Qbr Qai QbE Qmn QVy QgO QjL Qc8 QL5 QgM QV3 Qck Qjw Qgg Qc6 Qdn Qjm QWd Qda QAl Qvg QmJ QcH QyE Qaj Qav QXk Qo9 QiV Qe9 QvC Qeg Qmi QNF QJ6 QyM Qn3 QXd Q5z QdG Qdj QrE QSW QbQ QPP QrL QTo QTu QFj Qga QC0 Q2d Qfv Qaad Qkr QbB Qbj QMr Qof QiH QgG QPk QZ8 Qt4 QCe Qbm Qpm QdI Qabx QcQ QeW QWJ QcC QqE Qly QhO QgH Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qcp QhF Qacy QeQ Qbh QkA QDx Qd2 QGi QBK QaL Qpj Q7U QN4 QUS QdR QRo QaG.
Import Qcd9 Qb8a QcdA QOx Qb8Z QbQO Ql8 Q7R Q6C QHM Q19 Qan Qbg2 Qbrv Qbrk Qbrl Qui.
Import QpU QJv QcJ.
Import Qbrf Qbrg Qbfy Q8Z QbiE QU6 Q96 QbP QfQ QbK QnW QJE QbQz QNY Qb9u QVl QcZe QcZf QeN Qa8 Qf9 Qd3 QcZd QcZi QmG Qv3 Qrq QxF QQ3 QoT Qce Qxb QUT QbbT Qbru Qbrh QcZj Qbfz QcQj QbS QbQE Q7h Q5v Qb6 QHf Qqz Qb5 QcZ QcZg QcQ9 Qkk Q7j QcQX QcQa Q8O QcQA Q23 Qaz Qcu Qfq QRr Qku QaQ Q4z QjO QQX Q8z QZI QdT Qet Qew Qfw QvT QQ9 Qcc Qxw QiF Qoj QOP Q74 QdN QhC QpQ QxL QRO QQk QHa QDg QoF QaD QkZ Qar QaH QPY Qb5F Q9M QO9 QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw QcX QaN QbDB Qci Q6h Q8H Qpz Qjr QaO Q5L QAf Qi7 Qjx.
Import Qc0 ProtectedGlobal.
Import Qdv Qf5 Qkz QkM QdH Qe0 Qa6 Qe5 Qlv Qka QdZ.
Import Quq Qgk QjV QkX QkP Qa2 Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg QqR QoI QhN QsH QsE Qfb Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QcY QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QqX Qbt Qd0 QsA.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv Q91 Q76 Q86 QMF QhC QQ9.
Import QbQY QQz QPa.
Import QSO QDC QBr Qd3 Qql QRa QFp Qmd Qi3 QfE Qcn QaS QIj.
Import QkP Qc0 Qdv Qlv Qf5 QjV QeF Qki Qka QkX QdZ QiX.
Import Quq Qqe Qum RunInvCont.
Import Qot Qux Qh7 Qtw.
Import QE6 QBS QbN QFC Qdx QcG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 QaM Qvu Qbj Quf Qdn Qiw QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qrh QfZ Qdq QfC QEu QDW QbC QgP QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qtq Qzk QDq Qii QEo QER QHe Qdr Qgd Qs0 Qpb Qpx QkY QbY Qmy Qd5 QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qv9.
Import QA2 QA5 QEW QGv QGQ LowCells QGU QGV QGw QGB QiZ.
Import QFU QG4 QFL QiV QA9 QHv Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qb1 Qaz QgK Qfc Qkh QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog QiS QCP Qwt QDa Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qda Qfy Qf2 Qa4 QcU QbQ QdQ QeK Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx Qg9 QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qgc Qgn Qj5 QgN QlU QdD Qu7 QH5 Qob QHA Qwr Qh2 QH3 QIF QIQ QIC QJI QKg QI5 QJT QJV QKh QJW QKr Qm2 QKz QJU QKf QKn Qmv QJG QJF QKe QiW Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QdP Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll Qy4 QjL Qxe Qx6 QfR QyB QxU Qy6 QzU QAE QIJ QIO QIV QkU QIP QJn QKo QiT QJY QKx Qb4 QgE Qfe Qc5 QcH QlW Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QJo QIR Qqj QKt QfK Qyv Qua QKW QJZ QJf QIt QIb QHC QGP QHY QtQ QoM QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK QjC QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qnt Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QA3 QDH QDY QDZ QD8 QDy QDz QK4.
Import Qyl QxM Qxj QuX QGj QLd QKQ Qqp Qow QqO QKA QEZ QGJ QKu QLl QxV QIv QoJ QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QAf QLh QLp QJ0 QLw QE5 QLA QLq Qkw Qdi Qph Qs1 Qnl QdO QlC Qeo Qef QqF.
Import QA1 Qi6 QdI Qj0.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR QmI Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QdH QbU Qbk QdL Qi7 Qjx.
Import QgA Qlk Qa2 QaL QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qd0 QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qv3 QpU SiteTracker QbQJ Qcx QcY ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdE QdV QHQ Qrg Qwj Qtm QaI Qk3 Qcl QaT QcP QbE Qrv Qax QPM QdM QQh QhF QAJ.
Import QDx Qew Qfw QdR.
Import Qc8 Qch Qsa Qav.
Import Q77 Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq QaV QbQr QbQt Q2W Qu1 Qns Qab QaJ Qdm Qbz Qaj QpK Qqa Qag Qcc QkA QP1 Qyu QaJu QlL QU Qvt.
Import QbL Qpj QdA QLf Qcs QLb QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QdU QxW Qam Qx5 Qgw Qah QET QN8 QbD.
Import Qpz Qbt QbX Qrx QDm Qkf QSk QCO QadL QaU Qja QbG Qay Qde Qac QaC QbJ Qe5 QdY QnJ Qje Qeh Qpy Qy7 QbZ Qat QaE QoR QL2 Qa0 QaX Qiq QN9 QmY QhU Qhr QIq QT QY0 QlJ QqJ QwG Qkx QBK Qaf QaMf QxF QbQu QN4 QXc QQ Qbf QaO Qak QaG QqD QyS Qjr Qci QzE Qcv QFz Qxd QtW QaZ QJK QtU Qc7 QJA Qby QjT QZ5 QcM Qcg QiD QzV Qwe Q3g QbKp QjO QRo Q6j QcdB QcdC Qbl Qh5 QZ QbO QpS Qjo Qf9 Qi1 QbrK Qnc QfP QcZ QxY QbrL Qqz Qap Qad Qb0 Qqy Qce.
Import Qfr Qdb QY Qgq QcW FrameIterationWork Qba QbV QaF Qbx Qa1 QaK QJ Qa8.
Import QbrM Qsd Q49 QHt Qv7 Q33 Qey Qul Qzu Q0u Qai Qej Qer QdF Qaa QN QZK Qwm QBb QjE QG Qh9 QlA.
Import QrM Qag QbY Qc7 Qci QdM Qd5 Qcc QjA QlN QjW QmZ QqP Qiz QoB Qrd QbG QaU QbS QnA Qdj Qk1 Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qta Que QjE QvH Qu9 QpF Qh9 Quj Qvn Qve QtY QvK QvM QvO Qre QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ QT Qoz QsP.
Import Qs8.
Import QU Qar QG QN QaK QJ.
Import FrameIterationWork.
Import Qbk Qba Qnu QbK Qau Qcw QcM Qaa Qlw QoU Qh8 Qk9 QdE QaF Qb0 QkJ Qd2 QY QaJ QZ Qac Qab Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qaj Qav QQ Qai Qdb QjD QnE Qnc QfP QgR.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD Qkv QvX QvY.
Import Qi4 QBb Q0J.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QkQ QkF QmO Qul Qvp Qjd Qte QuH Qb5i Qzu QPI Qet QjB Qch Qjv Qjj QxT Qv5 Qia Qwm QjE QwX Qqu QvN QmX Qt3 Qh9 Q66 QCj QqZ Qcdk QQN QCR QOe.
Import QcJa QcJT Qcdu Qcdm Qyb.
Import Qi4 QHo Q0J QrN QgS Qv7 Q4a Qco0 Qco1 Qco2 Qco3 Qwn Qco4 Qco5 Qkv Qcnz Q33 Qco6 QGy QHp.
Import QcYa QbK QpG QON Qfo.
Import QaA Qey QfL QiE Qb5 Qhr Qdz QhU QaJ FrameIterationWork Qba QoG Qa1 Qcg Qcr Qej Qer QdF QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 QkG Qct QaR Qcu.
Import QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW QKC Qoq QJd QsJ QvZ Qdt Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ QdX Qlc QMv QbF QdY QcZJ QbV QcVK QtC QZe QeN QjT Qcv Qiq QoR Qwf Qlz QrJ Qm4 Qid QrC.
Import BBCopy.
Import QeZ Qr6 Qln QuZ QrA QjD QfP QgR Qbx QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw QcM Qkq QkO Qwb Qv0 Qwi QuI Quv Qup Qus QBT Qanx Q5j Q6R Qie Qj3 QkN QcN QhQ QMu Q9w Qgo Qcd8.
Import QRI QLK QbXK QcBt Qc2z QbWe QcdD QJp QpT Qur Qb7 QcHI QWS QpE Qqt QXD Qaz QcHL QcHP QSM Qlg Q81 Q62 Qc2y Q4F QGe QcHD QlA Qcdv QiB QHr Qzw Qcdz Qcdy QXW Qcb QaiD Q7C QcC6 QUW.
Import QcoY Qtz Q5E Qcgk QcpI.
Import QmU QT9 QcoJ Q5F Q6S QcoK QcoL QcoM QkI.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qmm QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbv QaZ QaT Qaj Qav QaB.
Import QgG.
Import Qcz.
Import QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QWW QWK Q0l QNl Q1v Q0W Qii Q1M QWh QeR QvV Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qlo QgF Qbq QaP Qud QT Qag QU Qca Qan QQ Qaf QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QoY Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qn7 Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qce3 QnM Qqw QLD Qnp QeE QZ3 QaK QaF.
Import Qtt Qcop Qc5Z Qj6 QTZ QRv QMX Qxt Qex QMy Qdw QIL QGR QoO QNx Qc2 QbW Qq9 Qmr Qd9 QTK QwI QcoQ Qb1N QBL QfJ QND QcoR Q1C QRp Qcov Qu2 QcpJ.
Import QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QjR QD3 QvV Qud QGR Q2Y Qcot Qeu Qe6 Qfk Qc1 Qdq QdJ Qa7 Qf3 QbE QfC QaZ Qbz Qf2 Qdg QeG Qbw Qa4 Qd4 Qdn Qc6 Qaw Qak Qdl Qc9 QcE QfB QeL QbC Qft Qf8 Qgb Qbj QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qdp QaYG QPH Qc2 QaYM QaNT QaYd Qmr.
Import QaYf Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2g QaZL Qhh QaXz Qbc Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2a Qc2c Qc2q Qc2w Qvi Qc2p QS3.
Import Qfy Qgo Qbi QaT.
Import Ql7 Qcp QY Qbh QjS QeQ Qa3.
Import QbOb Qb1 QcR Qep Qaz QkB QaP QU QaV Qda Qay QbT Qaj QRX QTq QeR QDP Qjw QWh QbPM QbPN QfX QfR QsC Qbr QbX Qbt Qcs Qco Qqp Qow QqO Qao Qld Qll Qax Qaa Qv6 QMQ QiU Qy8 Qrj Qqs Qkc QcU QGs Qam Qcd Qmd Qc4 QeB Qge QdS QoM QcG Qdx Qi3 Qgm QbOc Qank QrW Qvp Qcn Qfl QfE QbL Qand Qanc QSo Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qcq QOc QEU Qmw QJ QaM Qac Qem QaL QQ QG QN QT Qaf Qab Qad Qdu Qbv Qd7 QaS Qru Qk2 QNh Qa9 Qbd QbQ QaQ QaI QkS QgT Qcu9 QcuB QcsJ QcH4 QaiD QLL Qc5Z Q62 Qca QnF Qib Qas Qae QbOd QdE0 QdE3 Qc2r Qds Qfc Qasc QaB QOp Q9w Qob QaD QND Qc2n Qcov QRp Qcou Qdt QBL QdE8 QdE9 Qcu2 QcuF QcuG QdDl QdDn QdDo QdDp QdDz.
Import QiB Qcoy QwI Qcow Qb2 Qex QgV Qck QbN Qaq QZ Qan QdD Qcz QlU ProtectedGlobal Q4u Qjg Qii.
Import QcoQ Qb1N Qc2x Qc2b Qc2k.
Import SiteTracker QcpJ Qtt Q1C Qq9.
Import QW9 QUN QBE Qu2 Qj6 QuA QTK Qlg QdE4 QdDj QdEA Qau Qcw Qai Qkp Qav Qet QaN QtI QPl QanQ Qanb Qew QanT QanR QanS QanW Qjv QanX QanV Qu7 Qane QaH QdE2 QdE6 QdE7 QdEB QdEC QdEK QdE5 Qag QdF7 QdEr QdFD QdFB QdG9.
Import QdLL QdLM QdJW Qqx Q4J QdAy QaqM QrW Qas QaI QlZ Qb8t Ql7 QaS QJi Qan5 QaoS QaqG QgT QanV Qaky Qao6 Qs1 Qdy QdGP QdGE QdGD QdnQ QdLN QJB Qim Qe4 Qel Qek QeT QBE Qtt Qn7 QhH Qdzt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6.
Import QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7 QZy Qax Qtp Ql0 QAr QP0.
Import byte.
Import Qjt QOM QOi QiA QMk QDc QLB QhC QpQ QdN Qbn Qbe QEy QD4 QPB QKp QgK QxR Qb7 Qa6 Qc9 QdT QzQ Qts QN7 Qaq Qbv QmR QOF QGq QPq QNm QMf QcZ QiZ Qgp Qo1 QiW Qkl Qxv Qx9 QQF Qbo QOy QPh QOz QQT QI1 Qty QbD QAZ QPn QDe QRy Qny QRz QRA QRs QRB QaW Qug QNg QOj Qbm QRQ QRd QxN QJj Qmv Qa2 Qmy Qao QaL QaG QqA QvA QCd.
Import QFa QSc Q2m Qqi Qk5 QPc Q2L Qth QcH MessageFields.
Import Qaw Qa4 QeD Qa5 QpL Qgk QaZ QMK Qyf QQG QBp QRw QO1 QNP QB9 QeH Qkd QQg QIo QEJ QQa QR2 QyZ Qvc Qm5 QjX QBm QDh QbJ QT3 Qvy QUb QUw QUc QUd QRT Qom Ql8 QaO QkU QuB Qjq QtM QqV Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Q3T QbH Qix QRg Qdk QfR QJe QQQ QaN Qbp QbU QfI Qbt Qgy QaY QuG Qby Qe3 QNn QGz QhI QNj QnT QuE Qhe Qxo QNW QNr Qkg Qbg Qf1 Qrs QPZ QvE QDt QO5 Qm3 Qks Qbf QiK.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QuO Qp6 Qtv Qfa Qn9 QjN QqQ QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QpG QjB QzC Qwn Qgf QeI QdC QBU Qwf Qlz QrJ QfO Qm4 QrC Qvf Qr6 QuS QrS Qfo QaA Qb5 Qhr Qdz QoG Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qq0 QuV Qu8 QtC Qj3 QkG QkN QhQ QtS Qsy Qra QrY QuZ QrA QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw Qkq Qad Qap QiJ QfQ Qu5 QlT QjT.
Import Qja SiteTracker QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX.
Import QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP Qs8 QU Qbk Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre QrN QeX QtR QoH Qn4.
Import QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD.
Import QvX QvY Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2.
Import Qde QpK Qcg QAj QzB QBI QzR QBy IRBackCapBuilderShift.
Import QjK Qli QAh Qdo Qh8 Quz QfM Qee Qb6 Qar.
Import Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai.
Import QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV QyT QTF QOn QjI Qcc QDf QkC Qb0 QyW Qj0 QAC Qzr.
Import QHO QD7 Q2c Qtp Ql0 Qyg QAr QBk Qk7 QEs Qax QYp QNu.
Import Parameters SourceSemantics.
Import QbgQ Qfa Qb0 Qan QaJ Qap QS1 QFy Qaj Qgv Quu QQ QbS Qbk Qab Qai QJ Qah Q98 QTG QUV Qaa QN Qaq QkC QG Qad QdX QuA Qcr6 QAK Q1y Q7L Qee QBm Q6i QVS QaR QL9 QgB QHS Q1o QNu QBk Qyg.
Import SiteTracker.
Import Q4c Qdfe Qdfc Q6J Qag Qfm QhH Qjp Qb8 QRL QcqW QcI.
Import ListNotations.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbSl Qvu Qag QjO Qac QQ QY QT QN QaS Qeq QaVJ QaVI QbSm QEi QE5 Qau Qad Qae Qug QHO QyW Qn6 Qaw QMl Qdo8.
Import QaO6 Qakw Qaky QdLN QdP8 Qcw QlU QaWx QaWw QaWv QbSo QbNc QXg QcD Qah Qdfc Qdff QdnN QdnO Qdnz Qdo8 Qdzu Qdzv QbSh QcR Q3s QMl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh source_work.
 
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Local Abbreviation cacheb:=(Yi guestFn_cache_get_root).
Local Abbreviation rootb:=(Yi guestFn_ws_storage_root_of).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition decode_mark(p:prog 64):=match p with Dec a _ _(Dec b _ _ _)=>bool_decide(a=strlit "it")&&bool_decide(b=strlit "e")&&QdDj.mentions(strlit "memzero")p|_=>false end.
Definition Ymdr:list funname:=Eval vm_compute in Nat.iter 24 more_users[Ymdn].
Definition Ymds f:=negb(in_list Ymdr f).
Definition Ymdt:list funname:=Eval vm_compute in List.filter Ymds(List.map fst(functions guestAst)).
Definition three:=List.map strlit["cache_get_root";"ws_storage_root_of";"ws_get_account_optional"].
Example mark_closed:forallb(YaG decode_mark Ymds)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mark_scopes:decode_mark leaf_body=true/\excludes_site decode_mark(fun f=>in_list three f||Ymds f)replay=true/\
excludes_site decode_mark(fun f=>in_list[strlit "ws_storage_root_of"]f||Ymds f)cacheb=true/\
excludes_site decode_mark(fun f=>in_list[strlit "ws_get_account_optional"]f||Ymds f)rootb=true/\
excludes_site decode_mark(fun f=>in_list[Ymdn]f||Ymds f)YFF=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example decode_once:forallb(YaG(fun p=>Ypk p leaf_body)(Qug.in_list Ymdt))(functions guestAst)=true/\
forallb(excludes_site(fun p=>Ypk p leaf_body)(Qug.in_list Ymdt))(YOO leaf_body)=true/\forallb(Qug.in_list Ymdt)(ep_callees leaf_body)=true/\Ypk leaf_body leaf_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Itself.
Local Opaque leaf_body functions Ymdt Ypk excludes_site YaG ep_callees YOO.
Lemma Ymdu {F}(y u:state 64 F):code y=Yh ->reached leaf_body y leaf_body u ->u=y.
Proof.
intros C At;destruct decode_once as(O1&O2&O3&O4).
pose proof(Ywo Ymdt leaf_body y leaf_body u O1 O2 O3 C At O4)as X;exact(proj2 X).
Qed.
End Itself.
Theorem decoder_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start leaf_body u ->Y8 u.
Proof.
intros M B U P Site.
refine(YkO decode_mark start u leaf_body 0 _ _ eq_refl eq_refl _ _ _ M B U P(proj1 mark_scopes)Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma one_name x f:in_list[x]f=true ->f=x.
Proof. unfold in_list;cbn[existsb];rewrite Bool.orb_false_r;intro H;symmetry;exact(proj1(bool_decide_spec _)H). Qed.
Lemma table_body {F}(x:state 64 F)f args b ls rt ps b0 r0:code x=Yh ->FLOOKUP Yh f=Some(ps,(b0,r0)) ->QJ.entry_call x f args b ls rt ->b=b0.
Proof. intros C D(vs&_&L&_);rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
 
Lemma Ymdv F:@Y11 F(strlit "htab_has").
Proof.
assert(A0:@read_env F(fun _=>false))by(intros f H;discriminate H).
assert(A1:@Y11 F(strlit "memeq"))by(eapply Ya8i;[vm_compute;reflexivity|exact A0|vm_compute;reflexivity]).
assert(A2:@Y11 F(strlit "htab_find_leaf")).
{ intros vs p ls sh Lk x y r C E.
assert(D:exists ps r0,FLOOKUP Yh(strlit "htab_find_leaf")=Some(ps,(Yi guestFn_htab_find_leaf,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);unfold lookup_code in Lk;rewrite D in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- _ _|discriminate Lk].
pose proof(Qou.YyQ x y r C E)as Q;exact(f_equal Yy Q). }
refine(Ya8i(in_list[strlit "memeq";strlit "htab_find_leaf"])_ _ _ _ _ _ _);[vm_compute;reflexivity| |vm_compute;reflexivity].
intros f H;unfold in_list in H;cbn[existsb]in H;apply Bool.orb_true_iff in H as[H|H];[apply(proj1(bool_decide_spec _))in H;subst f;exact A1|].
rewrite Bool.orb_false_r in H;apply(proj1(bool_decide_spec _))in H;subst f;exact A2.
Qed.
 
Lemma Ymdw:List.forallb(fun k=>keeps_key k past_start replay)Yvt=true/\Yfc Yd4 YcVB YcVC YaV=false.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ymdx {F}p(s u:state 64 F)q:List.forallb(fun k=>keeps_key k past_start p)Yvt=true ->code s=Yh ->reached p s q u ->forall k,List.In k Yvt ->FLOOKUP(globals u)k=FLOOKUP(globals s)k.
Proof. intros Ok C At k I;exact(proj2(Yal k past_start(proj1(List.forallb_forall _ _)pins_closed k I)_ _ _ _ C(proj1(List.forallb_forall _ _)Ok k I)At)). Qed.
Theorem Ymdy input ctxt s0 k(en:S)ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start replay en ->Yba start ws ->Yb5 en Yc9 Yc8 YG/\w2n YG<=w2n ws/\
exists nib,FLOOKUP(globals en)YaH=Some(ValWord nib) /\w2n nib+64<=w2n ws.
Proof.
intros D start Re(Fr&_&_&nib&Nb&Nw).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Ydtu start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Ydtq e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&_&Prefix0&End0).
pose proof(Yn _ _ _ _ _ _ Block Beacon)as Rb.
assert(L:reached YaV b site caller)by exact(Yac _ _ _ _(ProofBatch0064.QamP.lreach_compose _ _ _ _ _ _(YCJ _ _ _ _ _ Prefix0)End0)).
pose proof(YbN _ _ _ _ _ _ _ _ _ L Here Enter)as Ren;rewrite<-Een in Ren.
destruct index_row_after_init_checks as(Closed&Init&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init(proj2 Ymdw)Rb)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Ymdx _ _ _ _(proj2 dispatch_pins)(YP _ _(proj1 M)_ _ Visit)(Yn _ _ _ _ _ _ From Ren))as Keys.
pose proof(YjCV start st M Base Visit)as(Ka&Kb&Kr).
split;[split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]]|split;[exact Fr|]].
exists nib;split;[rewrite Keys by(right;left;reflexivity);exact(eq_trans(Y3n input ctxt s0 k st D Visit)Nb)|exact Nw].
Qed.
Section Inside.
Variables start en:S.
Variables ws bs nib:word 64.
Variables lo hi:N.
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start 0.
Hypothesis P:YC QG.entry_call start 0.
Hypothesis Re:reached QG.entry_call start replay en.
Hypothesis Forest:YFJ en ws bs lo hi.
Hypothesis Low:hi<=w2n ws.
Hypothesis Room:w2n ws<=w2n bs.
Hypothesis Sponge:Yb5 en Yc9 Yc8 YG.
Hypothesis Older:w2n YG<=w2n ws.
Hypothesis Nib:FLOOKUP(globals en)YaH=Some(ValWord nib).
Hypothesis NibLow:w2n nib+64<=w2n ws.
Definition intact(t:S):Prop:=YaJ(w2n bs)(globals t) /\(forall k,List.In k Yvt ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) /\
forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory en a.
Lemma Ymdz(s t:S):Yy t=Yy s ->intact s ->intact t.
Proof.
intros E(A&B&C);pose proof(f_equal fst E:memory t=memory s)as Em;pose proof(f_equal snd E:globals t=globals s)as Eg.
unfold intact;rewrite Em,Eg;auto.
Qed.
Lemma Ymea(t:S):mapped t ->intact t ->YgI2 t lo hi.
Proof.
intros Mt(A&Keys&Keep);pose proof A as(hp&Hp&Grow&Lim).
refine(YgIA t hp ws nib lo hi Mt Hp Lim _(Forest t A(Keys(strlit "ws")(or_introl eq_refl))Keep)Older _ NibLow).
- destruct Sponge as(Ka&Kb&Kr);split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]].
- exact(eq_trans(Keys YaH(or_intror(or_introl eq_refl)))Nib).
Qed.
Lemma Ymeb(e u:S):reached replay en YFF e ->intact e ->reached YFF e leaf_body u ->Yljb u.
Proof.
intros Ae I At;pose proof(Yn _ _ _ _ _ _ Re Ae)as Se;pose proof(path_mapped _ _ _ _ M Se)as Me.
destruct mark_scopes as(Mk&_&_&_&Ok).
destruct(Yn1 decode_mark(in_list[Ymdn])Ymds mark_closed YFF e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ L))as Mx.
pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)decode_table En)as ->.
pose proof(Ymdu(set_locals ls(dec_clock x))u(proj1 Mx)In)as ->.
refine(Ymdq e e c x args leaf_body ls rt lo hi(w2n bs)Me(Ymea e Me I)(proj1 I)_ L Here En _);[lia|].
exact(decoder_arenas start _ M Base U P(Yn _ _ _ _ _ _ Se At)).
Qed.
Lemma Ymec(e u:S):reached replay en rootb e ->intact e ->reached rootb e leaf_body u ->Yljb u.
Proof.
intros Ae I At;pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Re Ae))as Me.
destruct mark_scopes as(Mk&_&_&Ok&_).
destruct(Yn1 decode_mark(in_list[strlit "ws_get_account_optional"])Ymds mark_closed rootb e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ L))as Mx.
assert(D:exists ps r0,FLOOKUP Yh(strlit "ws_get_account_optional")=Some(ps,(YFF,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)as ->.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Ae(Yac _ _ _ _ L))Here En)as Ao.
assert(X:x=e).
{ assert(Sh:exists ds sh ar tl,rootb=DecCall ds sh(strlit "ws_get_account_optional")ar tl/\QdDj.mentions(strlit "ws_get_account_optional")tl=false)by(do 4 eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(ds&sh&ar&tl&Sh&No);rewrite Sh in L.
destruct(Yl0 _ _ _ _ _ _ _ _ L)as[(_&E)|(b1&l1&r1&v1&z1&_&_&_&Rest)];[exact E|exfalso].
rewrite(QdDj.Yk3C _ _ _ _ _ _ Rest Here)in No;discriminate No. }
subst x;exact(Ymeb _ u Ao(Ymdz e _ eq_refl I)In).
Qed.
Lemma Ymed(e u:S):reached replay en cacheb e ->intact e ->reached cacheb e leaf_body u ->Yljb u.
Proof.
intros Ae I At;pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Re Ae))as Me.
destruct mark_scopes as(Mk&_&Ok&_&_).
destruct(Yn1 decode_mark(in_list[strlit "ws_storage_root_of"])Ymds mark_closed cacheb e _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
apply one_name in N0;subst f.
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ L))as Mx.
assert(D:exists ps r0,FLOOKUP Yh(strlit "ws_storage_root_of")=Some(ps,(rootb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);pose proof(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)as ->.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Ae(Yac _ _ _ _ L))Here En)as Ao.
assert(X:Yy x=Yy e).
{ assert(Sh:exists d1 s1 a1 g d2 s2 a2 tl,cacheb=DecCall d1 s1(strlit "htab_has")a1(Seq g(DecCall d2 s2(strlit "ws_storage_root_of")a2 tl)) /\YlJ(fun _=>false)g=true/\
QdDj.mentions(strlit "ws_storage_root_of")g=false/\QdDj.mentions(strlit "ws_storage_root_of")tl=false)by(do 8 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]).
destruct Sh as(d1&s1&a1&g&d2&s2&a2&tl&Sh&Rg&N1&N2);rewrite Sh in L.
destruct(Yl0 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b1&l1&r1&v1&z&Enter&Run&_&Rest)];[destruct Here as(Bad&_);discriminate Bad|].
assert(Kz:Yy z=Yy e).
{ destruct Enter as(vs&_&Lk&_);rewrite(proj1 Me)in Lk;exact(Ymdv _ vs b1 l1 r1 Lk(set_locals l1(dec_clock e))z _(proj1 Me)Run). }
destruct(QdDj.YK2 _ _ _ _ _ _ _ Rest Here N1)as(t&Guard&Rest1).
pose proof(YQ _ _ _ _ Run Me)as Mz.
assert(Kt:Yy t=Yy z).
{ refine(Yf7(fun _=>false)_ g Rg(set_var d1 v1(set_locals(locals e)z))t _(proj1 Mz)Guard);intros f H;discriminate H. }
destruct(Yl0 _ _ _ _ _ _ _ _ Rest1)as[(_& ->)|(b2&l2&r2&v2&z2&_&_&_&Rest2)];[congruence|exfalso].
rewrite(QdDj.Yk3C _ _ _ _ _ _ Rest2 Here)in N2;discriminate N2. }
exact(Ymec _ u Ao(Ymdz e _ X I)In).
Qed.
Variable upper:word 64.
Variable floor:N.
Hypothesis Floor:floor<=w2n ws.
Hypothesis Above:w2n bs+80<=w2n upper.
Hypothesis Quiet:YkoL en upper floor.
Theorem Ymee(u:S):reached replay en leaf_body u ->Yljb u.
Proof.
intros At;pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct mark_scopes as(Mk&Ok&_).
destruct(Yn1 decode_mark(in_list three)Ymds mark_closed replay en _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&N0&L&Here&En&In).
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ L))as Mx.
assert(Out:in_list three f=true ->c<>replay/\c<>YDN).
{ intro T;assert(H1:exists d1 s1 g1 a1 t1,replay=DecCall d1 s1 g1 a1 t1/\in_list three g1=false)by(do 5 eexists;split;[reflexivity|vm_compute;reflexivity]).
assert(H2:exists d1 s1 g1 a1 t1,YDN=DecCall d1 s1 g1 a1 t1/\in_list three g1=false)by(do 5 eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct H1 as(d1&s1&g1&a1&t1&H1&F1),H2 as(d2&s2&g2&a2&t2&H2&F2).
split;intros ->;[rewrite H1 in Here|rewrite H2 in Here];destruct Here as(Bad&_);congruence. }
destruct(Out N0)as(Q1&Q2).
assert(I:intact(set_locals ls(dec_clock x))).
{ destruct(Quiet c x Q1 Q2 L)as((hx&Hx&Gx&Lx) &Keep).
apply(Ymdz x);[reflexivity|].
split;[exists hx;split;[exact Hx|lia]|split].
- exact(Ymdx _ _ _ _(proj1 Ymdw)(proj1 Me)(Yac _ _ _ _ L)).
- intros a A B;apply Keep;lia. }
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here En)as Ae.
assert(Find:forall g d r0 ps,f=g ->FLOOKUP Yh g=Some(ps,(d,r0)) ->b=d)by(intros g d r0 ps ->D;exact(table_body x _ _ _ _ _ _ _ _(proj1 Mx)D En)).
unfold in_list,three in N0;cbn[existsb List.map]in N0.
apply Bool.orb_true_iff in N0 as[N0|N0];[|apply Bool.orb_true_iff in N0 as[N0|N0];[|rewrite Bool.orb_false_r in N0]];apply(proj1(bool_decide_spec _))in N0;symmetry in N0.
- assert(D:exists ps r0,FLOOKUP Yh(strlit "cache_get_root")=Some(ps,(cacheb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(Ymed _ u Ae I In).
- assert(D:exists ps r0,FLOOKUP Yh(strlit "ws_storage_root_of")=Some(ps,(rootb,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(Ymec _ u Ae I In).
- assert(D:exists ps r0,FLOOKUP Yh(strlit "ws_get_account_optional")=Some(ps,(YFF,r0)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps&r0&D);rewrite(Find _ _ _ _ N0 D)in Ae,In;exact(Ymeb _ u Ae I In).
Qed.
End Inside.
 
Theorem Ymef:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall en u,reached QG.entry_call start replay en ->reached replay en leaf_body u ->Yljb u).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Ymdl))).
intros input ctxt s0 k(D& (M&Sites&_) &Entry)start en u Re At.
pose proof(Yae _ _ _ D)as Base.
destruct(YgD start M Base(YgE _(proj1 M)Sites))as(U&P).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Alive:1<=clock en).
{ destruct mark_scopes as(Mk&Ok&_).
destruct(Yn1 decode_mark(in_list three)Ymds mark_closed replay en _ u(proj1 Me)Ok At Mk)as(f&c&x&args&b&ls&rt&_&L&_& (vs&_&_&T) &_).
pose proof(YaE _ _ _ _(Yac _ _ _ _ L));lia. }
destruct(Entry en Re Alive)as(ws&bs&upper&hi0&Placed&Ws&Bs&Works&Hi0&Above&_&Backed&Quiet).
destruct(Ymdy input ctxt s0 k en ws D Re Works)as(Sponge&Older&nib&Nib&NibLow).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&child&_&_&_&Cell&Extent&Fr&Sep&Live&InputEnd).
pose proof(Ycpi en ws bs bound kinds live child lo hi Bs Backed Ws Cell Extent Fr Sep Live InputEnd)as(_&_&Pro&_).
exact(Ymee start en ws bs nib lo hi M Base U P Re Pro InputEnd ltac:(lia)Sponge Older Nib NibLow upper hi0 Hi0 Above Quiet u At).
Qed.
End Qdzw.
Module Qdzx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QcL Qch Qpu Qo4 QlE Qis Qit Qcb QuC QyI Qtc QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QEO QCa QCf Q8f Q3S QEU QaE Qat Qah Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h Qcf Qao Qbj QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qax Qmw QGR QTk QGG QP8 Qb1 Qar Qez Qbm Qaw QZA Qc5 QHT Qdg QbE Qmn Qkr QVy QgO QjL Qc8 QL5 QgM QdR QV3 Qjw Qgg Qc6 Qdn Qjm QZ QWd Qda QiT QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qn7 QT QU Qca Qan QuR Qmr Qq2 Qai Qc2 QvP QeT QdQ QjR Qae Qay QtJ QNy Qlo QaH Qa3 Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qck Qac QbN Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S QJM QgV QE2 Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qd3T Qcnq QdKy QdL2 QdL1 QdL6 Qvv Qb90 Qo0 QCD QXo Q7I QlZ QdLw QdM2 QdLy QdYZ QdYa QdYe Qyz QyD.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy QdU5 Qfg Qqk QdLz.
Import QdUf QdYY QdYf QdYg.
Import words alignment.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8.
Import QaO QRN QZ QV0 QbR Qat QaE Q5N QT Qsw.
Import option.
Import Qak QN QT.
Import Q1F Qdj QQ Qat QaE QcB QbM QcL QbR FrameIterationWork Qmf Qaa QJ Qbp QeP QaB Qc5 Qa4 Qam Qbf.
Import Qa5k Qa5l QdJz QaN QcX QU Qtb Qh0 Qg5 QRN QdP Qsw Qx8 QdK0 Qgt QjJ QGI QnX Qlq Qwl QwK QdJl Qva QrK Qwp QWm QpX Qq4 Qek Qel Qke QJN QpJ Qfg QeO QFS QcS QyA QdM3 QlZ QVp QTs QSz.
Import QxQ Qqk QdUe QH9 QGg QdYY QdUf QdM0 QdM1 QjJ Qlq QdJl QeO Qtb Qad QbI QTs QSz QyL QTN.
Import List.
Import QcB QdYZ QdYa QdYh QdYn Qdld Qdlf Qdlg QdYi QdYf QdYY QdYq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf Qa4 QeD QaN Qdg Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbj QcA QaM Qdp QbW Qq9 Qmr Qca QvV QD3 Qon QeC Qax Qmw QGR QTk QGG QiB QP8 Qb1 Qar Qez QeD QjF Qbm Qaw QZA Qc5 QaB QaV QHT QnD Qc2 Qa4 QaN Qdg Qam QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 Q7k Q1V QCb QXd.
Import finite_map alist.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qlo QaH Qa3 Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qac Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S Qd3T QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QMV QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qdt Qj6 Qai Qcb Qck QbN QCa Q3S QdK5 QdK8 QdK9 QdKA.
Import Basic Ast HostMemory.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S QdKB.
Import panSem.
Import panProps.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy QdLz QdM1 Qck QbN QdM2.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Import Qac QCf Qam Qaf QdM5 QdMG QU0 QdM4 QdM6 QdM7 QdLz Qqk QdKC QdKB QdK9 QdK8 QdK5 QdKA QyV QCa Qel Qek Qim Qe4 QdMH QdU7 QdLy QdUf QH9 QKa QGg QdV8 QdYf QdYY QdYg QdU8 QdYr QdYi QdYs QdYu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
 
Import QdYv.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some YlHe else if bool_decide(f=strlit "add_storage_write")then Some add_fee
else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=YlHe) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=110000000000000.
Lemma short_changes:forallb(fun p=>match row_quote p with Some n=>n<=?lean_extra|None=>false end)(List.tl YCK)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma changing_settled {F} root(start:state 64 F)q n b:List.In q YCK ->row_quote q=Some n ->Yb3 witness_rate root start q n ->floor_ok q=true ->
(forall s,reached root start q s ->calm s q b) ->settled root start witness_rate lean_extra q b.
Proof.
intros In Price P Fl Q.
pose proof(proj1(List.forallb_forall _ _)YlHk q In)as Y;cbv beta in Y;rewrite Price in Y;apply N.leb_le in Y.
destruct In as[Eq|Other].
2:{ pose proof(proj1(List.forallb_forall _ _)short_changes q Other)as Z;cbv beta in Z;rewrite Price in Z;apply N.leb_le in Z.
exact(YlHB root start witness_rate lean_extra q n b P Fl Z Q). }
subst q;intros s t r k Re M H E S W.
destruct(YgT _ s t r Fl M H E(Y4p r S))as(Rt&Ht);split;[|exact Ht].
destruct(YlHq s t r M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X&_);unfold owed in X;rewrite(Y4p r S)in X.
assert(lean_extra*(room t+32)<=lean_extra*room s)by(apply N.mul_le_mono_l;lia).
assert(YlHj<=lean_extra*32)by(vm_compute;discriminate).
rewrite !N.mul_add_distr_r in*;lia.
Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yit with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yit with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YsM sharp_rows YgN paid_quote YaW YvY full_rate Y0G changed squote cquote Yit.
Theorem system_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbJ z ->settled YbJ z witness_rate lean_extra Yit lean_price).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _ YlHm(Yav _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:YbU QG.entry_call(set_clock k s0)YWp).
{ intros ps p sh E;change(fst YWp)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit "decode_witness_to_mpt"))=Some Qni.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YlHE YbJ z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yit _ Q).
- intros p n Qp;exact(Ylh _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(Ylh _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YCK ->floor_ok q=true ->(forall y,reached YbJ z q y ->calm y q b) ->settled YbJ z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlHk q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled YbJ z q n b In Qq(Ylh _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yi guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_idx_start_storage)YCK)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yi guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_add_storage_write)YCK)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yi guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_remove_storage_write)YCK)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.
Print lean_price.
End Qdzx.
Module Qdzy.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QcL Qch Qpu Qo4 QlE Qis Qit Qcb QuC QyI Qtc QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QEO QCa QCf Q8f Q3S QEU QaE Qat Qah Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h Qcf Qao Qbj QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qax Qmw QGR QTk QGG QP8 Qb1 Qar Qez Qbm Qaw QZA Qc5 QHT Qdg QbE Qmn Qkr QVy QgO QjL Qc8 QL5 QgM QdR QV3 Qjw Qgg Qc6 Qdn Qjm QZ QWd Qda QiT QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qn7 QT QU Qca Qan QuR Qmr Qq2 Qai Qc2 QvP QeT QdQ QjR Qae Qay QtJ QNy Qlo QaH Qa3 Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qck Qac QbN Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S QJM QgV QE2 Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qd3T Qcnq QdKy QdL2 QdL1 QdL6 Qvv Qb90 Qo0 QCD QXo Q7I QlZ QdLw QdM2 QdLy QdYZ QdYa QdYe Qyz QyD.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy Qdll Qfg Qqk QdLz.
Import QdUf QdYY QdYf QdYg.
Import words alignment.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8.
Import QaO QRN QZ QV0 QbR Qat QaE Q5N QT Qsw.
Import option.
Import Qak QN QT.
Import Q1F Qdj QQ Qat QaE QcB QbM QcL QbR FrameIterationWork Qmf Qaa QJ Qbp QeP QaB Qc5 Qa4 Qam Qbf.
Import Qa5k Qa5l QdJz QaN QcX QU Qtb Qh0 Qg5 QRN QdP Qsw Qx8 QdK0 Qgt QjJ QGI QnX Qlq Qwl QwK QdJl Qva QrK Qwp QWm QpX Qq4 Qek Qel Qke QJN QpJ Qfg QeO QFS QcS QyA QdM3 QlZ QVp QTs QSz.
Import QxQ Qqk QdUe QH9 QGg QdYY QdUf QdM0 QdM1 QjJ Qlq QdJl QeO Qtb Qad QbI QTs QSz QyL QTN.
Import List.
Import QcB QdYZ QdYa QdYh QdYn Qdln Qdlp Qdlq QdYi QdYf QdYY QdYq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Import QdYs Qdzx QdgA QdaA QdgB Qdm2 Qdm3 Qip QdmB.
Local Opaque row_quote YlVn YsM sharp_rows YgN paid_quote YaW YvY full_rate Y0G changed squote cquote Yit.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem Ymeg:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yai sys ->reached Yai sys YbJ z ->settled YbJ z witness_rate lean_extra Yit lean_price).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _(YlH1 YcZ Yfy)(Yav _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:YbU QG.entry_call(set_clock k s0)YWp).
{ intros ps p sh E;change(fst YWp)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit "decode_witness_to_mpt"))=Some Qni.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YlHE YbJ z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yit _ Q).
- intros p n Qp;exact(Ylh _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(Ylh _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>Ylh _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n L Fl Qf=>Ylh _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf))as InnerRows.
pose proof(Ylh _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yi guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_idx_start_storage)YCK)by(left;reflexivity).
refine(Qdm9.Ylfb YbJ z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yi guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_add_storage_write)YCK)by(right;left;reflexivity).
refine(QdmA.Ylff YbJ z witness_rate lean_extra _(N.le_refl _) (fun y Ry=>YlfB y(Entries sys z Root At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yi guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_remove_storage_write)YCK)by(right;right;left;reflexivity).
refine(QdmA.Ylfi YbJ z witness_rate lean_extra _(N.le_refl _)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
End Qdzy.
Module Qdzz.
Import NArith Lia.
Import Qek Qel Qe4 Qim Qdlv.
Open Scope N_scope.
 
Lemma Ymeh:QdmB.lean_price<=scan_limit.
Proof. apply N.le_refl. Qed.
Theorem Ymei:Ylf2.
Proof.
refine(YbT _ _ _(Qdzy.Ymeg YcZ Yfy)).
intros input ctxt s0 k Normal sys z Root At x y r w Rx Mx Hx E Nm W.
destruct(Normal sys z Root At x y r w Rx Mx Hx E Nm W)as[H Hy].
split;[|exact Hy].
eapply N.le_trans;[exact H|apply N.add_le_mono_r;exact Ymeh].
Qed.
End Qdzz.
Module IRAvocetPhase.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmX Qek Qel Qdzs.
Open Scope N_scope.
Lemma late:QdoE.Yljw.
Proof.
refine(YbT _ _ _ Qdzw.Ymef).
intros input ctxt s0 k H _ en u Re At;exact(H en u Re At).
Qed.
Definition Ymej:N:=74298936304933847795383.
Theorem phase_literal_certificate:Certificate(YV2 baselineSubmission Ymej) (finite Ymej).
Proof. exact(lowered_literal_certificate late Qdzz.Ymei). Qed.
End IRAvocetPhase.
