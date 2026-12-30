From Candidate Require Import ProofBatch0126 ProofBatch0091 ProofBatch0146 ProofBatch0090 ProofBatch0054 ProofBatch0000 ProofBatch0083 ProofBatch0022 ProofBatch0057 ProofBatch0009 ProofBatch0066 ProofBatch0004 ProofBatch0036 ProofBatch0014 ProofBatch0024 ProofBatch0059 ProofBatch0027 ProofBatch0005 ProofBatch0045 ProofBatch0015 ProofBatch0046 ProofBatch0012 ProofBatch0082 ProofBatch0072 ProofBatch0042 ProofBatch0018 ProofBatch0028 ProofBatch0063 ProofBatch0081 ProofBatch0088 ProofBatch0026 ProofBatch0084 ProofBatch0056 ProofBatch0023 ProofBatch0006 ProofBatch0089 ProofBatch0030 ProofBatch0037 ProofBatch0044 ProofBatch0001 ProofBatch0080 ProofBatch0035 ProofBatch0055 ProofBatch0062 ProofBatch0047 ProofBatch0043 ProofBatch0016 ProofBatch0064 ProofBatch0058 ProofBatch0003 ProofBatch0134 ProofBatch0119 ProofBatch0020 ProofBatch0132 ProofBatch0092 ProofBatch0117 ProofBatch0116 ProofBatch0118 ProofBatch0131 ProofBatch0123 ProofBatch0122 ProofBatch0095 ProofBatch0138 ProofBatch0087 ProofBatch0128 ProofBatch0141 ProofBatch0007 ProofBatch0019 ProofBatch0013 ProofBatch0011 ProofBatch0067 ProofBatch0061 ProofBatch0041 ProofBatch0008 ProofBatch0073 ProofBatch0033 ProofBatch0040 ProofBatch0025 ProofBatch0017 ProofBatch0021 ProofBatch0010 ProofBatch0078 ProofBatch0038 ProofBatch0112 ProofBatch0049 ProofBatch0077 ProofBatch0094 ProofBatch0106 ProofBatch0121 ProofBatch0105 ProofBatch0093 ProofBatch0051 ProofBatch0065 ProofBatch0052 ProofBatch0120 ProofBatch0086 ProofBatch0034 ProofBatch0103 ProofBatch0127 ProofBatch0124 ProofBatch0076 ProofBatch0053 ProofBatch0099 ProofBatch0029 ProofBatch0031 ProofBatch0032 ProofBatch0074 ProofBatch0060 ProofBatch0100 ProofBatch0101 ProofBatch0097 ProofBatch0085 ProofBatch0130 ProofBatch0129 ProofBatch0098 ProofBatch0071 ProofBatch0039 ProofBatch0068 ProofBatch0069 ProofBatch0070 ProofBatch0050 ProofBatch0075 ProofBatch0114 ProofBatch0125 ProofBatch0135 ProofBatch0133 ProofBatch0144 ProofBatch0136 ProofBatch0143 ProofBatch0145 ProofBatch0096 ProofBatch0102 ProofBatch0104 ProofBatch0111 ProofBatch0079 ProofBatch0137 ProofBatch0140 ProofBatch0107 ProofBatch0108 ProofBatch0110.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require List Relations ZArith Lia.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.

Module QbUP.
Import QaXb QvS.
Import QmW QaY9 Qa7i QbgP QaMs Qa8U Qbct.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.



Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo Qe6 Qfm Qfg.
Import Qa0j QaVu.

Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.

Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import QaR3 QaVu Q3w Qnb Qsm QAd.


Import QAr Q2O.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qbg2 Qk1 Q7Y Qcx QNB QbZ3.
Import Q0j Qec QX6.
Import QcmZ QbIc QaN.
End QbUP.

Module QYo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QdO.
Import QKc QUS QzF Q9w QTx Qh8 Qdi.
Import QuS Qep QcE QeL Qbr Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.

Import Qpu Qgb Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qa8 Qbl Qat QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi QbA QcK Qgn Qaj QgB QiX QnL.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qbf Qbg QtZ QAM QBJ QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.

Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import Qc6 Qai Qao Qaw Qcy.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QBw QMz QbQ.
Import QUc QsD QaN.
Import QdA QTM QbE.

Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb3 Qay Qb6 QJ Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.

Import Qeo QZg Qk7 Qku QK7 Qn1 Qxx QbS QcY Qaj Qau Qgw QBw QbZ QaN Qji.
Import QaeM QVa.
Import QUc.
Import Qqu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YaJ8 {F}(start:state 64 F):=
forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->Yal Yap x=true ->
lower+1<=clock x ->YbL start x.

Theorem YhGV input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaEJ start ->
(forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y15 head) ->
(forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
forall head ev,reached QG.entry_call start driver head ->lower+1<=clock head ->YD head ev ->Yab head ev) ->
(forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Ycgc start(lower+1)) ->
YLa start /\YaJ8 start.
Proof.
intros D start Roots Place BufSeed Steps.
assert(All:forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
forall head x,reached QG.entry_call start driver head ->driver_prefix head x ->Yal Yap x=true ->
lower+1<=clock x ->YbUe start x).
{ intros lower U P head x At Past On Time.
pose proof(YaH _ _ _ _(Ycf head x Past))as Cl.
refine(Yecb start head(lower+1)_ _ x Past On Time).
- destruct(Roots(lower+1)U P head ltac:(lia)At)as(n & Credit).
pose proof(YaRO head n Credit)as Root.
apply YbnP,(Yc9K start(Qcy.YcY head)Root(YbTM input ctxt s0 k lower head D U P At ltac:(lia)Root(Place lower U P head At ltac:(lia)))).
intros ev Ev;exact(BufSeed lower U P head ev At ltac:(lia)Ev:Yab head ev).
- intros x0 y Past0 On0 Run Next Cut(Bh & _).
destruct(YaQ YI YU(dec_clock x0))as(j & W).
exact(YbnP start y(Steps lower U P head x0 y j At Past0 On0 Run Next Cut Bh W)). }
split.
- intros lower U P head x At Past On Time;exact(YhHi start x(All lower U P head x At Past On Time)).
- intros lower U P head x At Past On Time;exact(proj1(All lower U P head x At Past On Time)).
Qed.
End QYo.

Module Qbqf.
Import Base.
Import panSem panProps.
Import HostMemory.
Import QG Q5I Qai Qku QcB.

Open Scope N_scope.

 
Definition YbjL(start:state 64 HostMemory.HostMemory):=
forall extra,let s:=set_clock(clock start+extra)start in
YLa s /\Ygw s /\
YC QG.entry_call s 0 /\YB QG.entry_call s 0.

Theorem YkHG(s0:state 64 HostMemory.HostMemory)k r t out:
evaluate(QG.entry_call,set_clock k s0)=(r,t) ->YWV r out ->
(forall j u,evaluate(QG.entry_call,set_clock j s0)=(r,u) ->
let s:=set_clock j s0 in YLa s /\Ygw s /\
YC QG.entry_call s 0 /\YB QG.entry_call s 0) ->
YbjL(set_clock k s0).
Proof.
intros Run Good Every extra.
pose proof(evaluate_add_clock_eq _ _ _ _ extra
(conj Run(Yc97 r out Good)))as Lift.
exact(Every(k+extra) (set_clock(clock t+extra)t)Lift).
Qed.
End Qbqf.

Module Q0Y.
Import Base.
Import panSem panProps.
Import HostMemory.
Import QG Q5I Qai Qku QcB Qbqf.

Open Scope N_scope.

 
Definition YaDD(history:state 64 HostMemory.HostMemory -> Prop)
(start:state 64 HostMemory.HostMemory):=
forall extra,let s:=set_clock(clock start+extra)start in
history s /\YLa s /\Ygw s /\
YC QG.entry_call s 0 /\YB QG.entry_call s 0.

Theorem YkHb(history:state 64 HostMemory.HostMemory -> Prop)
(s0:state 64 HostMemory.HostMemory)k r t out:
evaluate(QG.entry_call,set_clock k s0)=(r,t) ->YWV r out ->
(forall j u,evaluate(QG.entry_call,set_clock j s0)=(r,u) ->history(set_clock j s0)) ->
YbjL(set_clock k s0) ->YaDD history(set_clock k s0).
Proof.
intros Run Good Descend Pairs extra. split;[|exact(Pairs extra)].
pose proof(evaluate_add_clock_eq _ _ _ _ extra
(conj Run(Yc97 r out Good)))as Lift.
exact(Descend(k+extra) (set_clock(clock t+extra)t)Lift).
Qed.

Lemma YcyO(history:state 64 HostMemory.HostMemory -> Prop)
(s0:state 64 HostMemory.HostMemory)k extra cut:
YaDD history(set_clock k s0) ->
let s:=set_clock(k+extra)s0 in
history s /\YLa s /\Ygw s /\
YC QG.entry_call s cut /\YB QG.entry_call s cut.
Proof.
intros Access s.
destruct(Access extra)as(H & B & L & U & P).
refine(conj H(conj B(conj L(conj _ _)))).
- intros p st f args body ls sh Full R Call Entry Cut A.
exact(U p st f args body ls sh Full R Call Entry(N.le_0_l _)A).
- intros tag st scratch frame R Cut X Y.
exact(P tag st scratch frame R(N.le_0_l _)X Y).
Qed.
End Q0Y.

Module QdaK.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qp2 Qji QcY Qa5 QbE QKR.
Import Qk7 QM3 QlO Qpf Qcf QcL Qaw Qu9 Qmc Qdd Qc6 QAf QhJ QKw QhG QhL QdX Qam QZ Qak QQ QbF Qbq QQ8 Qab QbB QaF QaJ.
Import QZg Qeo QjQ QbQ Qapq Qet Qah8 QMG Qdz QbZ Qao Qns QcbG QdC ProtectedGlobal Qa2 QaZ Qay QaH QdH.
Import lemmas.
Import QBa QbV QvX.
Import Qeq Qrd QwK QY QN QT Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qap QaF.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.
Import QbA Qa7V Qa3Y QaK QaUY Qbtx.
Import QLP QdH Qay QaH Qb1 Qm3 QhH QaV Qs9 Qag QeG Qav QKw QdW QcW QbZ.
Import QmS Qv5 Qd1 Qbr Qbe Qcv QaN Qao Qbv QiU.
Import QZg Qeo QjQ QbQ QmT Q41 QjD Qel.
Import QapF Qtz Qga Qet.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QyR QaGC.
Theorem YkNc input ctxt s0 k lower x ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yczm start lower ->
reached QG.entry_call start Ycq x ->YD x ev ->lower<=clock x ->
YaGU x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YccK start x(proj1 M)Xt)as(post & z & T & Ready & Store & Eq & w & Snap).
destruct(Yauc start post(proj1 M)Ready)as(open & s & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeAQ input ctxt s0 k lower s D U P Site ltac:(lia))
as(child & rec & Fr & Lo & Gap & ((Ev & R & Empty & Stack) & _) & Buf0).
assert(Buf:YaGU s child)by exact Buf0.
pose proof(YOm s post(YN _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybi _ _ _ _ Store)as(_ & G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold YD in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as <-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbE _ _ _ _ _ _(Ydy z _ rec 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_ & _ & Keep).
assert(Bpost:YaGU post child).
{ destruct(YaQ YI preparation s)as(j & W).
destruct(YCh s post j(YN _ _(proj1 M)_ _ Site)Run W)
as[(Same & _)|(en & last & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
- exact(YcPf s post child Same Buf).
- apply(YcPf last post child End).
apply(Yequ en last child).
+ intros i I;apply(Ye1f input ctxt s0 k lower YdkO(fun ev a H=>or_intror H)
D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
* pose proof(Ya4 _ _ _ _ _ _ _ _ Inside Run Body);lia.
* exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+ exact(YcPf s en child Same Buf). }
apply(Yequ z x child);[ |exact(YcPf post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi.
unfold Ymm in I;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdaK.

Module Qcyi.
Import QaY9 Qa7i QbgP.

Import Qux Qah Qcr Qeh Qel Qk7 Qce QZ QmT QaE QbQ Qph Qtu QjD QtT QbK QaV QbZ QaQ QlO QaH Qbq QhN QrU Qe6 Qtz QeG QoE QiU Qn1 Qaa Qay Qet QsB QmS QhH QtK Qam Qav.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QjQ QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import extra.
Import Qac QO6 Q3B Qbg.
Import Qfg QcY QrV Qeo QjQ Qxx QkO.
Import QYb Q2O QZ QWv QMC QMk Qc5 Qbv QbU Qaa QrW QpM QAV Qah Qce QJh QaE Qa7 Qau.
Import Qdd.
Import Qph.
Import Qe6 QXt QtK.
Import ffi.
Import lemmas.
Import QBa QvX.
Import Qrd QwK Qak Qca QaC.
Import QH6 Qun QfD.
Import QcW Qs4 QcZ.
Import Qa7 QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QiV.
Import ProtectedGlobal Qdu QHd QGL.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF.
Import QJ5 QAA QwQ QdW QeO Qag.
Import Qs9 Qq1.
Import Qcl Qav Qeh Qbl Qaf.
Import Qaj Qam.
Import Qah.
Import QhY QWu Qayg Qajm QbD Qeq.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft.
Import Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qaa.
Import QKw QvR QboG Qwj QKQ Qdb QLB QbH.
Import QAf Qdy QdH QbB Qa8J QbuL Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Import Qbj6.
Import QeG QhH Qbt QA3.
Import QQ8 QbtG QdC QcB Qai Qbxv Qau.
Import Qa8 QbLg Qjw QNW Q4C.
Import QbLh QoE QiH QbLi.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import Qku QMG QlO Qmh QWo QCC QcW.
Import Qaos QML Qgg QaN.
Import QeG QBe Qwn Qdr Qks QaX Qaw.
Import QaoB Qn1 Qbe Qcv QiU.
Import QbZ.
Import Qa3.
Import Q41 QZ4 QXv Qv5 Qko Qao QkG.
Import Qcw QaF QaW Qay.
Import QDE QatA QaPf QY QT Qah Qa2 QeO Qel QfF Qce Qj7 QbF Qap Qf7 Qak QaE QaNn QbK QaV Qbr QQ QqM Qab QhN QaVe Q8t QdW Q07 QVj Q06 QkT Qaf QJ Qbv Qac Qag Qd1 Qaa QN QG Qaer QmS QwQ QhH Qad Qam.
Import Qb33 Qbgr QbpQ QZ QgS Qbh.
Import Qo6.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7H Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc Qce Qah Qap QG Qaa Qh7.
Import QQs QaVe Qbt1 Qbzl QbGr QbJK QbXC.
Import Qbgr QbpQ Qca6 Qca7 Qca8 Qca9 Qcba.
Import QhN Qnp QaL QtL Qbv Qyb Qbe Qcv Qag Ql1 SiteEm Qbr QaV QJ Qaf QN QT Qcr Qao.
Import Qcbb QbP5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbZP QAr.
Local Opaque evaluate Yi guestAst.
Theorem YgKM input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
setter_tables_from start(cut+1) ->Y3j start cut ->
Yig start cut ->
YkGy start cut.
Proof.
intros D start U P Setters Auth Sites x en fin r ev rec gas At Time Site Frame Geo Credit _ _ End Run TimeFin _.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YaQp input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Record & Floor).
pose proof Credit as((Evx & Curx & _) & Bound).
pose proof(proj1 Root)as E1;pose proof(proj1(proj2 Root))as E2.
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
pose proof Record as(FLo & Room & _);change scratchEnd with 2965299200 in Room;change(scratchStart<=w2n ev)in FLo.
assert(Re:Ypc en ev rec)by(change(Ypc(Yl en)ev rec);rewrite Frame;exact Root).
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Me:memory en=memory x)by exact(f_equal(@memory _ _)Frame).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16)by(apply Yq;lia).
assert(Slots:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i[->| ->];apply Yq;lia).
assert(Flow:Yaf r)by exact End.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
assert(Both:Ypc fin ev rec /\spendable fin ev<=spendable en ev).
{ destruct(classic(YiL en msg))as[Quiet|Busy].
- split;[|exact(YgJX input ctxt s0 k en ev msg r fin D Site(proj1 Re)Record Ptr Quiet Run Flow)].
destruct(Yb7a en fin r Ce Run)as[Ev Cur].
destruct Re as(E & C & T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold Yj;rewrite(YdAR input ctxt s0 k en ev msg(rec+n2w 16)%w r fin
D Site E Record ltac:(lia)ltac:(left;lia)Ptr Quiet Run End);exact T.
- destruct(YbMl input ctxt s0 k x cut D U P Setters Auth Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(FreshEn:YgE en ev(rec+n2w 16)%w).
{ apply(YtZ x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
assert(Scopes:forall w,scratchStart<=w2n w ->YdS(w2n w)(globals en) ->Yw2 en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Record Floor Gap Run End TimeFin Ptr Busy). }
split.
+ exact(YeTP input ctxt s0 k cut x en r fin ev rec D U P FreshEn Time At Site Frame Root Record Floor Gap Run End TimeFin
Scopes(YZQ(rec+n2w 16)%w ltac:(lia))).
+ destruct(Ybau start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
assert(B:forall i,i=64 \/i=192 ->Ybh fin ev i<=Ybh en ev i).
{ intros i Which;pose proof(Slots i Which)as Si.
refine(YljK input ctxt s0 k en fin r ev(rec+n2w 16)%w(ev+n2w i)%w cut D Site(proj1 Re)Record FreshEn
ltac:(lia)ltac:(lia)ltac:(lia)Run Flow TimeFin _ _).
- intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:YdS(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
- intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact(proj1 Re). }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=YgL)by(rewrite(Qcr.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YeAD input ctxt s0 k site y args ls rt ev(ev+n2w i)%w o z D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Record ltac:(lia)
(ex_intro _ i(conj Which eq_refl))Eval Good). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))). }
destruct Both as(Single & Pay);split.
- exact(proj1(proj1(QkO.YaEf fin ev rec)Single)).
- refine(N.le_trans _ _ _ Pay _);unfold spendable,Ybh,Yj in *;rewrite Me;exact Bound.
Qed.
End Qcyi.

Module QcOF.
Import Qb4O.
Import Base.
Import extra.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qk7 Qce Qj7 QZ QmT Qko QaE QbQ Qaj Qph Qtu QjD Qqp QtT QbK QaV QQ QbZ QaQ Qo6 QdH QlO Qab Qai QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QjQ QoE QJ Qac QiU Qcl Qn1 QcY Qaa QN QG Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import HostMemory.
Import Qgj Qmp Qkm BBCopy QvT QtF QsN QdA Qau Qb8 Qaj QuX QQ Qai QvQ Qgd Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import Parameters SourceSemantics.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qb8 Qk5 Qel QaK QZ Qac.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QXq QpM QaE Qag Qap Qbzt Qbwt Qbey QaaB QamL Qaog QaWR Qaa QJ Qao Qaf QG QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Import QaOZ Qaw QvL Q7b QbU QYb QaLj Qdd Qb1 Q5T.
Import QaQ QfD Qai QdE Qa9D Qa6W QvS.
Import QXa Q9V.
Import QW2 QMC QMk Qc5.
Import Qccr QWv QkO.
Import Qcwy QAV QrW Qtg QXc Qbw Qce Qah QCx.
Import panSem.
Import QaMd Qbq Qce QJ Qac Qaa Qaf QN QT Qbv QQ Qao QHM Qam.
Import QrW Qtg.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import QfU QXc QRT.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QMk QMC QrW.
Import QWv QAV Qccr.
Import ffi.
Import lemmas.
Import QBa QbV QvX.
Import Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Import QaQ Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qbw Qaa.
Import QKw QvR QboG Qwj QKQ Qdb QLB QbH.
Import QAf Qdy QdH QbB Qa8J QbuL Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Import Qbj6.
Import QeG QhH Qbt QA3.
Import QQ8 QbtG QdC QcB Qai Qbxv Qau.
Import QfO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbT5 QND Q9j Qbq QaMd QrV Qbv Qag QQ QT Qd1 Qns Qabr QhN QdH QN QJ Qac Qab QZ Qak QaF QaJ Qc7 QcZ Q6n Qaf Qam QY QU Qbe Qcv.
Import SourceSemantics.
Import QclL Qccq QclM Qb4M QclN QaMd QbU QpF Qb1L QpM QJh QfU QaE QQ QG Qac Qab Qaa Qaj Qau Qb1 Qao QcB QdC.
Import QcL1.
Import Qccp Qeo QjQ Qwd Qjn Qai Qaw.
Import Qb4N QaY9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Definition YfVH(start:state 64 HostMemory.HostMemory)lower cap:=forall prep en fin ev rec msg gas rv,
gas<=cap ->reached QG.entry_call start preparation prep ->lower<=clock prep ->lower+1<=clock(snd(evaluate(preparation,prep))) ->
reached preparation prep YaX en ->Yx en=Yx prep ->
reached QG.entry_call start YaX en ->lower<=clock en ->
Yi9 ev rec[] ->scratchStart<=w2n rec ->Yj en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->QrV.root_credit en ev rec gas ->
evaluate(YaX,en)=(Some(panSem.Return rv),fin) ->QrV.root_credit fin ev rec gas.

 
Theorem YhDn input ctxt s0 k en ev rec msg cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 en ->reached QG.entry_call start YaX en ->Yi9 ev rec[] ->
scratchStart<=w2n rec ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->root_credit en ev rec cap ->
YfNq en ev rec cap ->
(forall st r z,reached YaX en YaF st ->evaluate(YaF,st)=(r,z) ->Yaf r ->YgFH st ev rec) ->
YdX YaX en(fun s=>root_credit s ev rec cap)YaX.
Proof.
intros D start Arena Root Geo Low Link Ext Credit(Delegate & Keep)Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
assert(Cells:YdJ ev).
{ apply YkS;rewrite <-(proj2 Me);apply(Yca en ev _ Me(proj1 Geo));[lia|reflexivity|lia|reflexivity]. }
pose proof(YbnH en ev msg Me(proj1(proj1 Credit))Cells Link Ext(proj1(proj1 Geo))Keep)as Protected.
apply(YiTZ en ev rec msg cap Me Geo Low(proj1(proj1 Credit))Link Ext).
intros site f args Help Here;apply orb_true_iff in Help as[Help|Help];apply bool_decide_spec in Help;subst f.
- exact(Delegate site args Here).
- intros s b ls rt r z At Live Enter Run Flow.
pose proof(YN _ _ C _ _ At)as Cs.
pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
set(st:=set_locals ls(dec_clock s))in *.
assert(Inside:reached YaX en YaF st).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Ybvp en s ev msg site args C Link Protected At Here)as L.
refine(YgFD start st ev rec msg cap M(Qau.Yad _ _ _ D)
(Yn _ _ _ _ _ _ Root Inside)Geo Low(proj1(proj1 Live))L Ext
(YfqS input ctxt s0 k en st ev rec cap D Arena Root Inside
(proj1(proj2(proj1 Credit)))Geo Low(Tables st r z Inside Run Flow))_ st r z(reached_root _ _)
(YF2 s st ev rec cap eq_refl Live)Run _).
+ intros q xs I Call;exact(YfOq start en st ev rec cap M Root Inside Geo q xs Call).
+ destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.

Theorem YfVJ input ctxt s0 k lower cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
setter_tables_from start(lower+1) ->Y3j start lower ->YfVH start lower cap.
Proof.
intros D start U P Setters Au prep en fin ev rec msg gas rv Limit SiteP CutP Exit Sub SameP Root Cut Geo Low Link Ext Credit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(YhhQ start en lower M(Qau.Yad _ _ _ D)U P Root Cut)as Arena.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Tables:forall st r z,reached YaX en YaF st ->evaluate(YaF,st)=(r,z) ->Yaf r ->
YgFH st ev rec).
{ intros st r z At Body Good a I.
pose proof(YbY7 _ _ _ _ _ _ _ _ Run At Body)as T.
pose proof(YeDO _ _ _ _ _ _ Sub Run)as T1.
exact(timed_setter_frames start st z r(lower+1)a Setters(Yn _ _ _ _ _ _ Root At)Body Good ltac:(lia)). }
destruct(Yj en msg 8)as[te]eqn:Named.
destruct(decide(Yj en te 152=panSem.Word(n2w 0)))as[Empty|Present].
2:{ pose proof(YiAG input ctxt s0 k lower en ev rec msg gas D U P(Au prep en SiteP CutP Sub SameP Exit)Root Cut Geo Low Link Ext Credit)as Action.
exact(YhDn input ctxt s0 k en ev rec msg gas D Arena Root Geo Low Link Ext Credit Action Tables
en _ fin(reached_root _ _)Credit Run Logic.I). }
destruct(YO5 false en fin ev msg te rv(proj1 Me) (proj1(proj1 Credit))
(Yca en ev 112 Me(proj1 Geo)ltac:(lia)eq_refl)Link Named Empty Run)
as(st & z & v & At & Same & Dispatch & End).
apply(YF2 z fin ev rec _(f_equal(@Yx _)End)).
pose proof(YF2 en st ev rec _(f_equal(@Yx _)Same)Credit)as Live.
assert(L:Yj st ev 112=panSem.Word msg)by(change(Yj(Yl st)ev 112=panSem.Word msg);now rewrite Same).
refine(YgFD start st ev rec msg gas M(Qau.Yad _ _ _ D)
(Yn _ _ _ _ _ _ Root At)Geo Low(proj1(proj1 Live))L Ext
(YfqS input ctxt s0 k en st ev rec gas D Arena Root At
(proj1(proj2(proj1 Credit)))Geo Low(Tables st _ z At Dispatch Logic.I))_ st _ z(reached_root _ _)Live Dispatch Logic.I).
intros site xs I Here;exact(YfOq start en st ev rec gas M Root At Geo site xs Here).
Qed.

Theorem YfVI input ctxt s0 k lower post cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower+1<=clock post ->cap<=200000000 ->YfVH start lower cap ->YdM3 cap start post ->
exists child rec gas,Yi9 child rec[] /\gas<=cap /\QrV.root_credit post child rec gas.
Proof.
intros D start U P Cut Cap Cases(u & child & rec & gas & work & Ready & Prep & Work & Geo & Gas & Meter & _).
exists child,rec,gas;split;[exact Geo|split;[exact Gas|]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(At:reached QG.entry_call start preparation u)by(exact(reached_child _ _ _ _ _ _ Ready(seq_left_run _ _ _))).
destruct Meter as((Ev & Cur & Tag) & Value & _).
assert(Fund:QrV.root_credit u child rec gas)by(split;[exact(conj Ev(conj Cur(spill_root u child rec Tag)))|lia]).
destruct(YCh u post work(YN _ _(proj1 M)_ _ At)Prep Work)
as[(Same & _)|(en & fin & ret & j & _ & Same & Done & Grade & End & Price & Dom & Visit)].
- exact(YF2 u post _ _ _ Same Fund).
- assert(Time:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
destruct(Ya6w QG.entry_call start lower(lower+1)ltac:(lia)U P)as[U1 P1].
destruct(Ykti input ctxt s0 k lower u D U1 P1 At Time)as(actual & R & Low).
rewrite Cur in R;injection R as <-.
destruct(Ya5i input ctxt s0 k u child lower D U1 P1 At Time Ev)as(msg & Link & Ext).
assert(L:Yj en child 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst Same:memory en=memory u);exact Link).
pose proof(YwH _ _ _ _ Visit)as ToDepth;rewrite Prep in ToDepth;cbn in ToDepth.
exact(YF2 fin post _ _ _ End
(Cases u en fin child rec msg gas ret ltac:(lia)At Time ltac:(rewrite Prep;exact Cut)Visit Same(Yn _ _ _ _ _ _ At Visit)ltac:(lia)Geo Low L Ext
(YF2 u en _ _ _ Same Fund)Done)).
Qed.
End QcOF.

Module QbZ5.
Import QbT6 QaY9 QcOF.
Import QZ Qakx.

Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import Qaa.

Import QaN QAf Q6M QAz QbFt QbvM Qq2.
Import QvR Qfo.

Import QbH QLB.
Import Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak Qbc QQ QpQ Qbt QbD.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2 Qbl QLm.
Import QKQ Qakx Qsi QZ.
Import Qa8J QvR QAf.
Import Qb5z Qai.

Import Qa8.
Import Qbj6 QNW.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.

Import QaA1.
Import QT QN QaUp QQ Q22 QqN Qqt Qaj Qau QdC QcB QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS Q2W.

Import Q4C QaXL Qji Qlg Qq1 QA3 Qai Qq4 Qaa QJ QaQ QbK.
Import Qjw Qcc Qek Qbh.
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
Import QBa QbV QvX.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import Parameters.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Import QaQ Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qbw Qaa.
Import QKw QvR QboG Qwj QKQ Qdb QLB QbH.
Import QAf Qdy QdH QbB Qa8J QbuL Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Import Qbj6.
Import QeG QhH Qbt QA3.
Import QQ8 QbtG QdC QcB Qai Qbxv Qau.
Import Qa8 QU QbLg Qjw QNW Q4C.
Import QbLh QoE QiH QbLi.
Import QbP5 Qph Qe6 Qfg Qeo QjQ.
Import QbdQ QPn Qb4N QbZP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QPF QAr Qcyi.
Local Opaque evaluate Yi guestAst.
Theorem Ykp7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya7J start lower ->setter_tables_from start(lower+1) ->Y3j start lower ->
Yig start lower ->
Yb7D start lower YBY.
Proof.
intros D start U P Pack Setters Auth Sites h Time Site First.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YQQ start lower M(Yad _ _ _ D)U P)as Sources.
pose proof(YgKG input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(YgKL input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start Ydd u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YYW start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo & arr & pl & rows & n & bs & c & prot & Cat & _);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YfVJ input ctxt s0 k lower 30000000 D U P Setters Auth)as Depth.
pose proof(YgKM input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Ybat start h(proj1 M)Site)as(x & y & Earlier & Later & At & Call & End).
destruct(Yd16 start x(proj1 M)At)as(post & z & Before & Rp & Store & Same & w & Snap).
assert(Meter:forall prepared_state,lower<=clock prepared_state ->reached QG.entry_call start prepared prepared_state ->YdM3 30000000 start prepared_state).
{ intros prepared_state Cut prepared_site.
destruct(YkpZ input ctxt s0 k prepared_state lower D U P Warm Deploy Child Cut prepared_site)
as(u & ev & rec & gas & work & Re & Prep & Grade & Geo & Cap & Rest).
exists u,ev,rec,gas,work;refine(conj Re(conj Prep(conj Grade(conj Geo(conj _ Rest)))));lia. }
destruct(YfVI input ctxt s0 k lower post 30000000 D U P ltac:(lia)ltac:(lia)Depth(Meter post ltac:(lia)Rp))
as(ev & rec & gas & Geo & Cap & Fund).
pose proof(Yg8P z x ev rec w gas(YF2 post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qcl.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:QrV.root_credit last ev rec gas).
{ apply(YgLI entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(YjC x ev))as[Quiet|Busy].
- apply(YF2 x t _ _ _);[|exact Launch].
exact(YadW x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(YdOD e ev r))as[Q|Other].
+ assert(Me:mapped e)by(change(mapped(Yl e));rewrite Frame;exact Mx).
assert(Ce:QrV.root_credit e ev rec gas)by(exact(YF2 x e _ _ _(f_equal(@Yx _)Frame)Launch)).
exact(YF2 e t _ _ _(YgKe e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+ pose proof(YBe _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (Yn _ _ _ _ _ _ Act Inside)
Frame Geo Launch Cap Busy Exit Run ltac:(lia)Other). }
destruct(YgP9 h ev rec gas(YF2 last h _ _ _ End Final))as(n & Pot & Max).
exists n;split;[exact Pot|change(n<=30000002);lia].
Qed.
End QbZ5.

Module Q8Q.
Import QmW QaY9 QzK QaGC QdaK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qk7 Qce Qj7 QZ QmT Qko QaE QbQ Qaj Qph Qtu QjD Qqp QtT QbK QaV QQ QbZ QaQ Qo6 QdH QlO Qab Qai QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QjQ QoE QJ Qac QiU Qcl Qn1 QcY Qaa QN QG Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import HostMemory.
Import Qgj Qmp Qkm BBCopy QvT QtF QsN QdA Qau Qb8 Qaj QuX QQ Qai QvQ Qgd Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import Parameters SourceSemantics.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QkB.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QapO QPF QAr Qcyi QbZ5.
Local Opaque evaluate Yi guestAst.
Theorem YeRh input ctxt s0 k lower head ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yczm start lower ->Y3j start(lower+1) ->
Yig start(lower+1) ->
reached QG.entry_call start driver head ->lower+1<=clock head ->YD head ev ->
YaGU head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybat _ _(proj1 M)At)as(x & y & Cl & Cy & Xt & Call & End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:YD x ev).
{ unfold YD in *;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(Yao _ _(proj1 active_writer_table)(Qcl.start_call,x)(proj1 Mx)eq_refl _ _ Call)in Active;exact Active. }
pose proof(YkNc input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(YUF input ctxt s0 k lower x ev D U P Xt ltac:(lia)E)as(rec & Fr & Cur & Lo & Gap).
pose proof(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
apply(YcPf y head ev End).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yaw0 _ _ _ _ _ Call)).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(YaGU last ev).
destruct(classic(YjC x ev))as[Q|B].
- exact(Ykm3 en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached Ycq x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(Yequ en last ev);[|exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:Yen ev rec a).
{ unfold a;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;unfold Ymm in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->
Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yaf rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(Ya4 _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold Ymm in I;rewrite Yq by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(YeRb input ctxt s0 k(lower+1)x pen rr z ev rec a D U P(YiU _ _ Setters)Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur
(Qaa.Yn _ _ _ _ _ _ Xt(Qaa.Yn _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(YYN en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.


Theorem YjEH input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yh6 start lower ->
Yig start(lower+1) ->
Yb7D start(lower+1)YBY ->YbM1 start(lower+1) ->Ycgc start(lower+1+1) ->
Ybhg start(lower+1).
Proof.
intros D start U P Setters Au Sites Heads Debits Steps head x y j At Past On Run Next Cut.
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(proj1(Yn2 start lower(lower+1)ltac:(lia)Au))as Au1.
pose proof(YaRi input ctxt s0 k lower D U P(proj2 Au))as Fields.
pose proof(Yatk input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields)as OpAuth.
pose proof(Yatk input ctxt s0 k lower _(fun ev a H=>or_intror H)D Fields)as BufAuth.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(YaH _ _ _ _(Ycf head x Past))as Tx.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Fund:exists n,Yys 1 head=Some n /\n<=30000002).
{ exact(Yc3z input ctxt s0 k(lower+1)D Heads U P head ltac:(lia)At). }
assert(Root:Yln(Qcy.YcY head)).
{ apply(Yb3M head Fund);intros ev Ev;apply Ycnz.
exact(YeRh input ctxt s0 k lower head ev D U P Setters BufAuth Au1 Sites At ltac:(lia)Ev). }
assert(Blocks:YeVv start(lower+1)).
{ intros h z Ah Pz _ _.
exact(YdAO input ctxt s0 k z D(Yn _ _ _ _ _ _ Ah(Ycf h z Pz))). }
assert(Meter:Yq7 head(lower+1)).
{ refine(YgKJ input ctxt s0 k(lower+1)(lower+1)D U P(N.le_refl _)Debits Blocks head At Root _).
intros z Pz Oz Tz.
refine(proj1(Yecb start head(lower+1+1)_ _ z Pz Oz ltac:(lia))).
- destruct Fund as(n & Pot & _);pose proof(YaRO head n Pot)as Rs.
apply YbnP,(Yc9K start(Qcy.YcY head)Rs
(YbTM input ctxt s0 k lower head D U P At ltac:(lia)Rs
(YbLX input ctxt s0 k lower D U P(Ya8G input ctxt s0 k lower D U P Setters OpAuth)
(YiU _ _ Setters)Au1 Sites head At ltac:(lia)))).
intros ev Ev;exact(YdLT input ctxt s0 k lower head ev D U P Setters BufAuth Au1 Sites At ltac:(lia)Ev:Yab head ev).
- intros a b Pa Oa Ra Ob Cb(Ba & _).
destruct(YaQ YI YU(dec_clock a))as(i & W).
exact(YbnP start b(Steps head a b i At Pa Oa Ra Ob Cb Ba W)). }
pose proof(proj1(YpZ x(dec_clock x)(Meter x Past On ltac:(lia))eq_refl))as Ready.
intros;contradiction.
Qed.
End Q8Q.

Module Qb52.
Import QAr.
Import QmW QaY9 QzK QaGC QdaK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qk7 Qce Qj7 QZ QmT Qko QaE QbQ Qaj Qph Qtu QjD Qqp QtT QbK QaV QQ QbZ QaQ Qo6 QdH QlO Qab Qai QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QjQ QoE QJ Qac QiU Qcl Qn1 QcY Qaa QN QG Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import HostMemory.
Import Qgj Qmp Qkm BBCopy QvT QtF QsN QdA Qau Qb8 Qaj QuX QQ Qai QvQ Qgd Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import Parameters SourceSemantics.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QiF.
Import QkB.
Import QuD Qgd QvQ Qq5 QpU Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qcx Qji Qk7 Qmm QyQ QyR.
Import Q8Q Qaa QhR Qga QPF Qjw Qlg.
Open Scope N_scope.
Lemma Yh7J input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yh6 start lower ->
Yig start(lower+1) ->
Yb7D start(lower+1)YBY ->
forall head,reached QG.entry_call start driver head ->lower+1<clock head ->
Yln(Qcy.YcY head).
Proof.
intros D start U P Setters Au Sites Heads head At Cut.
pose proof(Yn2 start lower(lower+1)ltac:(lia)Au)as Au1.
pose proof(YaRi input ctxt s0 k lower D U P(proj2 Au))as Fields.
pose proof(Yatk input ctxt s0 k lower _(fun ev a H=>or_intror H)D Fields)as BufAuth.
assert(Fund:exists n,Yys 1 head=Some n /\n<=30000002).
{ exact(Yc3z input ctxt s0 k(lower+1)D Heads U P head ltac:(lia)At). }
assert(Root:Yln(Qcy.YcY head)).
{ apply(Yb3M head Fund);intros ev Ev;apply Ycnz.
exact(YeRh input ctxt s0 k lower head ev D U P Setters BufAuth(proj1 Au1)Sites At ltac:(lia)Ev). }
exact Root.
Qed.
End Qb52.

Module Qbkm.
Import QaXb QbDS.
Import QmW QaY9 Qa7i QbgP QaMs Qa8U Qbct.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QjQ QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo QjQ Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.



Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo QjQ Qe6 Qfm Qfg.
Import Qa0j QaVu.

Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.

Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo QjQ Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import QaR3 QaVu Q3w Qnb Qsm QAd.


Import QAr Q2O.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Theorem YkUq input ctxt s0 k cut x en r fin ev rec bs pl rows n bo arr tx log(builder:builder_region)msg0 fence first(a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
setter_tables_from start(cut+1) ->Y3j start cut ->
Yig start cut ->
cut<=clock x ->reached QG.entry_call start Ycq x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->
Ybt1 en cut ev rec bs pl rows n bo arr tx log builder msg0 fence first a b(strlit "emit_transfer_log").
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YaQp input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(YbMl input ctxt s0 k x cut D U P Setters Auth Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvO;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgE en ev(rec+n2w 16)%w).
{ apply(YtZ x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ybau start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
refine(YgiU input ctxt s0 k en fin r ev rec(rec+n2w 16)%w cut bs pl rows n bo arr tx log builder msg0 fence first a b D Site Fr ltac:(lia)FreshEn Run TimeFin _).
intros cell Later.
destruct(classic(YiL en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(Yaor en fin ev msg r Even Ptr Run NoErr)as(D1 & D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(YasI en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->YdS(w2n w)(globals en) ->Yw2 en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia.
Qed.
End Qbkm.

Module QdaL.
Import QmW QzK QaGC QaMs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qfm Qqu QdA Qk7 Qa1 Qbj QbQ QbE Qa5 QaQ Qcy Qai QaH Qq5 Qe6 Qfg Qeo QjQ QJ Qlc Qcx QN QpU QG Qay.
Import QiS.


Import QY.
Import QqV.
Import QiT.
Import panLang.
Import Qfm Qku QjJ Qb9 Qau Qgw Qk7 Qia QeJ QoU QaK QZ Qdi Qa1 Qbj Qca Qak Qcc QaE Qaj Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab Qkv Qai QcL QaH Q96 QcO Qq5 Qe6 Qfg Qeo QjQ Qor QJ Qac Qag QiS QaGh Q3O QauL Qaa QN QpU QG Qay Qbh QyZ.
Import QdA QbQ.
Import Qj2.
Import Qho BBCopy QmK.
Import QaKN Qkh.
Import Qo3 BBPc QiT.

Import QaR QcY.
Import Qan.
Import Qxg Qmz QqV QGU.
Import QaFU QV4 QtY Qnb Qsm QAd.


Import QAr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yj7B input ctxt s0 k lower head bs tx msg fence first Live(I:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
setter_tables_from start(lower+1+1) ->Yh6 start(lower+1) ->
Yig start(lower+1) ->
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->
(QcY.YmQ(YcY head) ->I(YcY head)) ->
YeQN start head(lower+1+1)bs tx msg fence first Live I ->
YeQZ start head(lower+1+1)bs tx msg fence first(fun x=>Live x /\I x) ->
forall x,live_history Live head x ->Yal Yap x=true ->
lower+1+1<=clock x ->
(YbL start x /\Ym4 bs tx msg fence first x) /\I x.
Proof.
intros D start Ready Auth Prologue U P At Seed Move Step.
intros x Past.
induction Past as[|a b Hist IH Past Enabled Run La Lb];intros On Time.
- change(lower+1+1<=clock head)in Time.
destruct(YcH _ _ _ U P)as(Up & Pp).
pose proof(Y2t start(lower+1) (lower+1+1)ltac:(lia)Prologue)as Transfers.
pose proof(proj1(Yn2 start(lower+1) (lower+1+1)ltac:(lia)Auth))as Rows.
pose proof(YIE input ctxt s0 k(lower+1+1)D(YiU _ _ Ready)Rows Transfers Up Pp head ltac:(lia)At)as Root.
split;[|exact(Seed Root)];split;[|apply Yj8e;exact Root].
pose proof(YaRi input ctxt s0 k(lower+1)D Up Pp(proj2 Auth))as Fields.
pose proof(YbLX input ctxt s0 k(lower+1)D Up Pp
(Ya8G input ctxt s0 k(lower+1)D Up Pp Ready
(Yatk input ctxt s0 k(lower+1)_(fun ev a H=>or_introl H)D Fields))
(YiU _ _ Ready)Rows Transfers head At Time)as Place.
refine(Yc9K start(YcY head)Root
(YbTM input ctxt s0 k(lower+1)head D Up Pp At ltac:(lia)Root Place)_).
intros ev Active;exact(YdLT input ctxt s0 k(lower+1)head ev D Up Pp
Ready(Yatk input ctxt s0 k(lower+1)_(fun ev a H=>or_intror H)D Fields)
Rows Transfers At Time Active:Yab head ev).
- pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock a))with(clock a-1)in Cl.
destruct(IH Enabled ltac:(lia))as((Bank & Keys) & Inv).
destruct(YaQ YI YU(dec_clock a))as(j & W).
pose proof(Move a b j Past Enabled Run On La(Lb On)Time W Bank Keys Inv)as After.
exact(conj(Step a b j Past Enabled Run On(conj La Inv) (conj(Lb On)After)Time W Bank Keys)After).
Qed.

Theorem Yj1N input ctxt s0 k head cut bs tx msg fence first(owns:word 64->N->Prop) (Live Aux:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yh6 start cut ->
Yig start(cut+1) ->
let lower:=cut+1 in
w2n YF<=w2n bs ->owns(n2w 88:word 64)(w2n bs+80-88) ->
YZ head bs tx msg fence first owns ->
(forall x,Live x ->YZ x bs tx msg fence first owns) ->
Ybh3 start bs tx msg fence first Live ->
YeXF head lower Live ->YdQf start head lower bs tx msg fence first Live Aux ->
(forall x,live_history(packet_live Live start bs tx msg fence first)head x ->Yal Yap x=true ->
lower<=clock x ->YbL start x /\Aux x) ->
forall y,live_history Live head y ->Yal Yap y=true ->lower<=clock y ->
live_history(packet_live Live start bs tx msg fence first)head y /\ Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y.
Proof.
intros D start At U P Ready Auth Prologue lower Front Region Initial Tables Read Ranges Other Banks y History.
induction History as[|x y Past IH Prefix On Run Lx Ly];intros Next Low.
- split;[constructor|].
change(lower<=clock head)in Low.
unfold lower in *.
pose proof(Yd14 input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof(Prologue)as Transfers.
pose proof(proj1(Yn2 start cut(cut+1)ltac:(lia)Auth))as Rows.
pose proof(YIE input ctxt s0 k(cut+1)D(YiU _ _ Ready)Rows Transfers U P head ltac:(lia)At)as Root.
pose proof(YaRi input ctxt s0 k cut D U P(proj2 Auth))as Fields.
pose proof(YbLX input ctxt s0 k cut D U P
(Ya8G input ctxt s0 k cut D U P Ready
(Yatk input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields))
(YiU _ _ Ready)Rows Transfers head At Low)as RootPlace.
pose proof(Ye8g start(YcY head)Root
(YbTM input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
split;[|split;[exact(YbNq head msg Root Seed)|]].
2:{ split;[|exact(YgOF head Root Seed)]. exact(YgyU head bs tx msg fence first owns Root Seed
(Ya1 head(YcY head)bs tx msg fence first eq_refl owns Initial)). }
refine(Ye2T start(YcY head)Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e & r & tail & root & stack & Exec & _).
pose proof(proj1 Exec)as(A & C & _).
unfold YD in Ev,A;rewrite Ev in A;injection A as <-;rewrite Cur in C;injection C as <-.
destruct(Seed ev rec Ev Cur)as(l & Packet & Place & Slot & _).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
assert(Time:lower<clock x)by lia.
destruct(IH On ltac:(lia))as(Hist & Full & Old & Owned & Order).
destruct(Banks x Hist On ltac:(lia))as(Buffered & Evidence).
enough(After:Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y).
{ split;[|exact After].
exact(history_next _ _ x y Hist Prefix On Run(conj Lx(conj Full(conj Old(conj Owned Order)))) (fun Now=>conj(Ly Now)After)). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Prefix))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaQ YI YU(dec_clock x))as(j & W).
destruct(Other x y j Prefix On Run Next Lx Past(Ly Next)Low W Evidence Buffered Full Old Owned Order)as(Cleanup & Remaining).
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.

destruct(classic(YbM(dec_clock x)y j))as[Clean|NC];[exact(proj2(Cleanup Clean))|].
destruct(Ynt _ _ _(proj1 Mi)Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
pose proof Full as((ev & rec & tail & root & stack & Exec & Nest & Spill & _) & Pack).
pose proof(proj1 Exec)as(E & Cur & _).
destruct(Pack ev rec tail(conj E(conj Cur Spill)))as((l & X) & _).
assert(Buf:Yab a ev).
{ destruct Buffered as(e & r & rest & rt & st & LiveE & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 LiveE))as EE;unfold YD in E,EE;rewrite E in EE;injection EE as <-;exact Buf. }
assert(Done:((YjQ op \/w2n op=64 \/w2n op=92) \/Yer a op \/Yl4 a(w2n op)) ->
xinv ev rec tail l u /\YdV a u ev rec /\Y8l u(Yaup msg) ->
Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y).
{ intros Kind(Xu & Obs & Su & OrdU).
split.
2:{ split;[exact(YxI u y msg End Su)|].
split;[|exact(YD6 u y End OrdU)].
refine(Yz0 u y bs tx msg fence first End _).
refine(Yj1A input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns
D Site Kind Front Buf Arena Fetch Mi Nest X(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))
(Ya1 x a bs tx msg fence first eq_refl owns(Tables x Lx))Region Call
(YxI x a msg eq_refl Old)(Yz0 x a bs tx msg fence first eq_refl Owned) (YD6 x a eq_refl Order)_).
intros Code;exact(Read x a u op Lx Code eq_refl Site Fetch Call). }
refine(YdKI start x y ev rec tail l Full(conj E(conj Cur Spill))ltac:(lia)_
(Yhz u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros addr A;change(memory(Yl y)addr=memory x addr);rewrite End;exact(Obs addr A). }
destruct(classic(((YjQ op \/w2n op=64) \/w2n op=92) \/Yl4 a(w2n op)))as[Arith|OtherOp].
{ pose proof(Tables x Lx)as Rt.
refine(Done _ _);[clear - Arith;tauto|]. exact(YdKs input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns(Yaup msg)D Site Arith Front Buf Arena Fetch Mi Nest X
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))
(Ya1 x a bs tx msg fence first eq_refl owns Rt)Call(YxI x a msg eq_refl Old) (conj(YxI x a msg eq_refl Old)(YD6 x a eq_refl Order))). }
destruct(classic(Yer a op))as[Test|No].
2:{ pose proof(reached_child _ _ _ _ _ _(Ycf head x Prefix)
(while_body_run _ _ _ w Guard NZ Cl))as InDriver.
destruct(YajZ _ head(dec_clock x)y(proj1 Mi)InDriver Run)
as[Fin|(q & result & Q & LocalSite & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
change(evaluate(Yz,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as <-.
assert(TimeU:lower<=clock u)by(rewrite EndClock in Low;exact Low).
refine(Remaining pc u op Pc Site Fetch OtherOp Call End LocalSite TimeU NC EndClock No(YbLD a op OtherOp No _)).
exact(Ranges x Prefix On ltac:(lia)Past a op eq_refl LocalSite Fetch). }
destruct Arena as(hp & fp & sp & (H & _) & _ & Max & _).
apply(Done(or_intror(or_introl Test))).
exact(YcuJ input ctxt s0 k a u root stack ev rec tail op hp l(Yaup msg)D Site Test Fetch Mi Nest X H Max
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))Call(conj(YxI x a msg eq_refl Old)(YD6 x a eq_refl Order))).
Qed.

Theorem Yj04 input ctxt s0 k lower head bs tx msg fence first(owns:word 64->N->Prop)Live(I:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
setter_tables_from start(lower+1+1) ->Yh6 start(lower+1) ->
Yig start(lower+1) ->
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->
(QcY.YmQ(YcY head) ->I(YcY head)) ->
w2n YF<=w2n bs ->
owns(n2w 88:word 64)(w2n bs+80-88) ->YZ head bs tx msg fence first owns ->
(forall x,Live x ->YZ x bs tx msg fence first owns) ->
Ybh3 start bs tx msg fence first Live ->
YeXF head(lower+1+1)Live ->YdQf start head(lower+1+1)bs tx msg fence first Live(fun x=>Ym4 bs tx msg fence first x /\I x) ->
let Strong:=packet_live Live start bs tx msg fence first in
YeQN start head(lower+1+1)bs tx msg fence first
(fun x=>Strong x /\live_history Strong head x)I ->
YeQZ start head(lower+1+1)bs tx msg fence first(fun x=>(Live x /\live_history Live head x) /\I x) ->
forall x,live_history Live head x ->Yal Yap x=true ->
lower+1+1<=clock x ->
(YbL start x /\Ym4 bs tx msg fence first x) /\
payment_packet start bs tx msg fence first x /\I x.
Proof.
intros D start Ready Auth Prologue U P At Seed Front Region Initial Tables Read Ranges Steps Strong Move Step.
assert(Banks:forall x,live_history Strong head x ->Yal Yap x=true ->
lower+1+1<=clock x ->(YbL start x /\Ym4 bs tx msg fence first x) /\I x).
{ intros x H On Time.
refine(Yj7B input ctxt s0 k lower head bs tx msg fence first
(fun x=>Strong x /\live_history Strong head x)I D Ready Auth Prologue U P At Seed Move _
x(Yj1D Strong head x H)On Time).
intros a b j Past E Run N(((La & _) & Ha) & Ia) (((Lb & _) & Hb) & Ib).
exact(Step a b j Past E Run N
(conj(conj La(Yc0Q Live start bs tx msg fence first head a Ha))Ia)
(conj(conj Lb(Yc0Q Live start bs tx msg fence first head b Hb))Ib)). }
intros x H On Time.
destruct(YcH _ _ _ U P)as(Up & Sp).
destruct(Yj1N input ctxt s0 k head(lower+1)bs tx msg fence first owns Live(fun x=>Ym4 bs tx msg fence first x /\I x)D At Up Sp Ready Auth(Y2t start(lower+1) (lower+1+1)ltac:(lia)Prologue)Front Region Initial Tables Read Ranges Steps
(fun a K E L=>let R:=Banks a K E L in conj(proj1(proj1 R))(conj(proj2(proj1 R))(proj2 R)))x H On Time)as(Prefix & Packet).
exact(conj(proj1(Banks x Prefix On Time))(conj Packet(proj2(Banks x Prefix On Time)))).
Qed.
End QdaL.

Module QdaM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qfm Qqu QdA Qk7 Qa1 Qbj QbQ QbE Qa5 QaQ Qcy Qai QaH Qq5 Qe6 Qfg Qeo QJ Qlc Qcx QN QpU QG Qay.
Import QiS.
Import QaFU QV4 QaR QcY.
Import Qan.
Import Qxg Qmz QqV QGU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.


Import QaG6 Qlr QtY QY Qab Quk.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Steps.
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Let Strong:=packet_live Live start bs tx msg fence first.
Hypothesis Move:YcDB start head cut bs tx msg fence first(payment_history Strong head).

Lemma YlwW:
YeQN start head cut bs tx msg fence first(payment_history Strong head) (Yob head bs msg).
Proof.
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
exact(proj1(Move x y j Past On Run Next Lx Ly Time W Bank Keys Targets)).
Qed.

 
Theorem Ylw1:
(forall x,live_history Live head x ->Yal Yap x=true ->cut<=clock x ->
(YbL start x /\Ym4 bs tx msg fence first x) /\
payment_packet start bs tx msg fence first x /\Yob head bs msg x) ->
forall x,live_history Live head x ->Yal Yap x=true ->cut<=clock x ->
Yj x msg 32=Yj head msg 32.
Proof.
intros Prefix x Hist On Time.
enough(Both:live_history Strong head x /\Yj x msg 32=Yj head msg 32)by exact(proj2 Both).
revert On Time;induction Hist as[|a b H IH Past Enabled Run La Lb];intros On Time.
- split;[constructor|reflexivity].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(T:cut<=clock a)by lia.
destruct(IH Enabled T)as(Ha & Cell).
destruct(Prefix a H Enabled T)as((Bank & Keys) & Packet & Targets).
pose proof(history_next _ _ a b H Past Enabled Run La Lb)as Next.
assert(A:Strong a)by exact(conj La Packet).
assert(B:Strong b)by exact(conj(Lb On)(proj1(proj2(Prefix b Next On Time)))).
pose proof(history_next _ _ a b Ha Past Enabled Run A(fun _=>B))as Hb.
destruct(YaQ YI YU(dec_clock a))as(j & W).
split;[exact Hb|].
exact(eq_trans(proj2(Move a b j Past Enabled Run On(conj A Ha)(conj B Hb)Time W Bank Keys Targets))Cell).
Qed.
End Steps.
End QdaM.

Module QbZ6.
Import QaXb.
Import QmW QdaL Qbkm Qbct.

Import QAr.
Import Qnb.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QjQ QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU Qlc QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yh7L(start:state 64 HostMemory.HostMemory)lower:=
setter_tables_from start lower /\Yh6 start lower /\
Yig start lower /\
Yc1z start lower /\
Yp0 start(lower+1) /\ YXS start(lower+1) /\
Yf1 start(lower+1) /\ Yvc start lower.


Import QAr.
Import Qnb.
Import QdaM QaG6.
Import Qab.
Import Qa7g.
Import Qbse.
Import Qa7h.
Import Q59.
Import Qa3k.
Import QcL Qau Qc6 Qbj Qaw.
Import Qbe2.
Import QbnY.
Import QaFp.
Import QbHE QbHD Qlc.
Import Qs3.
Import QV4 QtY Qaa.
Import QuO Qavf Qp8 QdI.
Import Qlr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qfm QvS QZr Qai Qe6 Qfg Qeo QjQ QaFU QbHn QbAc QjU Qcx Qaa QN QYT QG Qms.
Import QaAr.
Import QY2 QQ Qic QgD Qcf Qaj.
Import Qbxn.
Import QZP Quk.
Import QPM Qhq.
Import Qgd Qxj QCK.
Import QvQ QuD Qk8 Qmp QkB.
Import QwT Qas.
Import QUk QfR QfY Qc6 QbE Qac.
Import QbnX QiD QP7 QvG QlB Qa5 Qbj.
Import Qec.
Import Qur.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
End QbZ6.

Module QbQm.
 
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QjQ QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.


Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QTv Q4U.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.

Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo QjQ Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QjQ QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgj Qmp Qfm Qhq Qku Ql7 Qb2 QvS QwD QY QU QahM Qkq Qb7 Qdh QuC QvU Qan Qej QanD QCK QQn QeP Qk4 QcB QaM QQ QkF QpZ Qai Qfr Qkx Qfg Qeo QjQ QJ Qo4 Qqh Qw8 Qxd Qi1 QcY QN Qxj Qk8 Qih Qx5 QG Qsq QwP Qad QnM Qu4 Qju Q7Y QadW QFJ QqT QSO Qam Qbl QdZ Qae.
Import Qam5 QP6 QCk.
Import QN6.
Import Qms Qcx Qa8 QNW QiK.
Import QjU.
Import Qec.
Import QaqA QaqV Qarg QalK Q7x.
Import Q9I QAD.
Import QUw.
Import QZE.
Import QkB QNB Q3w QuD Qe6 Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.
Import Qab Qaa.
Import Qaj QaN.
Import Quh Qam1 QadH Qau Qc6 QbQ Qac Qxg Qmz QqV Q59 QbE Qaa5 QPM.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfm Qho QjJ Qh8 QiR QaK Qqr Qe6 Qfg Qeo QjQ Qag Qv0 QwT Quk Qs3 Qw5 Qxr.
Import QvV Qgd Qur.

Import QtY.
Import Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiV QjL QdA QjA QaH Qmz QnQ QbS Qo3 Qay Qdi.
Import QPZ Qsa QO0.

Import QyL Qaoh Qep Qano Qcc.

Import Qaoi.
Import Qaoj.
Import QsC.
Import Qxz.
Import QaW.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye QHk.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas Qcj QU QdI Qb7 Qk7 Qan Qbj QaE Qa5 QQ QaQ Qcy Qai QcO QeG QgK QeW Q4P QaiL QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qcl Qft QcY QaR QN Qih QG Qbh Qaz QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8.

Import QX1 Qa1.
Import QalI Qus.
Import Qalf Qaly Qamz Qale.
Import QdJ Qar QZs QlT Qdp.
Import Qajx Qam3.

Import QZC.
Import QaaV.
Import QMf.
Import QafG Q5v.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais.
Import Qah2 QcX Qad.
Import Q8z.
Import Qn2 Qmr Qaj1 Qlq QalJ.
Import QjU Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import Qje Qacv Qvw QZ6 QeX QlI Qcz Qjy QJ Qoq.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import QuQ.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import Qps QXr Qasb Q7f Q8j.
Import Qlo.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.


Import QaBr Qps Qk1 Qajy QX6 Qec.
End QbQm.

Module Qbg3.
 
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QjQ QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.


Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QTv Q4U.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.

Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo QjQ Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QjQ QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgj Qmp Qfm Qhq Qku Ql7 Qb2 QvS QwD QY QU QahM Qkq Qb7 Qdh QuC QvU Qan Qej QanD QCK QQn QeP Qk4 QcB QaM QQ QkF QpZ Qai Qfr Qkx Qfg Qeo QjQ QJ Qo4 Qqh Qw8 Qxd Qi1 QcY QN Qxj Qk8 Qih Qx5 QG Qsq QwP Qad QnM Qu4 Qju Q7Y QadW QFJ QqT QSO Qam Qbl QdZ Qae.
Import Qam5 QP6 QCk.
Import QN6.
Import Qms Qcx Qa8 QNW QiK.
Import QjU.
Import Qec.
Import QaqA QaqV Qarg QalK Q7x.
Import Q9I QAD.
Import QUw.
Import QZE.
Import QkB QNB Q3w QuD Qe6 Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.
Import Qab Qaa.
Import Qaj QaN.
Import Quh Qam1 QadH Qau Qc6 QbQ Qac Qxg Qmz QqV Q59 QbE Qaa5 QPM.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfm Qho QjJ Qh8 QiR QaK Qqr Qe6 Qfg Qeo QjQ Qag Qv0 QwT Quk Qs3 Qw5 Qxr.
Import QvV Qgd Qur.

Import QtY.
Import Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiV QjL QdA QjA QaH Qmz QnQ QbS Qo3 Qay Qdi.
Import QPZ Qsa QO0.

Import QyL Qaoh Qep Qano Qcc.

Import Qaoi.
Import Qaoj.
Import QsC.
Import Qxz.
Import QaW.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye QHk.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas Qcj QU QdI Qb7 Qk7 Qan Qbj QaE Qa5 QQ QaQ Qcy Qai QcO QeG QgK QeW Q4P QaiL QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qcl Qft QcY QaR QN Qih QG Qbh Qaz QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8.

Import QX1 Qa1.
Import QalI Qus.
Import Qalf Qaly Qamz Qale.
Import QdJ Qar QZs QlT Qdp.
Import Qajx Qam3.

Import QZC.
Import QaaV.
Import QMf.
Import QafG Q5v.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais.
Import Qah2 QcX Qad.
Import Q8z.
Import Qn2 Qmr Qaj1 Qlq QalJ.
Import QjU Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import Qje Qacv Qvw QZ6 QeX QlI Qcz Qjy QJ Qoq.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import QuQ.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import Qps QXr Qasb Q7f Q8j.
Import Qlo.
Import panSem.
Import QAr.
Import QmW.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.


Import QaBr Qps Qk1 Qajy QX6 Qec.
Import Q2E Q8j QaNG QbQm.
Import QLf.
Import QUZ.
Import QMw.
Import Qlz.
Import QaB5.
 
 


Lemma YbI7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Ynu start(lower+1) ->Ygd start(lower+1) ->
forall sys b first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower+1<=clock sys ->
reached QG.entry_call start YaW b ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first ->
Y0G Yk9 b YqL first sys ->YcDa start sys.
Proof.
intros D start U P Systems Txs.
intros sys b first Rs Time B First(rv & mid & t & Run & Eq & Cl & Tail & Path).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M B)as Mb.
pose proof(path_mapped _ _ _ _ Mb Tail)as Mt.
destruct(Yf8g t sys Mt Path)as(h & ToH & Hs & _).
assert(BH:reached YaW b Yke h).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);exact(Yn _ _ _ _ _ _ Tail ToH). }
pose proof(Yn _ _ _ _ _ _ B BH)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct history_call_is_system as(args & Args).
assert(Hs':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)Yib)h(Yh guestFn_process_unchecked_system_transaction)sys)
by(rewrite <-Args;exact Hs).
destruct(YcOv args Yib h sys Mh Hs')as(en & Ren & Fen & Entry & Cases).
destruct Cases as[->|Later].
2:{ assert(Rc:reached QG.entry_call start Yhl h).
{ refine(Yn _ _ _ _ _ _ Rh _);change(reached(Seq Yhl Yib)h Yhl h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(Y7G start h M Rc)as(b1 & ret & B1 & Beacon & _ & FrameH & Th & _).
pose proof(YfZ start b b1(proj1 M)B B1)as <-.
assert(Origin:QUw.history_cache_origin b h args).
{ split;[exact BH|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
assert(RenRoot:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)en).
{ refine(Yn _ _ _ _ _ _ Rh _);change Yke with(Seq Yhl Yib);rewrite Args;exact Ren. }
exact(YjoI input ctxt s0 k b h args en sys(lower+1)D U P Systems Txs B Rh Origin Entry RenRoot Rs Time Later). }
assert(Rc:reached QG.entry_call start Yhl h).
{ refine(Yn _ _ _ _ _ _ Rh _);change(reached(Seq Yhl Yib)h Yhl h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(Y7G start h M Rc)as(b1 & ret & B1 & Beacon & _ & FrameH & Th & _).
pose proof(YfZ start b b1(proj1 M)B B1)as <-.
assert(Origin:QUw.history_cache_origin b h args).
{ split;[exact BH|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
exact(Yi43 input ctxt s0 k b h args sys(lower+1)D U P B Origin Entry Rs Time).
Qed.
End Qbg3.

Module QbUQ.
 
 
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Import QAr.
Import QmW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.

Import alignment.
Import QhL.
Import QPG Qaan QVx QZw QNO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.

Import QaD.
Import QrF QIR QMY Q1o QSR Q0t QsJ Qf8 QacN QyV Qakq Q99 Qajj.
Import QVP QayW Qayb.

Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.

Import QayX.

Import Qaiw Qaza QaeW QazR QawS QhL.
Import Qe6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qeo QjQ.

Import Qfg.
Import Qph.
Import Qcj.
Import QagQ.

Import Q7f QamC QaoS Q7Z Qlr QkL QahZ Qlv Qje Qavm QHW Q6h QcO QlT Qfm QK9 QMY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcY.
Import Qcy.
Import QbT.
Import Qbh.
Import QmO.
Import QoQ.
Import QeH.
Import Qan.


Import QpU.
Import Qq5.


Import QZs.
Import QdJ.
Import Qar.
Import QZC.

Import QafW Qaxf Qaqc QafJ QaqB Qaom QaeD QPG QaeW Qf0 Qdy Qdb QaZ Qa8 QZE QaW QVx Q2E Q8j QXr Qnw Qgp.
Import Qk1.
Import Qms.
Import QbH.
Import QaN.
Import QTu.
 
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaNG QaXi Qau5 QaxB Qa4O QaFv QbZ0 QbQh.
 
Theorem YfJa input ctxt s0 k lower(x y p head:S)msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yb3 start(lower+1) ->
Ynu start(lower+1) ->Ygd start(lower+1) ->YhD start(lower+1) ->
setter_tables_from start(lower+1) ->Yh6 start lower ->
Yig start(lower+1) ->
reached QG.entry_call start driver head ->
reached QG.entry_call start Ycq x ->evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->
lower+1<=clock y ->lower+1<=clock head ->Q2E.Yajd start x p msg ->Ya4J start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
assert(TimeX:lower+1+1<=clock x).
{ destruct(YatS x y(proj1 Mx)StartRun)as(sn & mid & rv & Edge & _ & InitRun & _).
pose proof(YaN _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & _ & Tick)end.
pose proof(evaluate_clock _ _ _ _ InitRun)as B;change(clock mid<=clock x-1)in B;lia. }
destruct(YfI9 input ctxt s0 k lower x p msg D U P Systems Txs Rest TimeX Launch)
as(sc & c & child & bo & arr & pl & rows & n & bs & ws & tx & log & buf & dir & floor & fence & first & packet & stop & base & wide &
_ & _ & _ & Entry & Inc & Open & _ & _ & _ & Warm & Reads).
destruct Launch as(s & z & o & ls & rt & ch & t & w & lw & Rp & Prep & Txs0 & Store & Same & Snap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PX & _).
pose proof(Yamx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
destruct(YbEO input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child
D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs0 StartRun Head Cut Reads)as(Limit & Layout).
pose proof Open as(_ & _ & (_ & _ & _ & Links & _) & _).
exact(proj1(YbEN input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child
D U P Seeds Setters Auth Transfers At Rp Orders Open Warm Links Prep PX Store Same Snap Txs0 StartRun Head Cut CutH Limit Layout)).
Qed.
End QbUQ.

Module QbId.
 
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QjQ QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.


Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QTv Q4U.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.

Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo QjQ Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QjQ QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgj Qmp Qfm Qhq Qku Ql7 Qb2 QvS QwD QY QU QahM Qkq Qb7 Qdh QuC QvU Qan Qej QanD QCK QQn QeP Qk4 QcB QaM QQ QkF QpZ Qai Qfr Qkx Qfg Qeo QjQ QJ Qo4 Qqh Qw8 Qxd Qi1 QcY QN Qxj Qk8 Qih Qx5 QG Qsq QwP Qad QnM Qu4 Qju Q7Y QadW QFJ QqT QSO Qam Qbl QdZ Qae.
Import Qam5 QP6 QCk.
Import QN6.
Import Qms Qcx Qa8 QNW QiK.
Import QjU.
Import Qec.
Import QaqA QaqV Qarg QalK Q7x.
Import Q9I QAD.
Import QUw.
Import QZE.
Import QkB QNB Q3w QuD Qe6 Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.
Import Qab Qaa.
Import Qaj QaN.
Import Quh Qam1 QadH Qau Qc6 QbQ Qac Qxg Qmz QqV Q59 QbE Qaa5 QPM.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfm Qho QjJ Qh8 QiR QaK Qqr Qe6 Qfg Qeo QjQ Qag Qv0 QwT Quk Qs3 Qw5 Qxr.
Import QvV Qgd Qur.

Import QtY.
Import Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiV QjL QdA QjA QaH Qmz QnQ QbS Qo3 Qay Qdi.
Import QPZ Qsa QO0.

Import QyL Qaoh Qep Qano Qcc.

Import Qaoi.
Import Qaoj.
Import QsC.
Import Qxz.
Import QaW.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye QHk.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas Qcj QU QdI Qb7 Qk7 Qan Qbj QaE Qa5 QQ QaQ Qcy Qai QcO QeG QgK QeW Q4P QaiL QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qcl Qft QcY QaR QN Qih QG Qbh Qaz QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8.

Import QX1 Qa1.
Import QalI Qus.
Import Qalf Qaly Qamz Qale.
Import QdJ Qar QZs QlT Qdp.
Import Qajx Qam3.

Import QZC.
Import QaaV.
Import QMf.
Import QafG Q5v.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais.
Import Qah2 QcX Qad.
Import Q8z.
Import Qn2 Qmr Qaj1 Qlq QalJ.
Import QjU Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import Qje Qacv Qvw QZ6 QeX QlI Qcz Qjy QJ Qoq.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import QuQ.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import Qps QXr Qasb Q7f Q8j.
Import Qlo.
Import panSem.
Import QAr.
Import QmW.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.


Import QaBr Qps Qk1 Qajy QX6 Qec.
Import Q2E Q8j QaNG QbQm.
Import QLf.
Import QUZ.
Import QMw.
Import Qlz.
Import QaB5.
 
 
Import Qbg3 QbUQ.
 
Lemma Ye2e input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start lower ->YhD start(lower+1) ->
setter_tables_from start(lower+1) ->Yh6 start lower ->
Yig start(lower+1) ->
Ygd start(lower+1) ->YqG start lower.
Proof.
intros D start U P Seeds Rest Setters Auth Transfers Txs.
destruct(YcH _ _ _ U P)as(Up & Pp).
pose proof(YAv input ctxt s0 k lower D U P Seeds)as Systems.
assert(Seeds1:Yb3 start(lower+1))by(intros high H;apply Seeds;lia).
apply Yj11;intros head At Time Undone.
destruct(Yi1z input ctxt s0 k lower head D Up Pp Setters Auth Transfers At Time Undone)
as[Here|(x & y & p & msg & Rx & Run & Eq & Rp & Tx & Ty & Cases)];[exact Here|].
destruct Cases as[C|[I|(sys & b & first & Rs & _ & Ts & B & First & Later & Packet)]].
- exact(YfJa input ctxt s0 k lower x y p head msg D Up Pp Seeds1 Systems Txs Rest Setters Auth Transfers At Rx Run Eq Ty Time C).
- destruct(YgvB input ctxt s0 k lower x y p head msg D Up Pp Seeds1 Systems Txs Rest Setters Auth Transfers At Rx Run Eq Ty Time I)
as(child & bo & arr & pl & rows & n & bs & ws & key & tx & log & buf & dir & floor & fence & first & packet & stop & _ & _ & (Here & _) & _).
exact Here.
- exact(Packet(YbI7 input ctxt s0 k lower D Up Pp Systems Txs sys b first Rs Ts B First Later)).
Qed.
End QbId.

Module Qb53.
Import Qas.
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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.

Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.

Import QgD QGh Qpz Q3j QhC Qdm Qb2 QadT QY QT QmV QU QbH Qdh Qeh Qel QyP Qiu Qv2 QuV Qdu QZ Qap QaJ QaF Qak QaE Qaj QaN Qqp Q36 QbK QaV Qa4x QQ QaQ Qdy Qcy Qasb Q7f Q2E QXr Qnb QAl Qri Qab Qai QbAq QhJ QdW QkT Qeo QjQ QbOa QJ Qac Qag QmW Qa7i QzK Qcl Qft Qaa QN QY3 QG Qnt QH2 Qlo QbJE QmS QfA Qfa Qpo Qpr Qam Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Theorem YlT3 input ctxt s0 k x y head ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycq x ->reached QG.entry_call start Yavm head ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yj x ev 112=panSem.Word msg ->Yj x msg 136=panSem.Word(n2w 0) ->
evaluate(Qcl.start_call,x)=(None,y) ->Yx head=Yx y ->YWZ head.
Proof.
intros D start Site At Ev Cur Fr Floor Gap Ptr Flag0 Call End.
assert(Quiet:YiL x msg)by(exists(n2w 0);split;[exact Flag0|now left]).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj Code(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(YeD input ctxt s0 k QG.entry_call Ycq x(strlit "evm_empty")D Site(or_introl eq_refl))as Empty.
assert(Tick:clock x<>0).
{ intros Zero;pose proof Call as T;rewrite evaluate_eqn in T;cbn[Qcl.start_call evaluate_body extra.OPT_MMAP]in T.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in T;[|discriminate T];rewrite Zero in T;discriminate T. }
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in Body.
assert(Inside:reached QG.entry_call start(Yh guestFn_frame_start)en).
{ assert(Enter:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh)by(exists[];auto).
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter)). }
set(a:=(rec+n2w 24)%w:word 64).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Offset:w2n a=w2n rec+24)by(unfold a;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Away:Yen ev rec a).
{ split;[intros i I E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia)|intro E];
apply(f_equal w2n)in E;rewrite Offset,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Protected:forall u t r,reached(Yh guestFn_frame_start)en prologue u ->Yl u=Yl en ->
evaluate(prologue,u)=(r,t) ->Yaf r ->memory t a=memory u a).
{ intros u t r Visit E Run Flow;apply(YdAR input ctxt s0 k u ev msg a r t D
(Yn _ _ _ _ _ _ Inside Visit));try assumption.
- rewrite(f_equal globals E:globals u=globals en);exact Ev.
- lia.
- left;lia.
- unfold Yj;rewrite(f_equal memory E:memory u=memory en);exact Ptr.
- change(YiL(Yl u)msg);rewrite E;exact Quiet. }
destruct(YYN en z ev rec a ret Mx Empty Ev Cur Fr Gap Away Protected Body)as(Cz & Word).
pose proof(YlBS en z ev msg ret(proj1 Mx)Ev Ptr Flag0 Body)as Count.
destruct(YktG _ _ Code Site)as(w & Val & Size).
assert(Data:memaddrs x a /\memory x a=panSem.Word w).
{ unfold Ya7 in Val;cbn[eval]in Val;rewrite(Ydy x _ _ _ Cur)in Val.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Val;fold a in Val.
destruct(classical_dec _)as[Dom|Out]in Val;[|discriminate Val].
destruct(memory x a)eqn:Cell in Val;try discriminate Val;injection Val as <-;exact(conj Dom Cell). }
destruct Data as(Dom & Cell);right;exists w;pose proof(f_equal snd End:globals head=globals z)as G.
split;[|rewrite G,Count;exact Size].
apply(YNt head _ a _);[apply Ydy;now rewrite G|rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mx);exact Dom|].
rewrite(f_equal fst End:memory head=memory z),Word;exact Cell.
Qed.

 
Theorem YltK input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->lower<=clock head ->
exists x y p child msg,reached QG.entry_call start Ycq x /\evaluate(Qcl.start_call,x)=(None,y) /\
Yl head=Yl y /\reached QG.entry_call start Yax p /\lower<=clock x /\lower<=clock y /\
(Q2E.Yajd start x p msg \/
Q2E.Yaoe start x p msg \/
(exists sys sc,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 sc /\Ya sc(strlit "m")msg /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax p /\lower<=clock sys /\
(Yalz start sys ->YD x child /\Yj x child 112=panSem.Word msg /\Yj x msg 136=panSem.Word(n2w 0)))).
Proof.
intros D start U P At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YepU start head(proj1 M)At)as(x & y & Rx & Run & Eq & Tx & Ty).
destruct(Yc2d input ctxt s0 k x lower D U P Rx)
as(p & s & o & child & t & msg & Rp & Prep & Txs & (z & Store & Same & (snap & Snap)) & Ro & Msg & Ep & Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists x,y,p,child,msg;split;[exact Rx|split;[exact Run|split;[exact Eq|split;[exact Rp|split;[lia|split;[lia|]]]]]].
destruct Cases as[C|[I|(sc & Rc & Mc & Tpc & ScP & Lay)]];[now left|now(right;left)|right;right].
destruct(YdAX input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys & ready & Rs & Rr & Fr & _).
pose proof(Yn _ _ _ _ _ _ Rr(Yd3 _ _ _ _ _ Fr))as Rsc.
pose proof(Yn _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(YaH _ _ _ _ Child)as Tps.
exists sys,sc;split;[exact Rs|split;[exact Rsc|split;[exact Mc|split;[exact Child|split;[lia|]]]]].
intros(bo & arr & pl & rows & n & bs & cell & Cat & Cache & Lo & CellFit & Paid).
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)
as(fence & first & te & tab & ak & Facts & TabLow & TabGap & Layout & _ & Link & Handle & Links & tx & log & buf & EndTx & J & KB &
world & item & Work & Origin & Cached & Pl & Gap & Group & Gaps & Prefix & KeepP & To24 & Packet & FirstEq & TsSc & Rollback & LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab0 & _ & _ & _ & _ & Eq0 & End & _).
unfold Yj in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(U1:YC QG.entry_call start(lower+1))
by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
destruct(YabL start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(YeSB input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target & Name & TLow & THigh & Field & Word).
destruct(YdMX input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first
D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)
as(Ks & Flag & Choice & Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec & Ev & rec & Cur & RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yaxq input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1 & Cur1 & Bottom & Top).
rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(YOm p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YOm p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydy;rewrite Gz;exact Key).
destruct(YbE _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Store)as(_ & Gs).
pose proof Rec as(_ & RTop & _);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in *.
split;[unfold YD;rewrite Gs,Gz;exact KeyEv|].
split.
- transitivity(Yj s child 112);[|exact Ks].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yj s msg 136);[|exact Flag].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.

 
Definition YcVE(start:state 64 HostMemory.HostMemory)(cut:N):Prop:=
forall sys b first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->cut<=clock sys ->
reached QG.entry_call start YaW b ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first ->
Y0G Yk9 b YqL first sys ->Yalz start sys.
Definition YfaH(start:state 64 HostMemory.HostMemory)(cut:N):Prop:=
forall head x y p msg,reached QG.entry_call start driver head ->cut<=clock head ->YpH head ->
reached QG.entry_call start Ycq x ->evaluate(Qcl.start_call,x)=(None,y) ->Yl head=Yl y ->
reached QG.entry_call start Yax p ->cut<=clock x ->cut<=clock y ->
(Q2E.Yajd start x p msg \/Q2E.Yaoe start x p msg) ->Ya4J start head.

Lemma YgyM(start s:state 64 HostMemory.HostMemory)child:
Ya4J start s ->YD s child ->Y1n(dec_clock(YcY s))child.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first & packet & stop & owns & Facts)Ev.
cbv zeta in Facts.
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & Bounds & _ & _ & _ & _ & Ml & _ & _ & _ & _ & _ & Protected & _ & _ & _ & ((_ & Links) & _) & _).
destruct Protected as((Bank & _) & _ & _ & _ & Chains).
destruct Bank as(ev & rec & tail & root & stack & Ex & _ & Ch & _).
pose proof Ex as((Ev0 & Cur0 & _) & _ & (ev1 & rec1 & Act1 & _ & Fr1 & _)).
change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Ev0;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev1))in Act1.
unfold YD in Ev;rewrite Ev in Ev0,Act1;injection Ev0 as <-;injection Act1 as <-.
destruct(Chains child rec tail(conj Ev(conj Cur0 Ch)))as(_ & _ & _ & address & lo & prior & _ & Live & _).
pose proof(YU7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior Live)as L.
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
split;[exact(Yb8 s(dec_clock(YcY s))eq_refl Links)|split;[exact Bounds|split;[|split;[exact Fr1|exact(Ml child Ev)]]]].
exact(Y6v(YcY s)(dec_clock(YcY s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
Qed.

Theorem YfaJ input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
setter_tables_from start(cut+1) ->Yh6 start cut ->
YcVE start cut ->YfaH start cut ->YdaR start cut.
Proof.
intros D start U P Setters Auth Later Packets s child At Time Done Root Ev Busy.
destruct(YltK input ctxt s0 k s cut D U P At ltac:(lia))as(x & y & p & kid & msg & Rx & Run & Eq & Rp & Tx & Ty & Cases).
destruct Cases as[C|[O|(sys & sc & Rs & _ & _ & _ & Ts & Flag)]].
- exact(YgyM start s child(Packets s x y p msg At ltac:(lia)Done Rx Run Eq Rp Tx Ty(or_introl C))Ev).
- exact(YgyM start s child(Packets s x y p msg At ltac:(lia)Done Rx Run Eq Rp Tx Ty(or_intror O))Ev).
- exfalso;apply Busy.
destruct(YbUh input ctxt s0 k sys cut D U P Rs Ts)as(b & first & B & First & _ & Ready & Next).
assert(Entry:Yalz start sys)by(destruct Next as[<-|N0];[exact Ready|exact(Later sys b first Rs Ts B First N0)]).
destruct(Flag Entry)as(Act & Link & Zero).
destruct(YaQp input ctxt s0 k x cut D U P Setters(proj1 Auth)Tx Rx)as(ev & rec & (E & Cur & _) & Gap & _ & Fr & Floor).
unfold YD in Act;rewrite Act in E;injection E as <-.
assert(MG:Yx s=Yx y)by(change(Yx(Yl s)=Yx y);rewrite Eq;reflexivity).
pose proof(YlT3 input ctxt s0 k x y s kid rec msg D Rx At Act Cur Fr Floor Gap Link Zero Run MG)as Same.
exact Same.
Qed.
End Qb53.

Module Qcm2.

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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.

Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.

Import Qpz Q3j Qqx QadT QCT QbUQ Qk1 QaNG QaBr QAl Qb53 QAr Qai Qeo QjQ QJ QmW Qa7i QzK Qec QN QG Qfa Qpo Qms.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 



Theorem YfaI input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Yb3 start(lower+1) ->
Ynu start(lower+1) ->Ygd start(lower+1) ->YhD start(lower+1) ->
setter_tables_from start(lower+1) ->Yh6 start lower ->
Yig start(lower+1) ->
YfaH start(lower+1).
Proof.
intros D start U P Seeds Systems Txs Pack Setters Auth Transfers head x y p msg At Th _ Rx Run Eq _ _ Ty[C|O].
- exact(YfJa input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Pack Setters Auth Transfers At Rx Run Eq Ty Th C).
- destruct(YgvB input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Pack Setters Auth Transfers At Rx Run Eq Ty Th O)
as(child & bo & arr & pl & rows & n & bs & ws & key & tx & log & buf & dir & floor & fence & first & packet & stop & _ & _ & (Packet & _) & _).
exact Packet.
Qed.

 
End Qcm2.

Module QcOG.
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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.

Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.

Import Qkm QAl QTe Qb53 QAr Qai Qeo QjQ QJ QmW Qa7i QzK QN QG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Theorem YkTr input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1+1) ->Yh6 start(cut+1) ->Yig start(cut+1) ->
Ymi start(cut+1) ->YTL start(cut+1) ->
YbKN start(cut+1+1) ->YcVE start(cut+1+1) ->YfaH start(cut+1+1) ->
YTL start cut.
Proof.
intros D start U P Setters Auth Sites Warm Above Open Later Packets.
assert(U2:YC QG.entry_call start(cut+1+1))
by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P2:YB QG.entry_call start(cut+1+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
pose proof(Yn2 start(cut+1) (cut+1+1)ltac:(lia)Auth)as Au.
assert(Roots:YUu start(cut+1))
by(intros s Late At;exact(YIE input ctxt s0 k(cut+1)D Setters(proj1 Auth)Sites U P s ltac:(lia)At)).
exact(YkTp input ctxt s0 k cut D U P Roots Warm Above Open
(YfaJ input ctxt s0 k(cut+1+1)D U2 P2(YiU _ _ Setters)Au Later Packets)).
Qed.
End QcOG.

Module QbUR.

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
Import pan_commonProps.
Import SourceSemantics Parameters.
Import words alignment.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import panProps.
Import Lia.

Import Base.
Import finite_map alist.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import panSem.

Import Qkm Qqx QadT Qbg3 QX6 Qk1 QbId QTe QCN Qcm2 Qb53 QcOG QAr Qai Qeo QjQ QJ QIR QmW Qa7i QzK Qqb Qec QN QG Qfa Qpo Qms.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Theorem YkTq input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1+1) ->Yh6 start(cut+1) ->Yig start(cut+1) ->
Yig start(cut+1+1) ->
Yb3 start(cut+1) ->YhD start(cut+1+1) ->Ygd start(cut+1+1) ->
Ypu start(cut+1) ->Ymi start(cut+1) ->YTL start(cut+1) ->YTL start cut.
Proof.
intros D start U P Setters Auth Sites Transfers Seeds Pack Txs Meter Warm Above.
assert(U2:YC QG.entry_call start(cut+1+1))
by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P2:YB QG.entry_call start(cut+1+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Seeds2:Yb3 start(cut+1+1))by(intros h B;exact(Seeds h ltac:(lia))).
pose proof(YAv input ctxt s0 k(cut+1)D U P Seeds)as Systems.
pose proof(Ye2e input ctxt s0 k(cut+1)D U P Seeds Pack Setters Auth Transfers Txs)as Heads.
assert(Later:YcVE start(cut+1+1)).
{ intros sys b first Rs Time B First Next.
exact(proj1(YbI7 input ctxt s0 k(cut+1)D U2 P2 Systems Txs sys b first Rs Time B First Next)). }
exact(YkTr input ctxt s0 k cut D U P Setters Auth Sites Warm Above
(YbhL input ctxt s0 k(cut+1)D U P Seeds Heads Meter)Later
(YfaI input ctxt s0 k(cut+1)D U2 P2 Seeds2 Systems Txs Pack Setters Auth Transfers)).
Qed.
End QbUR.

Module QbZ7.

Import Qux Qah Qcr Qeh Qel Qk7 Qce QZ QmT QaE QbQ Qph Qtu QjD QtT QbK QaV QbZ QaQ QlO QaH Qbq QhN QrU Qe6 Qtz QeG QoE QiU Qn1 Qaa Qay Qet QsB QmS QhH QtK Qam Qav.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import extra.
Import Qac QO6 Q3B Qbg.
Import Qfg QcY QrV Qeo Qxx QkO.
Import QYb Q2O QZ QWv QMC QMk Qc5 Qbv QbU Qaa QrW QpM QAV Qah Qce QJh QaE Qa7 Qau.
Import Qdd.
Import Qph.
Import Qe6 QXt QtK.
Import ffi.
Import lemmas.
Import QBa QvX.
Import Qrd QwK Qak Qca QaC.
Import QH6 Qun QfD.
Import QcW Qs4 QcZ.
Import Qa7 QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QiV.
Import ProtectedGlobal Qdu QHd QGL.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF.
Import QJ5 QAA QwQ QdW QeO Qag.
Import Qs9 Qq1.
Import Qcl Qav Qeh Qbl Qaf.
Import Qaj Qam.
Import Qah.
Import QhY QWu Qayg Qajm QbD Qeq.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft.
Import Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qaa.
Import QKw QvR QboG Qwj QKQ Qdb QLB QbH.
Import QAf Qdy QdH QbB Qa8J QbuL Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Import Qbj6.
Import QeG QhH Qbt QA3.
Import QQ8 QbtG QdC QcB Qai Qbxv Qau.
Import Qa8 QbLg Qjw QNW Q4C.
Import QbLh QoE QiH QbLi.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qkc Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw Qbj.
Import SourceSemantics.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import Qku QMG QlO Qmh QWo QCC QcW.
Import Qaos QML Qgg QaN.
Import QeG QBe Qwn Qdr Qks QaX Qaw.
Import QaoB Qn1 Qbe Qcv QiU.
Import QbZ.
Import Qa3.
Import Q41 QZ4 QXv Qv5 Qko Qao QkG.
Import Qcw QaF QaW Qay.
Import QDE QatA QaPf QY QT Qah Qa2 QeO Qel QfF Qce Qj7 QbF Qap Qf7 Qak QaE QaNn QbK QaV Qbr QQ QqM Qab QhN QaVe Q8t QdW Q07 QVj Q06 QkT Qaf QJ Qbv Qac Qag Qd1 Qaa QN QG Qaer QmS QwQ QhH Qad Qam.
Import Qb33 Qbgr QbpQ QZ QgS Qbh.
Import Qo6.
Import QKo.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7H Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc Qce Qah Qap QG Qaa Qh7.
Import QQs QaVe Qbt1 Qbzl QbGr QbJK QbXC.
Import Qbgr QbpQ Qca6 Qca7 Qca8 Qca9 Qcba.
Import QhN Qnp QaL QtL Qbv Qyb Qbe Qcv Qag Ql1 SiteEm Qbr QaV QJ Qaf QN QT Qcr Qao.
Import Qcbb QbP5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbZP QAr.
Local Opaque evaluate Yi guestAst.
End QbZ7.

Module Qb54.
Import QZ Qakx.

Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import Qaa.

Import QaN QAf Q6M QAz QbFt QbvM Qq2.
Import QvR Qfo.

Import QbH QLB.
Import Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak Qbc QQ QpQ Qbt QbD.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2 Qbl QLm.
Import QKQ Qakx Qsi QZ.
Import Qa8J QvR QAf.
Import Qb5z Qai.

Import Qa8.
Import Qbj6 QNW.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.

Import QaA1.
Import QT QN QaUp QQ Q22 QqN Qqt Qaj Qau QdC QcB QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS Q2W.

Import Q4C QaXL Qji Qlg Qq1 QA3 Qai Qq4 Qaa QJ QaQ QbK.
Import Qjw Qcc Qek Qbh.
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
Import QBa QbV QvX.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import Parameters.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Import QaQ Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qbw Qaa.
Import QKw QvR QboG Qwj QKQ Qdb QLB QbH.
Import QAf Qdy QdH QbB Qa8J QbuL Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Import Qbj6.
Import QeG QhH Qbt QA3.
Import QQ8 QbtG QdC QcB Qai Qbxv Qau.
Import Qa8 QU QbLg Qjw QNW Q4C.
Import QbLh QoE QiH QbLi.
Import QbP5 Qph Qe6 Qfg Qeo.
Import QbdQ QPn Qb4N QbZP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QPF QAr QbZ7.
Local Opaque evaluate Yi guestAst.
End Qb54.

Module QbUS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qg6 QaBo QaTU Qeu Qng QaT.
Import QcC.
Import Qas Qwg QaR3 QaZ QdN Qf0 Qdy QdW Qac Qcl Qa8 QrV Qa0j Qbcq.
Import QaSF Qbiu.
Import QaUH Qbuv Qfm QkT QSL Qeg Qaq Qar.
Import Qbxk.
Import Qbz9 Qbuw QbAa.
Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.
Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.
Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.

Import Qe6 Qq5 QpU.
Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.
Import QaY3.
Import Qa0k QYT QvR.
Import Qa1g.
Import alignment.
Import Qa12 Qa1h QbHk QNW QaT Qeu Qng Qg6 Qad.
Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qfm Qkm QaBo Qa0k QaW7 QCK QaVu QaSF QaR3 QaTU Qa1g Qa12 QaB0 QaUH QaY3 QaR2 QZr QaUG Qe6 Qfg Qeo QN QYT Qxj QaCP QG QaP7 QaP8 QaFW QaMt Qms Qayz.
Import Qa13 QEz Qa7d.
Import QQ Qaj Qawd Qau Qai.
Import QM3 QdH QhJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 



 



 
End QbUS.

Module QdNB.
Import Qu5.
Import QaAV Qa7v Qaya Qadz Qady.
Import QaM5.
Import Qby.
Import QaZc QiK Qht Qck QaD.
Import Qao Qns Qalh Qalz Q7n QaV QJ Qag Qft.
Import Qa7x Qa29.
Import QauU QgD.
Import QTE.
Import Q1o.
Import QMY QIR Qh5 QaG.
Import Qa8M Qafm QuV QMA QAE QdH QaQ QcC QrF QaE Qas.
Import QaXg.
Import QpP.
Import Qih.
Import Qa53.
Import QaIa.
Import QdZ Qan Qaz.
Import QyY QDL QaEm QAw.
Import Qrk.
Import QOS.
Import QL5.
Import QPE QCc.
Import QdI.
Import Qec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qft QdE Qfc Qa8 QaQ QaDL QhK Qic QaR QhX Qv9 QaA QbC Qas QgA Qad QsS Q4L QY Qab QZ Qbo QfG Qae Qai Qcx Qaj QT QN QU.
Import QaO Qar Qbm QaG Qbf Qkj QcU.
Open Scope N_scope.
Import HostMemory.
Import Qagy QMb Qno Qtf Qa51 Qah Qmd Qax Qb7.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynx Ycl=true.
Proof. vm_compute;reflexivity. Qed.
Import QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qas QY QU QdI QbC Qiu QP3 Qaj QQ Qdv QMq QmN QRh Qbt Qwk QOS QQR QPm Qab Qai QJ QOp QHq QV5 QPN QIy QgA QhK QcP Qa8 QN QG Qaz Qad QiK QD6 QrE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QUf Qh5 Qah Qba QgF QeH QGI QaR.
Import alignment.
Import HostMemory.
Import QVg QeW Qzg QCA Qno QRP Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG Qaf Qaa Qac QU Qbt QeK Qwk QaEa Qh5 Qbb3 QaA QaR QcP QbC Qdv Qi9 Qas Qrk Qsw QhX Qv9 QfG Qck Qbn Qfy Qb5 QaL Qbo Qad QJ Qaz QaD QY Qly QiK Qrw QaQ Qb7.
Import QgA QZ Qby QaW Qaj Qa8.
Import QQ Qab Qam Qae Qde.
Import QbaS Qic.
Import Qaq QbM.
Open Scope N_scope.
Import Qbcx Qtf Qaua QaBj QaG9 QEM QyV QL5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qas QY QU QdI QbC Qiu QP3 Qaj QQ Qdv QMq QmN QRh Qbt Qwk QOS QQR QPm Qab Qai QJ QOp QHq QV5 QPN QIy QgA QhK QcP Qa8 QN QG Qaz Qad QiK QD6 QrE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QUf Qh5 Qah Qba QgF QeH QGI QaR.
Import alignment.
Import HostMemory.
Import QVg QeW Qzg QCA Qno QRP Qan.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QyV QbM QjN QY Qah QU QbC QhX QNI QaZ QaM QQ Qi9 Qdv Qf0 Qnc Qbt QtI QJ Qac QcP QaR QN Qad Qbo Qbl Qsw Qae Qsi QzB QZp QahH.
Open Scope N_scope.

Import Qa9s.
Import Qa1P.
Import Qalr.
Import QaA.
Import Qafu.
Import QbA.
Import Qmc.
Import Qj4.
Import Qau.
Import QA5.
Import Qe4.
Import QjN.
Import Qkj.
Import Qbo Qae QZ.
Import Qad.
Import QOk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmN Qre QtI QmU QaZ Qdb QY.
Import QbX QgJ QMu Qa2 Qab.
Import QaDL.
Local Opaque evaluate Yi.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QcN Qa8.
Import Qdy QbB QmU QaN.
Local Opaque Yi guestAst evaluate.
Import QCy.
Import QaA.
Import QaQ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbB QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaI.
Import lemmas.
Import QY Qan.
Import alignment.
Import QmN.
Import Qft Qfc.
Import Qkj Qa6.
Import QhJ.
Import Qcl QeG.
Import extra.
Import option.
Import QcD.
Import QaJ QhL QaF.
Import asm.
Import list.
Import alist.
Import Qwg.
Import QmD Q8I.
Import Q7v.
Import Qaci.
Import QhG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcl QaQ QG Qag.
Import asm.
Import QhL Qak QU.
Import QhG.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QkD QeG Qwg QcB.
Import QhG Qad4 Qak QaJ QaF QhJ.
Import Qaci.
Import QaQ.

Import Qc2.
Import QbB.

Import QaU Qao.
Import QbD.


Import Qcl.
Import Qch.
Import Qf0.

Import QdE.


Import Qkj.
Import QhL.


Import QDD.
Import QbA.
Import Q8o.

Import QmU Qadh Q8I.
Import QZ.
Import Qbo QaA.
Import Qaz.
Import QaW.
Import QN QT QJ Qaf Qah Qbt QU.
Import QG Qag QQ.
Import Qaa QbH QaZ Qa8 Qad Qae.
Import Qab Qaj Qbb QaO.
Import QdD.
Import Qau QY Qan Qc8.
Import QaN.
Import Qaw.
Import Qb2.
Import Qdm Qdh Qac.
Import Qa9 Qar Qb4.
Import QaT.
Import Qb5 Qbn.
Import QbX.
Import QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx.
Import QgJ Qxw.
Import QMu QQg QRl QA0 Qdy.
Import QmN QLi Q9m Qo8.
Import Q7R Qft Qfc.
Import Qa2.
Import Qas Qi9.
Import QCt.
Import QfD.
Import Qnc.
Import QtI.
Import Qsi.
Import Qcj QaeH.

Import Qrw.
Import Q36.
Import Qaep.
Import ffi.


Import QBs.







Import QaW.
Import Qbt.

Import Qaa QbH QaZ Qad Qae.
Import Qaj Qbb QaO.
Import QdD.
Import Qau QY.

Import Qaw.
Import Qb2.
Import Qac.
Import Qaz.
Import Qa9 Qar Qb4.
Import QaT.
Import Qb5 QjX.
Import QFq.


Import Qc1.
Import QI9 QhW Qbn QbX.
Import QKt QQZ.

Import Qah.
Import Qba QQ.
Import Qab.
Import Qan Qc8.
Import Qdm Qdh Qej.
Import Qir.
Import Qb7 Qas.
Import QanZ QaF7.


Import Qax Qao Qch Qcl QaQ Qeh Qam.
Import QcR QhL Qak.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QcN Qa8.
Import Qdy QbB QmU.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import Qdw QbO QkR QG.
Import Qk0 QcA Qbw.
Import Qaho QaQt QaW4 QAf QaN.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaQ QG Qag.
Import asm.
Import QU.
Import QfD Qc2.
Import QbB.
Import Qaf.
Import Parameters.
Import QaU QaZ Qa8 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD.
Import Qdy.
Import Qft.
Import Qcl.
Import extra.
Import option.
Import list.
Import Qch.
Import Qf0.

Import QdE.
Import Qai.
Import QY.
Import QmN.
Import Qfc.
Import Qkj.
Import QhL.


Import QDD.
Import QbA.
Import Q8o.

Import QmU Qdy Qadh Q8I Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QhK QaA QcP Qsw Qrk Qbt QeK Qde Qi9 QgF QbR QqA Qm8 QaU Qbk QG QJ QQ Qau Qaa Qaj QaN Qai QU Qaw Qae Qac QY QiK Qly Qfy Qas QZ Qab Qa6 QaD Qa8 Qaz Qew QN QT Qaf Qb7 QgA QhW Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaho Qdy Qf0 QaZ QPm QhK.
Import QJ Qaf.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QMH Qb2 QT Qb7 Qai QJ QeW Qaa QN QG Qlz.
Import words.
Import Q67 Qaby QpX Qrw.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 Qb2 QvS QwD QY QahM Qkq Qb7 Qdh QuC QvU Qej QanD QCK QQn QeP Qk4 QcB QaM QkF QpZ Qfr Qkx Qo4 Qqh Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP Qad QnM Qu4 Qju Q7Y QadW QFJ QqT QSO Qam Qbl.
Import Qam5 QP6 QCk.
Import QN6.
Import Qms Qa8 QNW QiK.


Import QaqA QaqV Qarg QalK Q7x.
Import Q9I QAD.
Import QUw.
Import QZE.
Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 Qau QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qas Qcj Qh8 QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo Qag Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr QkL Qlr Qlv QcU QcY QaR QN Qih QG Qaz QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi Qcx.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qje Qacv Qvw QZ6 QeX QlI Qcz Qjy QJ Qoq.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import QuQ.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import panSem.
Import QEd QazF QET Qhi Qb4 Q6h Q7Z Qje QkL Qlv QcU Qih QMI Qlz Qg6 QadT QgF Qps QXr Qasb Qag1 QX3.
Import QaQ Qb2.
Import Q7f.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QaB Qax3 Qaw9 Qaws Qdm QVe Qb2 Qafj Qb0 QT Qah QU QahM Qb7 Qdh Qau QKS QJO QpB Qtp Qan QJe Qaj QaN QvY Qej Qba Qb4 Qaxa QQ Q2j QLf QpZ Qab Qai Qaf QJ Qo4 Qac Qqh QZ3 Qaa QN QG Qaz Qby Qagm QadW QSO Qam Qlz.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y QGI Qan6 Qms Qaok QY QiK QNW Qa8.
Import Qzg Qap8 Qarh QeW.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw QAS Q8j.
Import panSem.
Import Qps QXr Qasb Q7f Q8j.
Import QUZ QMw QaFs QaB5 QaBr.
Import Qlo.
Import panSem.
Import panSem.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
Import Qbd.
Import Qaz.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qb4.
Import Qgh.


Import Qcs.


Import QKt.
Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq.
Import panSem.
Import QtG Qab7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QafC.
Import QakK Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Local Opaque evaluate.
Import QWj Q7x Qms QCA QTu Qawd QNW Qzg QpZ QaaC Qxb QiK Qam Qaok Qam5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qawd QaOP Qau Qaj QaBo QQ Qai QJ QbW Q64 QvH Qa8 QQ3 QN QG QaO QaP7 QaP8 QaFW QaMt Qms QaT QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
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
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjX Qaz.















Import Qc1.











Import QbD QNJ Qir Qpo Qpr QI8.
Import Qwx.
Import Qxw.
Import QA0 Qdy.
Import QaW QBs Qui.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Q3v Qarp Qat0.
Local Opaque Yi guestAst.
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YqV Yjo=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)YfI=true.
Proof. vm_compute;reflexivity. Qed.
Import QbM Qmr Qva QaVx QcP QzB QZp.
Import Q7u QadP QyV QaG9.
Import QcC Qadd QaJZ Qage.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfI)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfI)[strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QtM QZw QaeD QaqB.
Import QTE QX2 QaBo QaFW Qms Qawd Qa7d QIy.
Open Scope N_scope.
Import QPG QlT Qcj Q8o.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZB.

Import Qaxf QaZl Q2E.
Import QMJ QBS QOH QMq QCk QcU QbUs QbHU QbuY QaKQ Qno QaC8 QHW QcQ QJX Qtf Q99.
Import QSY.
Import QRz.
Import Qof.
Import QtM QbLs QbLt QbA3 QbQc QbQb QbLu QbH6 QbLv QbxR QbA4 QbA5 Qbsz QbQd QbQe QbQf QbcA QbQg QbEm.
Import Qatq QaJs QafW Qgp Qlq Qmr Qn2 QlT.
Import QatS QalI QafJ.
Local Example deploy_index_check:keeps_key(Yae false)no_builder_init(Yh guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qau5.

 
Theorem YidS input ctxt s0 k cut(sc mid c midd:S)els lsd rtd val msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
(forall m0,Ya sc(strlit "m")m0 ->Ybx sc m0) ->
(exists tx dir,FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals sc)(strlit "bal_accounts")=Some(ValWord dir) /\
forall t,later_words sc t ->YdE t dir(YcO(YhE t)tx)) ->
YaOT start sc cut ->Y4o sc ->Yau sc ->YJg sc ->
reached QG.entry_call start Ydd sc ->
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->
let e:=set_locals els(dec_clock sc)in
follows_route YqV Yjo e YdI mid ->follows_route[seq_first;conditional_yes]YdI mid create_branch mid ->Ya mid(strlit "msg")msg ->
let en:=set_locals lsd(dec_clock mid)in
QJ.entry_call mid(strlit "account_deployable")YI9(Yh guestFn_account_deployable)lsd rtd ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),midd) ->cut+1+1<=clock midd ->
reached create_branch mid QcQ.creation_body c ->Yl c=Yl midd ->Ya c(strlit "msg")msg ->
exists bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base,
YL6 start(cut+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base /\
(forall a,YA msg 176 a ->memory c a=memory sc a).
Proof.
intros D start U P WarmSc AreaSc Facts Reserve SiteLinks FeeSite Rsc Enter e Steps1 Pick Mw en EnterD RunD Time DC Same Mc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(Yd3 _ _ _ _ _ Steps1)as VisitMid.
pose proof(Yd3 _ _ _ _ _ Pick)as ToBranch.
pose proof(Yn _ _ _ _ _ _ At VisitMid)as Rmid.
pose proof(Yn _ _ _ _ _ _ Rmid ToBranch)as Rbranch.
assert(ToDep:reached create_branch mid(Yh guestFn_account_deployable)en)
by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]).
pose proof(Yn _ _ _ _ _ _ Rbranch ToDep)as Ren.
pose proof(YaH _ _ _ _ ToDep)as Tw.
pose proof(evaluate_clock _ _ _ _ RunD)as Td.
pose proof(YaH _ _ _ _ VisitMid)as Te.
assert(Tsc:cut+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
destruct Facts as(en0 & b & bo & arr & pl & rows & n & bs & ws & Ren0 & Path0 & Rb & Pl & CatB & Places & SpBs & KeyBo & St & Indexed & CacheSc & Packet & Fee & _ & _).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en0 M Ren0)as(init0 & _ & _ & _ & _ & _ & Seen & ToEn & _).
destruct(YNz start init0 M Seen)as(b3 & Atb & ToLoop).
pose proof(YfZ start b b3(proj1 M)Rb Atb)as <-.
pose proof(YaH _ _ _ _ Path0).
pose proof(YaH _ _ _ _ ToEn).
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ ToLoop));lia. }
destruct(YqQ input ctxt s0 k b(cut+1)D U P Tb Rb)as(pl0 & _ & _ & _ & _ & Nib & SpPl & Pl0 & _).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E)).
subst pl0.
pose proof(YDa input ctxt s0 k b(cut+1)pl D U P Rb Tb Pl)as Digit.
assert(PlBs:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 CatB)))).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_ & (idx & hx & k0 & lg & ow & tb & _ & _ & _ & _ & _ & _ & _ & BA & _) & _);lia).
assert(KeyLo:w2n(YE bs)<=w2n bo)by lia.
destruct Fee as(Inv & Env & _).
destruct Env as
((tx & log & buf & dir & floor & fence & e0 & ToE & ToSite & Fence & J & B & Buf & Floor & Group & Scan & Seed & Install &
msg0 & first & Named & Warm & Regular & SenderRegion & Empty & ptr & Target & Dest & Safe) & Position).
set(base:=YOL(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr).
destruct(Install msg0 first Warm)as(Tables & Cold & Storage0).
pose proof(Yakf sc bs tx msg0 fence first _ _ bo arr KeyLo BoArr0 Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields0:YagS sc bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first)
by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yaxp input ctxt s0 k(cut+1)bo arr pl rows n bs ws sc els
msg0 ptr tx log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(cut+1<=clock e);lia)Inv Fields0)as Layout.
destruct Reserve as(bs0 & tx0 & msg1 & f0 & ft0 & key & Bs0 & Ts0 & Msg0 & Sender & SendCell & Reg).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Ts in Ts0;injection Ts0 as <-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as <-.
set(owns0:=Yazo base key).
assert(Full:YaR sc bs tx msg0 fence first owns0)
by exact(YaTk sc bs tx msg0 fence first f0 ft0 base key Tables Reg).
pose proof(Yaun e bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first
(Yakr _ _ _ _ _ _ _ sc e(path_mapped _ _ _ _ M Rsc)eq_refl Inv)Layout)as Journal.
destruct Packet as(env & pl1 & rs1 & n1 & bo1 & arr1 & tx1 & log1 & buf1 & Via & T0 & J0 & Earlier).
rewrite Ts in T0;injection T0 as <-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as <-.
pose proof(YaiA start sc env(cut+1+1)bs pl rows n bo arr tx log buf msg0 fence first owns0
pl1 rs1 n1 bo1 arr1 buf1 M Via SpBs Full(fun b0 len R=>or_introl(or_introl R))Warm Earlier)as Owned.
pose proof(proj2 Journal)as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
assert(FeeStart:Yep tx log e).
{ destruct(FeeSite bs tx log Bs Ts Jsite ltac:(lia)ltac:(lia))as(Ln & OwnJ).
exact(conj(Yb8 sc e eq_refl Ln)(YA1 sc e tx log eq_refl OwnJ)). }
pose proof Layout as(NamedE & Region & Cell & _ & Geom & SkSite & LogSite & _ & Cat).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as Ce.
destruct(YPy e mid YdI msg0 ptr Ce NamedE Region Cell Steps1)as(_ & Mmid & CellMid & _).
assert(msg0=msg)by(unfold Ya in Mw,Mmid;rewrite Mw in Mmid;injection Mmid as E;exact(eq_sym E)).
subst msg0.
destruct(YbpV mid mid msg ptr Mmid CellMid ToBranch Pick)as(Zero & _).
assert(Null:Yj mid msg 24=Word(n2w 0))by(rewrite CellMid,Zero;reflexivity).
destruct Region as(packet & fp & sp & Arena & Ordered & Room).
destruct(YOo e mid YdI packet fp sp Ce Arena Ordered Steps1)as(Ptrs & Order & Span & Keep).
set(stop:=Yaa packet(n2w 96))in *.
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals mid)key0=FLOOKUP(globals e)key0).
{ intros key0 In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YBn key0(Reflected key0 In)e mid YdI packet fp sp Ce Arena Ordered Steps1). }
assert(Heap:table_heap_frame e mid packet stop).
{ constructor;try assumption;[exact(proj1 Arena)|exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(YbN _ _ _ _ VisitMid)|exact(reached_byte_order _ _ _ _ VisitMid)]. }
pose proof(fun key0 H=>YBn key0(YaP6 key0 H)e mid YdI packet fp sp Ce Arena Ordered Steps1)as GKeep.
pose proof(YaeV e mid packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns0 Ms Full Cat Heap Span Keys)as Init.
destruct(packet_cache_seed start e mid bs pl rows n bo arr tx log buf msg fence first packet stop owns0
(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
(YaG1 start sc e bs arr eq_refl CacheSc)Full(fun b0 len Own=>or_introl(or_introl Own))Heap Span
(GKeep(strlit "ws")ltac:(unfold YqZ;cbn;tauto)))as(Placed & ColdCache).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ destruct Inv as(_ & All).
destruct(All ws eq_refl)as(_ & idxJ & _).
destruct idxJ as(idx & heap0 & sk & j & owner & tab & _ & SK & J1 & Cap & _ & After0 & _).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in SkSite.
rewrite SkSite in SK;injection SK as <-;rewrite Jsite in J1;injection J1 as <-;exact After0. }
assert(BSKey:w2n bs+80<=w2n(YE bs))
by(pose proof Places as(b2 & _ & _ & _ & _ & _ & _ & _ & Kb & _);exact Kb).

set(owns:=Yag owns0 packet stop)in *.
pose proof(path_mapped _ _ _ _ M Rmid)as Mmap.
assert(SFrame:table_heap_frame sc mid packet stop)by(destruct Heap;constructor;assumption).
assert(PlBs0:w2n pl<=w2n bs)by lia.
assert(Incl0:forall b0 len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->owns0 b0 len)by(intros b0 len Own;exact(or_introl(or_introl Own))).
assert(ProtectBase:forall b0 len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->owns b0 len).
{ intros b0 len[R|R];[left;exact(Incl0 b0 len R)|right;exact R]. }
pose proof(Yamz sc mid els ptr bs tx msg fence first packet stop owns0(YN _ _(proj1 M)_ _ Rmid)
(Incl0 _ _ ltac:(left;left;left;auto))Cold Full Target(proj2 Dest)Heap Room ltac:(lia)Mmid Null lsd rtd EnterD)as Operand.
assert(Src:QtM.wrapper_packet_origin start(cut+1)(Yh guestFn_account_deployable)en msg packet).
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena)
(Yn _ _ _ _ _ _ VisitMid(Yn _ _ _ _ _ _ ToBranch ToDep)))))))). }
assert(NamesMid:Ybt mid log).
{ destruct(proj1 Journal)as(J1 & Cap1);unfold Ybt;rewrite !GKeep by(unfold YqZ;cbn;tauto);exact(conj J1 Cap1). }
pose proof(YaAv sc mid els ptr msg packet stop Target(proj2 Dest)Heap Room Null)as Place.
pose proof(YfV mid en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ eq_refl Init)as RegEn.
 
destruct AreaSc as(tx2 & dir2 & Ts2 & Dir2 & Area).
rewrite Ts in Ts2;injection Ts2 as <-.
pose proof(proj2 RegEn)as(hpr & psr & rsr & zsr & _ & _ & _ & _ & (_ & DirEn & _) & _).
assert(dir2=dir).
{ assert(E2:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals sc)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
change(FLOOKUP(globals mid)(strlit "bal_accounts")=Some(ValWord dir))in DirEn;rewrite DirEn,Dir2 in E2;now injection E2. }
subst dir2.
assert(Later:later_words sc en).
{ split;[|split;[exact(table_memory_domain _ _ _ _ SFrame)|split;[exact(table_byte_order _ _ _ _ SFrame)|]]].
- exists packet,stop;split;[exact(table_heap_before _ _ _ _ SFrame)|split;[exact(table_heap_after _ _ _ _ SFrame)|split;[exact Align|split;[exact Bound|]]]].
intros a _ High;exact(table_older_words _ _ _ _ SFrame a High).
- intros k0 I;destruct I as[<-|I];[exact(GKeep(strlit "ws")ltac:(unfold YqZ;cbn;tauto))|].
apply Keys;cbn in I|-*;tauto. }
pose proof(WarmSc msg Named)as WarmS.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(LoadSame:forall u v:state 64 HostMemory.HostMemory,(forall a,YA msg 176 a ->memory v a=memory u a) ->Ybx u msg ->Ybx v msg).
{ intros u v K W;unfold Ybx,Y8 in *.
rewrite !K by(unfold YA;rewrite Yq by lia;lia);exact W. }
assert(WarmEn:Ybx en msg).
{ apply(LoadSame sc en);[|exact WarmS].
intros a(_ & High);apply(table_older_words _ _ _ _ SFrame a);lia. }
destruct(YcfM(YhE en)bs pl rows n bo arr tx log buf ws dir floor msg fence first _ packet _ en RegEn(Area en Later)WarmEn FloorBound)
as(extra & parts & records & zones & ix & OwnR & FrozenEn & Pieces).
set(owns1:=fun b0 len=>owns0 b0 len \/extra b0 len).
assert(Wider:forall b0 len,Yag owns0 packet stop b0 len ->Yag owns1 packet stop b0 len)
by(intros b0 len[R|R];[left;left;exact R|right;exact R]).
assert(RegEn1:Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yag owns1 packet stop)packet(w2n stop-w2n packet)).
{ split;[|exact(proj2 RegEn)].
apply(Y32 en bs tx msg fence first _ _ OwnR);intros b0 len[[R|R]|R];[left;left;exact R|right;exact R|left;right;exact R]. }
assert(Operand1:Y0W en bs tx msg fence first(Yag owns1 packet stop)).
{ destruct Operand as((key0 & room0 & K0 & O0 & (Sz & Q0)) & Cell0);split;[|exact Cell0].
exists key0,room0;split;[exact K0|split].
- apply(Y32 en bs tx msg fence first _ _(YagX en bs tx msg fence first _ _ O0 OwnR)).
intros b0 len[[[R|R]|R]|R];[left;left;left;exact R|right;right;exact R|left;left;right;exact R|left;right;exact R].
- split;[exact Sz|intros a I;destruct(Q0 a I)as(b0 & len & [O|O] & C);exists b0,len;split;[left;exact(Wider b0 len O)|exact C|right;exact O|exact C]]. }
assert(Incl1:forall b0 len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->owns1 b0 len)
by(intros b0 len Own;left;exact(Incl0 b0 len Own)).
set(watch:=fun a=>(exists b0 len,frozen_piece en dir parts records zones ix b0 len /\YA b0 len a) \/YA msg 176 a).
pose proof(proj1 RegEn)as(hpo & _ & _ & _ & _ & _ & _ & _ & TxFence & FenceMsg & MsgFirst & _).
assert(WatchLow:forall a,watch a ->w2n pl<=w2n a).
{ intros a[(b0 & len & Pc & L & _)|(L & _)];[destruct(Pieces b0 len Pc)as(_ & Lo1 & _)|];lia. }
assert(WatchHigh:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a[(b0 & len & Pc & _ & H1)|(_ & H1)];[destruct(Pieces b0 len Pc)as(_ & _ & Hi1 & _)|];lia. }
assert(WatchOwned:forall a,watch a ->exists b0 len,owns1 b0 len /\YA b0 len a).
{ intros a[(b0 & len & Pc & C)|(L & H1)].
- exists b0,len;exact(conj(or_intror(proj1(Pieces b0 len Pc)))C).
- exists fence,(w2n first-w2n fence);split;[apply Incl1;right;split;reflexivity|unfold YA;lia]. }
destruct(deployment_journal_seed input ctxt s0 k(cut+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first owns1 watch
D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)WatchLow Incl1 WatchOwned en midd val packet stop
Operand1
(YaUn sc mid els tx msg bs fence first packet stop owns0 Storage0 Cold Full(Incl0 _ _ ltac:(left;left;right;right;right;right;right;auto))Heap Room)
NamesMid
(YaUr sc mid els ptr msg fence packet stop Target(proj2 Dest)Empty Heap Room Null)
Null Place
(YaPv mid en _ _ _ _ _ eq_refl(YaPu sc mid bs tx msg fence first packet stop SenderRegion SFrame Room))
Src Ren RunD ltac:(lia)Room Span WatchHigh RegEn1)as(SeedD & Watched).
assert(FeeMid:YuK tx log fence mid).
{ destruct Owned as(world & item & _ & _ & _ & _ & G).
refine(Q99.fee_rows_growth sc mid bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
- left;right;auto.
- apply GKeep;unfold YqZ;cbn;tauto.
- exact(YKM _ _ _ e sc eq_refl(conj FeeStart(YbIm e bs tx fence Cold Storage0))). }
assert(FeeD:YuK tx log fence midd).
{ exact(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)
input ctxt s0 k(cut+1)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en midd val
D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)Src Ren Room ProtectBase BSKey KeyLog ltac:(lia) (proj1 Operand)RegEn RunD ltac:(lia)
(YKM _ _ _ mid en eq_refl FeeMid)). }
assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)SpBs).
assert(BagE:Yo9 en bs pl rows n bo arr tx log buf msg fence first).
{ destruct(Ybpm e bs pl rows n bo arr tx log buf msg fence first owns0 Full Incl0 LowBs BSKey ltac:(lia)
(proj1 Journal)Storage0(proj2 FeeStart) (creation_cache_frame sc e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world & kb & X & Old).
exists world,kb,X.
destruct Heap as[Hp New Align0 Span0 _ _ Dom Byte Older].
exact(YaaZ e en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X
Hp New Align0 Span0 Dom Byte GKeep BsLog ltac:(lia) (fun a _=>Older a)Old). }
destruct(deploy_keeps_caches input ctxt s0 k(cut+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first owns1 en midd val packet stop
D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)Incl1 Operand1 NamesMid Place Src Ren RunD ltac:(lia)Room Span RegEn1
(Yb8 mid en eq_refl(YaQb e mid bs tx msg fence first packet stop owns0 Full Heap(proj1 FeeStart)))
BagE(process_exit_frame start mid en bs arr tx msg fence first packet eq_refl Placed))as(RegD & LinksD & BagD & ColdD & ExitD & BackD).
assert(Digits:w2n(YE bs)+59<=w2n tx)by lia.
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,(Yag owns1 packet stop).
split.
2:{ intros a C;pose proof C as(_ & High).
rewrite(f_equal(@memory _ _)Same:memory c=memory midd),(Watched a(or_intror C)).
apply(table_older_words _ _ _ _ SFrame a);lia. }
unfold YL6.
split;[exact Nib|split;[exact SpPl|split;[exact PlBs|split;[exact(fun b0 size I=>Wider b0 size(ProtectBase b0 size I))|split;[exact(proj2 Journal)|split;[exact BSKey|split;[exact KeyLog|]]]]]]].
split;[|split;[exact Room|split;[exact Span|split;[exact Mc|]]]].
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena)
(Yn _ _ _ _ _ _ VisitMid(Yn _ _ _ _ _ _ ToBranch DC)))))))). }
split;[exact(Ybdj midd c bs tx log msg fence first _ Same SeedD)|].
split;[exact(Yb8 midd c Same LinksD)|split;[exact(YKM _ _ _ midd c Same FeeD)|]].
assert(LogTx:w2n log+YH<=w2n tx)by lia.
split;[destruct BagD as(w & kb & X & Pack);exists w,kb,X;exact(Y9l midd c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BsLog LogTx Same Pack)|].
split;[exact(process_exit_frame start midd c bs arr tx msg fence first packet Same ExitD)|].
split;[exact(YfV midd c bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Same RegD)|].
split;[exists b;exact(conj Rb(conj Tb Pl))|split;[exact Ts|split;[exact Digit|split;[exact KeyBo|]]]].
pose proof(system_builder_storage_key_bound _ _ _ _ _ _ Geom)as G1.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geom)as G2.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geom)as G3.
exact(conj G1(conj G2(conj G3(proj2 Bound)))).
Qed.
End QdNB.

Module QdNC.
Import Qu5.
Import QaAV Qa7v Qaya Qadz Qady.
Import QaM5.
Import Qby.
Import QaZc QiK Qht Qck QaD.
Import Qao Qns Qalh Qalz Q7n QaV QJ Qag Qft.
Import Qa7x Qa29.
Import QauU QgD.
Import QTE.
Import Q1o.
Import QMY QIR Qh5 QaG.
Import Qa8M Qafm QuV QMA QAE QdH QaQ QcC QrF QaE Qas.
Import QaXg.
Import QpP.
Import Qih.
Import Qa53.
Import QaIa.
Import QdZ Qan Qaz.
Import QyY QDL QaEm QAw.
Import Qrk.
Import QOS.
Import QL5.
Import QPE QCc.
Import QdI.
Import Qec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qft QdE Qfc Qa8 QaQ QaDL QhK Qic QaR QhX Qv9 QaA QbC Qas QgA Qad QsS Q4L QY Qab QZ Qbo QfG Qae Qai Qcx Qaj QT QN QU.
Import QaO Qar Qbm QaG Qbf Qkj QcU.
Open Scope N_scope.
Import HostMemory.
Import Qagy QMb Qno Qtf Qa51 Qah Qmd Qax Qb7.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynx Ycl=true.
Proof. vm_compute;reflexivity. Qed.
Import QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qas QY QU QdI QbC Qiu QP3 Qaj QQ Qdv QMq QmN QRh Qbt Qwk QOS QQR QPm Qab Qai QJ QOp QHq QV5 QPN QIy QgA QhK QcP Qa8 QN QG Qaz Qad QiK QD6 QrE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QUf Qh5 Qah Qba QgF QeH QGI QaR.
Import alignment.
Import HostMemory.
Import QVg QeW Qzg QCA Qno QRP Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG Qaf Qaa Qac QU Qbt QeK Qwk QaEa Qh5 Qbb3 QaA QaR QcP QbC Qdv Qi9 Qas Qrk Qsw QhX Qv9 QfG Qck Qbn Qfy Qb5 QaL Qbo Qad QJ Qaz QaD QY Qly QiK Qrw QaQ Qb7.
Import QgA QZ Qby QaW Qaj Qa8.
Import QQ Qab Qam Qae Qde.
Import QbaS Qic.
Import Qaq QbM.
Open Scope N_scope.
Import Qbcx Qtf Qaua QaBj QaG9 QEM QyV QL5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA Qas QY QU QdI QbC Qiu QP3 Qaj QQ Qdv QMq QmN QRh Qbt Qwk QOS QQR QPm Qab Qai QJ QOp QHq QV5 QPN QIy QgA QhK QcP Qa8 QN QG Qaz Qad QiK QD6 QrE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QUf Qh5 Qah Qba QgF QeH QGI QaR.
Import alignment.
Import HostMemory.
Import QVg QeW Qzg QCA Qno QRP Qan.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QyV QbM QjN QY Qah QU QbC QhX QNI QaZ QaM QQ Qi9 Qdv Qf0 Qnc Qbt QtI QJ Qac QcP QaR QN Qad Qbo Qbl Qsw Qae Qsi QzB QZp QahH.
Open Scope N_scope.

Import Qa9s.
Import Qa1P.
Import Qalr.
Import QaA.
Import Qafu.
Import QbA.
Import Qmc.
Import Qj4.
Import Qau.
Import QA5.
Import Qe4.
Import QjN.
Import Qkj.
Import Qbo Qae QZ.
Import Qad.
Import QOk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmN Qre QtI QmU QaZ Qdb QY.
Import QbX QgJ QMu Qa2 Qab.
Import QaDL.
Local Opaque evaluate Yi.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QcN Qa8.
Import Qdy QbB QmU QaN.
Local Opaque Yi guestAst evaluate.
Import QCy.
Import QaA.
Import QaQ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbB QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaI.
Import lemmas.
Import QY Qan.
Import alignment.
Import QmN.
Import Qft Qfc.
Import Qkj Qa6.
Import QhJ.
Import Qcl QeG.
Import extra.
Import option.
Import QcD.
Import QaJ QhL QaF.
Import asm.
Import list.
Import alist.
Import Qwg.
Import QmD Q8I.
Import Q7v.
Import Qaci.
Import QhG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcl QaQ QG Qag.
Import asm.
Import QhL Qak QU.
Import QhG.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QkD QeG Qwg QcB.
Import QhG Qad4 Qak QaJ QaF QhJ.
Import Qaci.
Import QaQ.

Import Qc2.
Import QbB.

Import QaU Qao.
Import QbD.


Import Qcl.
Import Qch.
Import Qf0.

Import QdE.


Import Qkj.
Import QhL.


Import QDD.
Import QbA.
Import Q8o.

Import QmU Qadh Q8I.
Import QZ.
Import Qbo QaA.
Import Qaz.
Import QaW.
Import QN QT QJ Qaf Qah Qbt QU.
Import QG Qag QQ.
Import Qaa QbH QaZ Qa8 Qad Qae.
Import Qab Qaj Qbb QaO.
Import QdD.
Import Qau QY Qan Qc8.
Import QaN.
Import Qaw.
Import Qb2.
Import Qdm Qdh Qac.
Import Qa9 Qar Qb4.
Import QaT.
Import Qb5 Qbn.
Import QbX.
Import QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx.
Import QgJ Qxw.
Import QMu QQg QRl QA0 Qdy.
Import QmN QLi Q9m Qo8.
Import Q7R Qft Qfc.
Import Qa2.
Import Qas Qi9.
Import QCt.
Import QfD.
Import Qnc.
Import QtI.
Import Qsi.
Import Qcj QaeH.

Import Qrw.
Import Q36.
Import Qaep.
Import ffi.


Import QBs.







Import QaW.
Import Qbt.

Import Qaa QbH QaZ Qad Qae.
Import Qaj Qbb QaO.
Import QdD.
Import Qau QY.

Import Qaw.
Import Qb2.
Import Qac.
Import Qaz.
Import Qa9 Qar Qb4.
Import QaT.
Import Qb5 QjX.
Import QFq.


Import Qc1.
Import QI9 QhW Qbn QbX.
Import QKt QQZ.

Import Qah.
Import Qba QQ.
Import Qab.
Import Qan Qc8.
Import Qdm Qdh Qej.
Import Qir.
Import Qb7 Qas.
Import QanZ QaF7.


Import Qax Qao Qch Qcl QaQ Qeh Qam.
Import QcR QhL Qak.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QcN Qa8.
Import Qdy QbB QmU.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import Qdw QbO QkR QG.
Import Qk0 QcA Qbw.
Import Qaho QaQt QaW4 QAf QaN.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaQ QG Qag.
Import asm.
Import QU.
Import QfD Qc2.
Import QbB.
Import Qaf.
Import Parameters.
Import QaU QaZ Qa8 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD.
Import Qdy.
Import Qft.
Import Qcl.
Import extra.
Import option.
Import list.
Import Qch.
Import Qf0.

Import QdE.
Import Qai.
Import QY.
Import QmN.
Import Qfc.
Import Qkj.
Import QhL.


Import QDD.
Import QbA.
Import Q8o.

Import QmU Qdy Qadh Q8I Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QhK QaA QcP Qsw Qrk Qbt QeK Qde Qi9 QgF QbR QqA Qm8 QaU Qbk QG QJ QQ Qau Qaa Qaj QaN Qai QU Qaw Qae Qac QY QiK Qly Qfy Qas QZ Qab Qa6 QaD Qa8 Qaz Qew QN QT Qaf Qb7 QgA QhW Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaho Qdy Qf0 QaZ QPm QhK.
Import QJ Qaf.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QMH Qb2 QT Qb7 Qai QJ QeW Qaa QN QG Qlz.
Import words.
Import Q67 Qaby QpX Qrw.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 Qb2 QvS QwD QY QahM Qkq Qb7 Qdh QuC QvU Qej QanD QCK QQn QeP Qk4 QcB QaM QkF QpZ Qfr Qkx Qo4 Qqh Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP Qad QnM Qu4 Qju Q7Y QadW QFJ QqT QSO Qam Qbl.
Import Qam5 QP6 QCk.
Import QN6.
Import Qms Qa8 QNW QiK.


Import QaqA QaqV Qarg QalK Q7x.
Import Q9I QAD.
Import QUw.
Import QZE.
Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 Qau QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qas Qcj Qh8 QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo Qag Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr QkL Qlr Qlv QcU QcY QaR QN Qih QG Qaz QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi Qcx.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qje Qacv Qvw QZ6 QeX QlI Qcz Qjy QJ Qoq.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import QuQ.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import panSem.
Import QEd QazF QET Qhi Qb4 Q6h Q7Z Qje QkL Qlv QcU Qih QMI Qlz Qg6 QadT QgF Qps QXr Qasb Qag1 QX3.
Import QaQ Qb2.
Import Q7f.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QaB Qax3 Qaw9 Qaws Qdm QVe Qb2 Qafj Qb0 QT Qah QU QahM Qb7 Qdh Qau QKS QJO QpB Qtp Qan QJe Qaj QaN QvY Qej Qba Qb4 Qaxa QQ Q2j QLf QpZ Qab Qai Qaf QJ Qo4 Qac Qqh QZ3 Qaa QN QG Qaz Qby Qagm QadW QSO Qam Qlz.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y QGI Qan6 Qms Qaok QY QiK QNW Qa8.
Import Qzg Qap8 Qarh QeW.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw QAS Q8j.
Import panSem.
Import Qps QXr Qasb Q7f Q8j.
Import QUZ QMw QaFs QaB5 QaBr.
Import Qlo.
Import panSem.
Import panSem.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
Import Qbd.
Import Qaz.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qb4.
Import Qgh.


Import Qcs.


Import QKt.
Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq.
Import panSem.
Import QtG Qab7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QafC.
Import QakK Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Local Opaque evaluate.
Import QWj Q7x Qms QCA QTu Qawd QNW Qzg QpZ QaaC Qxb QiK Qam Qaok Qam5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qawd QaOP Qau Qaj QaBo QQ Qai QJ QbW Q64 QvH Qa8 QQ3 QN QG QaO QaP7 QaP8 QaFW QaMt Qms QaT QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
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
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjX Qaz.















Import Qc1.











Import QbD QNJ Qir Qpo Qpr QI8.
Import Qwx.
Import Qxw.
Import QA0 Qdy.
Import QaW QBs Qui.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Q3v Qarp Qat0.
Local Opaque Yi guestAst.
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YqV Yjo=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)YfI=true.
Proof. vm_compute;reflexivity. Qed.
Import QbM Qmr Qva QaVx QcP QzB QZp.
Import Q7u QadP QyV QaG9.
Import QcC Qadd QaJZ Qage.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfI)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfI)[strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QtM QZw QaeD QaqB.
Import QTE QX2 QaBo QaFW Qms Qawd Qa7d QIy.
Open Scope N_scope.
Import QPG QlT Qcj Q8o.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZB.
Import QafW.
Import QbUu Qbn4 QbLa QbUw QaKQ QcMv QbLf QbEc QMb QcQ QCk QOH QCc QHW.
Import Q99 Q2E.

Import QRz.
Import QtM QbLs QbLt QbA3 QbQc QbQb QbLu QbH6 QbLv QbxR QbA4 QbA5 Qbsz QbQd QbQe QbQf QbcA QbQg QbEm.
Import QaxB QAv.

 
Theorem Yiec input ctxt s0 k cut(c w o t:S)lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(base:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
(forall b size,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->base b size) ->
YbH bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
QtM.wrapper_packet_origin start cut QcQ.creation_body c msg packet ->reached QG.entry_call start QcQ.creation_body c ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Ya c(strlit "msg")msg ->YCG c bs tx log msg fence first base ->Yau c ->YuK tx log fence c ->
Yo9 c bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start c bs arr tx msg fence first packet ->
Ybr c bs pl rows n bo arr tx log buf ws dir floor msg fence first base packet(w2n stop-w2n packet) ->
caller_path(Yoz(strlit "process_message"))YeY w QcQ.creation_body c ->
let en:=set_locals lw(dec_clock w)in
reached YeY w Ycl en ->Ya en(strlit "msg")msg ->
reached QG.entry_call start YnZ o ->Yx o=Yx en ->Ya o(strlit "msg")msg ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
let p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)in
reached Ycl en Yax p ->cut+1<=clock p ->
Yau p.
Proof.
intros D start U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Root Room Span Name J0 Ln FeeC Bag Before Reg AtBind en WP Men Ro MO Mo Ent Run p EP Time0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Geo as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
pose proof(YaH _ _ _ _ WP)as Tw.
pose proof(YaH _ _ _ _ EP)as Tp.
assert(SiteTime:cut<=clock w)by(change(clock en)with(clock w-1)in *;lia).
assert(Ren:reached QG.entry_call start Ycl en)
by exact(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Qkg.cut_path_reaches _ _ _ _ _ AtBind)WP)).
destruct(creation_prefix_registered input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(InitEn & LinksEn).
destruct(creation_prefix_caches input ctxt s0 k cut c w en msg packet bs pl rows n bo arr tx log buf fence first base stop
D U P Src Name J0 Ln BsLog ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 InitEn)
(Protect _ _(or_intror(conj eq_refl eq_refl)))Span Before)as(BagEn & ColdEn & PlacedEn & PrefixBack).
pose proof(creation_prefix_fee input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo BSKey KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeC)as FeeEn.
pose proof(proj1 InitEn)as(top & _ & _ & _ & HpStop & Align & Max & BsTx & TxFence & FenceMsg & MsgFirst & TopFirst & _).
 
assert(MsgLow:w2n msg+176<=scratchStart).
{ change(w2n Yy)with scratchStart in Max;lia. }
assert(U1:YC QG.entry_call start(cut+1))by(intros pp a f args b ls0 sh Pair R Here Enter Cut Aren;exact(U pp a f args b ls0 sh Pair R Here Enter ltac:(lia)Aren)).
assert(P1:YB QG.entry_call start(cut+1))by(intros tag a sp0 fp0 R Cut;exact(P tag a sp0 fp0 R ltac:(lia))).
assert(Tt:cut<=clock t)by(change(cut+1<=clock t)in Time0;lia).
destruct(Y1z input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt)as(Captured & Lay).
destruct(Y3W input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt msg Mo MsgLow)as(Link & HeapT).
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
pose proof(Yn _ _ _ _ _ _ Ren EP)as Rp.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Rp)as Ma.
assert(OpenKeys:forall key0,List.In key0 Y1A ->FLOOKUP(globals p)key0=FLOOKUP(globals en)key0).
{ intros key0 I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key0 I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[_ Open].
change(FLOOKUP(globals t)key0=FLOOKUP(globals en)key0);rewrite(YbD key0 _(Ybw key0 10)YfI Open(set_locals ls(dec_clock o))t _(proj1 Mobs)Run).
change(FLOOKUP(globals o)key0=FLOOKUP(globals en)key0);now rewrite(f_equal snd MO:globals o=globals en). }
assert(Words:forall a,w2n a<scratchStart ->memory p a=memory en a).
{ intros a La;change(memory t a=memory en a);rewrite HeapT by exact La;exact(f_equal(fun m=>m a)(f_equal fst MO:memory o=memory en)). }
assert(HF:table_heap_frame en p top top).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite OpenKeys;[exact HpStop|cbn;tauto].
- apply OpenKeys;cbn;tauto.
- apply OpenKeys;cbn;tauto.
- exact(YbN _ _ _ _ EP).
- exact(reached_byte_order _ _ _ _ EP).
- intros a La;apply Words;change(w2n Yy)with scratchStart in Max;lia. }

exact(YsY en p bs tx msg fence first base top top(proj1 InitEn)HF LinksEn).
Qed.
End QdNC.

Module Qcds.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.
Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUm QWg QaV QdW QTO Qaq Qap.
Import alignment.
Import QhL.
Import QPG Qaan QVx QZw QNO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.
Import QaD.
Import QrF QIR QMY Q1o QSR Q0t QsJ Qf8 QacN QyV Qakq Q99 Qajj.
Import QVP QayW Qayb.
Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.
Import QayX.
Import Qaiw Qaza QaeW QazR QawS QhL.
Import Qe6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qeo.

Import Qfg.
Import Qph.
Import Qcj.
Import QagQ.
Import Q7f QamC QaoS Q7Z Qlr QkL QahZ Qlv Qje Qavm QHW Q6h QcO QlT Qfm QK9 QMY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcY.
Import Qcy.
Import QbT.
Import Qbh.
Import QmO.
Import QoQ.
Import QeH.
Import Qan.


Import QpU.
Import Qq5.


Import QZs.
Import QdJ.
Import Qar.
Import QZC.
Import QafW Qaxf Qaqc QafJ QaqB Qaom QaeD QPG QaeW Qf0 Qdy Qdb QaZ Qa8 QZE QaW QVx Q2E Q8j QXr Qnw Qgp.
Import Qk1.
Import Qms.
Import QbH.
Import QaN.
Import QTu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QtM QaZl QaxB Qau5 Q2E Qo8 QtI Qdy Qf0 QcQ.
Import Qbt.
Import Qnc.
Import QcH.
Import QbA.
Import QaUQ Qatq QaJs QafW Qaom Qgp Qn2 QlT QdJ Qjj Qar Qbg.
Import QaXi QdNB QdNC.

 
Theorem created_launch_links input ctxt s0 k lower(x p:state 64 HostMemory.HostMemory)msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Ynu start(lower+1) ->Ygd start(lower+1) ->YhD start(lower+1) ->
lower+1+1<=clock x ->Q2E.Yajd start x p msg ->
exists sc c child bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,
reached QG.entry_call start Ydd sc /\lower+1+1<=clock p /\reached Ydd sc Yax p /\
YL6 start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base /\
(forall b len,base b len ->wide b len) /\
YDf start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child /\
(forall v q,YaA p v q ->YaA c v q) /\
(forall a,YA msg 176 a ->memory p a=memory c a) /\
(forall b len a,base b len ->YA b len a ->w2n log+YH<=w2n a ->w2n a+8<=w2n packet ->memory p a=memory c a) /\
Yau p /\(forall a,YA msg 176 a ->memory c a=memory sc a) /\Ya sc(strlit "m")msg.
Proof.
intros D start U P Systems Txs Rest TimeX Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s & z & o & ls & rt & child & t & w & lw & Rp & Prep & Txs0 & Store & Same & Snap & Ro & Ent & Open & Ep & Mo & Mw & Men & Gen & WP & EP & PX & Rw).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
destruct(YbEQ start w msg M Rw Mw)as(site & sc & els & e & u & lsd & rtd & val & mid & c &
In0 & _ & Rsc & Msc & Enter & Ee & CE & Me & Steps & Pick & Ru & _ & Mu & EnterD & RunD & DC & SameC & Late & Mc & Rc & Path).
pose proof(YaH _ _ _ _ EP)as T1.
pose proof(YaH _ _ _ _ WP)as T2.
pose proof(YaH _ _ _ _(Qkg.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc Yax p).
{ refine(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(Yd3 _ _ _ _ _ Steps)(Yn _ _ _ _ _ _(Yd3 _ _ _ _ _ Pick)
(Yn _ _ _ _ _ _ DC(Yn _ _ _ _ _ _(Qkg.cut_path_reaches _ _ _ _ _ Path)(Yn _ _ _ _ _ _ WP EP)))))). }
pose proof(YaH _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (Yn _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YQA input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YOf input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve & Links & FeeSite).
pose proof Facts as(e1 & b1 & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (env & Indexed) & _).
assert(Indexed1:YEz start sc env(lower+1)).
{ destruct Indexed as((pr & md & R1 & R2 & R3 & R4 & R5 & R6) & pre & mid0 & fst0 & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & ws0 & cells0 & (A1 & A2 & A3 & A4 & A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YidS input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P
(fun m0 Hm=>YYd input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm)
(Yadf input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))
Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)
as(bo & arr & pl & rows & n & bs & ws & tx & log & buf & dir & floor & fence & first & packet & stop & base & Entry & WordsC).
pose proof Entry as(Nib & SpPl & PlBs & Protect & Geo & BSKey & KeyLog & Src & Room & Span & _ & Seed & Ln & FeeC & Bag & Before & Reg & _ & _).
pose proof(Yiec input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open
ltac:(rewrite <-Ep;exact EP)ltac:(rewrite <-Ep;exact TimeP))as LinksP.
rewrite <-Ep in LinksP.
destruct(Ybdg input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open
ltac:(rewrite <-Ep;exact EP)ltac:(rewrite <-Ep;exact TimeP))as(wide & Inc & OpenS & Back & Msgs & Keeps).
rewrite <-Ep in OpenS,Back,Msgs,Keeps.
exists sc,c,child,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,base,wide.
exact(conj Rsc(conj TimeP(conj ToP(conj Entry(conj Inc(conj OpenS(conj Back(conj Msgs(conj Keeps(conj LinksP(conj WordsC Msc))))))))))).
Qed.
End Qcds.

Module Qcdt.
Import Qc4 QeH Qah Qb1 QbF Qba QjD QbK Qage Qbq QbN4 QaaO Qccl.
Import Qva Qlq Qmr QaNT Qa20 Qbph QlT Qaci Qa4x QcP QclG Qb4K QclI.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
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
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import QadT Q9k QZ QaJ QaF Qak Qa4x QbAq QhJ QY3 Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Q8w Qas QY Qcc QaE QaD Qa6 Qcy Qai QeG QgK Qi0 Qax9 QcP QcY QaaO Qaq Qar QcX.
Import Qbs QQ QhG Qe4 Qax8 QaxA.
Import Qac QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import Q2E Qazs QVx.
Import QadT Q9k QZ QaJ QaF Qak QbAq QhJ QY3 Q36 QQZ.
Import Qb2 Qcj Qaep Qap Qa4x QcO Qcf QcC Qadd QaJZ Qad4 Qg6 QM3 Qbxu Qbit Qa1Q Qage Qccn QclW Qccz QclZ.
Import Qlo Qbl7.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QXr.

 
Theorem YggS input ctxt s0 k lower(x:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ycq x ->lower<=clock x ->
(forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->Yalz start sys) ->
exists p msg,Yajd start x p msg \/Yaoe start x p msg \/
exists child,YD x child /\Yj x child 112=panSem.Word msg /\Yj x msg 136=panSem.Word(n2w 0).
Proof.
intros D start U P Rx Tx AllReady.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yc2d input ctxt s0 k x lower D U P Rx)
as(p & s & o & child & t & msg & Rp & Prep & Txs & (z & Store & Same & (snap & Snap)) & Ro & Msg & Ep & Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists p,msg.
destruct Cases as[C|[I|(sc & Rc & Mc & Tpc & ScP & Lay)]];[now left|now(right;left)|right;right].
destruct(YdAX input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys & ready & Rs & Rr & Fr & _).
pose proof(Yn _ _ _ _ _ _ Rr(Yd3 _ _ _ _ _ Fr))as Rsc.
pose proof(Yn _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(YaH _ _ _ _ Child)as Tps.
destruct(AllReady sys Rs ltac:(lia))as(bo & arr & pl & rows & n & bs & cell & Cat & Cache & Lo & CellFit & Paid).
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)
as(fence & first & te & tab & ak & Facts & TabLow & TabGap & Layout & _ & Link & Handle & Links & tx & log & buf & EndTx & J & KB &
world & item & Work & Origin & Cached & Pl & Gap & Group & Gaps & Prefix & KeepP & To24 & Packet & FirstEq & TsSc & Rollback & LinksOpen).
pose proof(proj1 Work)as Low.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab0 & _ & _ & _ & _ & Eq0 & End & _).
unfold Yj in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(U1:YC QG.entry_call start(lower+1))
by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
destruct(YdMX input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first
D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)
as(Ks & Flag & Choice & Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec & Ev & rec & Cur & RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yaxq input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1 & Cur1 & Bottom & Top).
rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(YOm p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YOm p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydy;rewrite Gz;exact Key).
destruct(YbE _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Store)as(_ & Gs).
pose proof Rec as(_ & RTop & _);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in *.
exists child;split;[unfold YD;rewrite Gs,Gz;exact KeyEv|split].
- transitivity(Yj s child 112);[|exact Ks].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yj s msg 136);[|exact Flag].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qcdt.

Module QbZ8.
Import Qa8U QmW.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.
Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUm QWg QaV QdW QTO Qaq Qap.
Import alignment.
Import QhL.
Import QPG Qaan QVx QZw QNO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.
Import QaD.
Import QrF QIR QMY Q1o QSR Q0t QsJ Qf8 QacN QyV Qakq Q99 Qajj.
Import QVP QayW Qayb.
Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.
Import QayX.
Import Qaiw Qaza QaeW QazR QawS QhL.
Import Qe6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qeo QjQ.

Import Qfg.
Import Qph.
Import Qcj.
Import QagQ.
Import Q7f QamC QaoS Q7Z Qlr QkL QahZ Qlv Qje Qavm QHW Q6h QcO QlT Qfm QK9 QMY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcY.
Import Qcy.
Import QbT.
Import Qbh.
Import QmO.
Import QoQ.
Import QeH.
Import Qan.


Import QpU.
Import Qq5.


Import QZs.
Import QdJ.
Import Qar.
Import QZC.
Import QafW Qaxf Qaqc QafJ QaqB Qaom QaeD QPG QaeW Qf0 Qdy Qdb QaZ Qa8 QZE QaW QVx Q2E Q8j QXr Qnw Qgp.
Import Qk1.
Import Qms.
Import QbH.
Import QaN.
Import QTu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qg6 QaBo QaTU Qeu Qng QaT.
Import QcC.
Import Qas Qwg QaR3 QaZ QdN Qf0 Qdy QdW Qac Qcl Qa8 QrV Qa0j Qbcq.
Import QaSF Qbiu.
Import QaUH Qbuv Qfm QkT QSL Qeg Qaq Qar.
Import Qbxk.
Import Qbz9 Qbuw QbAa.
Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.
Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.
Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QjQ QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.

Import Qe6 Qq5 QpU.
Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.
Import QaY3.
Import Qa0k QYT QvR.
Import Qa1g.
Import alignment.
Import Qa12 Qa1h QbHk QNW QaT Qeu Qng Qg6 Qad.
Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qfm Qkm QaBo Qa0k QaW7 QCK QaVu QaSF QaR3 QaTU Qa1g Qa12 QaB0 QaUH QaY3 QaR2 QZr QaUG Qe6 Qfg Qeo QjQ QN QYT Qxj QaCP QG QaP7 QaP8 QaFW QaMt Qms Qayz.
Import Qa13 QEz Qa7d.
Import QQ Qaj Qawd Qau Qai.
Import QM3 QdH QhJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QXr Q8j Qasb Qbg3 QPG Q2E Qau5 QaxB Qk1 QOH QaMr QP7 QCc QdI QfR QaeH QhJ QaBo Qa1h Qa8G QkO QkT QbUS Qcds Qcdt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YggH input ctxt s0 k lower(x:state 64 HostMemory.HostMemory)p s o child t msg ls rt rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
setter_tables_from start(lower+1) ->Yh6 start lower ->
lower<=clock x ->reached QG.entry_call start Yax p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->
reached QG.entry_call start YnZ o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
(exists z,evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w) ->
YG child ->w2n rec+104<=w2n child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
Yj x child 112=panSem.Word msg.
Proof.
intros D start U P Se Auth Time Rp Prep Tx Ro Msg Ep Enter Run(z & Store & Same & w & V)Fr Gap Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(U':YC QG.entry_call start(lower+1)).
{ intros q v f args b l h A B C E T;exact(U q v f args b l h A B C E ltac:(lia)). }
assert(P':YB QG.entry_call start(lower+1)).
{ intros tag v a b A T;exact(P tag v a b A ltac:(lia)). }
assert(Lp:lower<=clock p)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
assert(Lt:lower<=clock t)by(rewrite Ep in Lp;exact Lp).
destruct(YdIE input ctxt s0 k o ls rt t child lower D U' P' Ro Enter Run Lt msg Msg)
as(Ptr & Ext & Ev & cr & Cp & Gp).
assert(Pa:YD p child)by(rewrite Ep;exact Ev).
assert(Pc:FLOOKUP(globals p)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Ep;exact Cp).
assert(Pv:Yj p child 112=panSem.Word msg)by(rewrite Ep;exact Ptr).
assert(Site:reached QG.entry_call start preparation p)by exact(Yn _ _ _ _ _ _ Rp(Ybiy p)).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
assert(Sv:Yj s child 112=panSem.Word msg).
{ destruct(QaH.YaQ YI preparation p)as(cost & Work).
destruct(YCh p s cost(proj1 Mp)Prep Work)
as[(E & _)|(en & u & value & i & Ce & In & Call & W & Out & Cost & Dom & Visit)].
- unfold Yj;rewrite(f_equal fst E:memory s=memory p);exact Pv.
- pose proof(path_mapped _ _ _ _ Mp Visit)as Me.
assert(A:YD en child)by(unfold YD;rewrite(f_equal snd In:globals en=globals p);exact Pa).
assert(L:Yj en child 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst In:memory en=memory p);exact Pv).
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 Me);apply(Yca en child _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Off:w2n(child+n2w 112)%w=w2n child+112)by(apply Yq;pose proof(proj1 Cells);lia).
assert(CutU:lower<=clock u)by(pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Prep Call);lia).
pose proof(YkM8 input ctxt s0 k lower D U' P' Se(proj2 Auth)p en child cr Site Lp Pa Pc Fr Gp Visit In(ex_intro _ value(ex_intro _ u(conj Call CutU))))as Keep.
unfold Yj;rewrite(f_equal fst Out:memory s=memory u).
rewrite(YcOa en u child msg value(child+n2w 112)%w Me A L Cells Ext ltac:(pose proof(proj1 Fr);lia)ltac:(lia)Keep Call);exact L. }
destruct(Ybi _ _ _ _ Store)as(_ & G);rewrite G in Cur.
destruct(YbE z x _ _ _ _(Ydy z _ rec 24 Cur) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_ & _ & Keep).
unfold Yj;rewrite Keep;[rewrite(f_equal fst Same:memory z=memory s);exact Sv|].
intros E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

 



Lemma YgcY {F}(sc:state 64 F)els body m:code sc=Yi ->Ya sc(strlit "m")m ->
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]body els One ->
Ya(set_locals els(dec_clock sc))(strlit "msg")m.
Proof.
intros C Named(vs & Args & Look & _);unfold Ya in Named;cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as <-.
rewrite C in Look.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Yh guestFn_process_message_call,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
pose proof(f_equal(fun v=>option_map(fun data=>fst(snd data))v)Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP els(strlit "msg")=Some(ValWord m)).
injection Ls as Ls;rewrite <-Ls.
reflexivity.
Qed.

 



 
End QbZ8.

Module QdND.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qi7 QdV QbL QaB QT QU Qm7 QaK Qap QTN Qap0 QFC Qbu Qaj QaiY QZh Qj9 Qsb QpV QsK QQ QbZ Qbp Q8H QKg Qc2 Qab Qai Qaf Qao QL2 QJ Qbv QfY Qac Qbs Qgh Qnu Qaa QaG QN QkW QoD Ql2 QG QaO Qam QacX Qach.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import QXQ.

Import Qbf Qaqv QfY Qae QaaY Qat Qcp Qip QKh QN1 QaB.

 
Theorem YkvJ {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YFw true s tx key ->Ya s(strlit "addr")key ->
scratchStart<=w2n a ->Qn5.YQ3 root start a ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")(Ymp(Yh guestFn_get_account_optional))s t ret
eq_refl Run)as(u & Mark & Tail).
destruct(YdPC true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(YalE s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start(Ymp(Yh guestFn_get_account_optional))u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(Qn5.YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- rewrite <-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(YdPC false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(readable_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark & _).
pose proof(YalE mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm(or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(Qn5.Ye1K root start marked last key value a bs pl rows n bo arr tx log builder msg fence first
Map AtBlock Rmark(Qn5.YCw mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite <-FirstMark;change(memory(Yl t)a=memory(Yl u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.

Theorem YgMU input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall key,YFw true s tx key ->Ya s(strlit "addr")key ->
scratchStart<=w2n addr ->Qn5.YQ3(Yh guestFn_get_account)s addr ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Floor Witness Run.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yahb input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite Yvf in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If YpQ YfY panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yvf;exact(reached_root _ _)).
destruct(YI4 _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof L as L0;destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
assert(Ms:mapped s)by(refine(path_mapped _ _ _ _ _ Root);split;[exact C|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
exact(YkvJ _ s en mid key v addr bs pl rows n bo arr tx log builder msg fence first Ms Visit Ren Phase Key Floor Witness Get).
Qed.
End QdND.

Module QdNE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qa06 QhC Qbdx Qb9 QNR QT Qbpt QU QaD QQ Qa6 Qab QJz QeR Qac Qag Qei QaDR QaYM QaG QN Qaq Qaz Qby QaO Qeu Qng QaT QAy.
Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Import Qnt QbwV QaXX QbzO QcKY.
 
Theorem YkJ0 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")ca ->YiV en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
Yb1 en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
Yb1 en st bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked & Pass & Warm);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YuU u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Warm a High). }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Pass & Warm).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YaZe en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr(YqK en u _ _ _ _ _ _ Pass CK)Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
intros a High.
rewrite(Ybkc en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Warm a High).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YaqE u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
intros a High;rewrite Keep by exact High;exact(Warm a High). }
exact(YYz en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(fun _ _=>eq_refl))))))).
Qed.
End QdNE.

Module QcOH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QOm Q6Q Q9W Q4K Qao Qbv.

Import QaTf Qavl Qay7 Qbci Qbnt QawR Qa1U QaAE QAs Qb9 Qc5 Qan Qaj Qvz Qnl QbZ QeV Qa22 Qai Qd7 Qaf Qaa QG Qam Q1m.
Import Qbe Qa06 Qbif QhC QbGQ Qbch Qbdx Qbcf QNR QT QBZ QU QaD QQ Qa6 Qab QJz QJ QeR Qac Qag Qei QaDR QaYM QaG QN QdY Qaz Qby QaO Qeu Qng QaT QAy QaJe.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QO6 Q3B Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YJ site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs & Args & _).
pose proof(YbMy en caller site args msg(proj1 M)At Here
(YUX en ev msg E(Yca en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ybwn en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(YaO9 caller _ _ from(Ybc _ _ _ _ Msg)A)
|exact(YaO9 caller _ _ to(Ybc _ _ _ _ Msg)B)].
Qed.




Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.

Import Qbo QaXX QbzO Qc56 Qc57.
Import Qbf QciH QbHk Qfm QaA QaG Qph Qnt Qc58 Qa8G Qc55 Qb9 QDM QaR Qad Qc54 QbpX QcGc.
Import QXQ QdND QdNE.
Local Abbreviation commit := (Yh guestFn_modify_state_commit).

Theorem YhxG {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(Yol tx sender \/YiV z bs tx msg fence first sender) ->
(Yol tx recipient \/YiV z bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->
forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(Ym2 en z move commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key /\
(Yol tx key \/YiV z bs tx msg fence first key)).
{ destruct(YND en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(Ya25 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(_ & _ & _ & _ & High & _);exact High.
- destruct(YkJ0 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(_ & _ & _ & _ & _ & High);exact High.
Qed.

Theorem YhxP input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiV en bs tx msg fence first sender) ->
(YcL bs recipient \/YiV en bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
scratchStart<=w2n a ->YQ3 move en a ->
R fin /\Yb1 en fin bs tx msg fence first /\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ Yb1 en x bs tx msg fence first /\memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }

apply(YaZr en fin P value M(conj Live(conj(fun X V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables & Pass & Word).
refine(conj(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+ intros X V;exact(proj1(YaoI x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+ now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My((Tables & Idx & Floor & Links) & Pass & Word)Frame Upper _ _.
refine(conj(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+ intros X V;exact(proj1(Yxg x y bs tx msg fence first hp top Frame X(Pass X V))).
+ now rewrite(Upper a High).
- intros site args Here x body ls rt r y At(Tables & Pass & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb1 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,Ya z(strlit "addr")key /\
(YcL bs key \/YiV z bs tx msg fence first key)).
{ destruct(YSL en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YqK en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YqK en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).

assert(Wz:YQ3 account z a).
{ intros u w rv In Body;exact(Witness u w rv(Yn _ _ _ _ _ _ Seen In)Body). }
assert(Out:R y /\Yb1 z y bs tx msg fence first /\memory y a=memory z a).
{ destruct Safe as[K|K].
- destruct(Y0m input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Own & _).
exact(conj Post(conj Own(YgMU input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first
D Visit(proj1 Tz)key(or_introl(YdAc z bs pl rows n bo arr tx log builder msg fence first key Tz K))Addr High Wz Run))).
- destruct(Ya8u input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Own & _).
destruct(Yath z bs tx msg fence first key K(proj1(proj2 Tz)))as(Tx & Bl).
exact(conj Post(conj(fun X V=>proj1(Own X V))(YgMU input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first
D Visit(proj1 Tz)key(or_intror Tx)Addr High Wz Run))). }
destruct Out as(Post & Own & Warm).
exact(conj Post(conj(fun X V=>Own X(Oz X V))(eq_trans Warm Word))).
- intros u last rv Seen(Ready & Pass & Word)Run.
assert(Lift:forall key,YcL bs key \/YiV en bs tx msg fence first key ->
Yol tx key \/YiV u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(YqK en u _ _ _ _ _ _ Pass K)]. }
destruct(YhnN en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Own & _).

pose proof(YhxG en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as Upper.
exact(conj New(conj(fun X V=>Own X(Pass X V))(eq_trans(Upper a High)Word))).
Qed.

Theorem YhxR input ctxt initial k lower en r fin ev msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->YfnQ en msg ->
forall a,scratchStart<=w2n a ->YdS(w2n a)(globals en) ->Yw2 en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first
& sender & recipient & Live & Sponge & From & To & SR & RR & Order & Buf & Before & After & Log & Cap)
a High Cursor site s args body ls rt Visit Here Enter outcome t Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m bs pl rows n bo arr tx log builder msg fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(T:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:YQ3 move m a).
{ intros u y rv Seen Exit;pose proof(Yn _ _ _ _ _ _ Move Seen)as Read.
exact(Yahv input ctxt initial k en u y rv a lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Cursor Exit). }
assert(Lift:forall key,YcL bs key \/YiV en bs tx msg fence first key ->
YcL bs key \/YiV m bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(YqK en m _ _ _ _ _ _ _ K)].
intros X H;exact(YSi en m _ _ _ _ _ X H Same Dom(reached_byte_order _ _ _ _ Visit)). }
exact(proj2(proj2(YhxP input ctxt initial k m t v lower a bs pl rows n bo arr tx log builder msg fence first
sender recipient D At Initial U P Run T Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(now rewrite G)Before After
ltac:(now rewrite G)ltac:(now rewrite G)High Witness))).
Qed.
End QcOH.

Module QcOI.
Import QmW.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.
Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUm QWg QaV QdW QTO Qaq Qap.
Import alignment.
Import QhL.
Import QPG Qaan QVx QZw QNO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.
Import QaD.
Import QrF QIR QMY Q1o QSR Q0t QsJ Qf8 QacN QyV Qakq Q99 Qajj.
Import QVP QayW Qayb.
Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.
Import QayX.
Import Qaiw Qaza QaeW QazR QawS QhL.
Import Qe6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qeo QjQ.

Import Qfg.
Import Qph.
Import Qcj.
Import QagQ.
Import Q7f QamC QaoS Q7Z Qlr QkL QahZ Qlv Qje Qavm QHW Q6h QcO QlT Qfm QK9 QMY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcY.
Import Qcy.
Import QbT.
Import Qbh.
Import QmO.
Import QoQ.
Import QeH.
Import Qan.


Import QpU.
Import Qq5.


Import QZs.
Import QdJ.
Import Qar.
Import QZC.
Import QafW Qaxf Qaqc QafJ QaqB Qaom QaeD QPG QaeW Qf0 Qdy Qdb QaZ Qa8 QZE QaW QVx Q2E Q8j QXr Qnw Qgp.
Import Qk1.
Import Qms.
Import QbH.
Import QaN.
Import QTu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qg6 QaBo QaTU Qeu Qng QaT.
Import QcC.
Import Qas Qwg QaR3 QaZ QdN Qf0 Qdy QdW Qac Qcl Qa8 QrV Qa0j Qbcq.
Import QaSF Qbiu.
Import QaUH Qbuv Qfm QkT QSL Qeg Qaq Qar.
Import Qbxk.
Import Qbz9 Qbuw QbAa.
Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.
Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.
Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QjQ QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.

Import Qe6 Qq5 QpU.
Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.
Import QaY3.
Import Qa0k QYT QvR.
Import Qa1g.
Import alignment.
Import Qa12 Qa1h QbHk QNW QaT Qeu Qng Qg6 Qad.
Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qfm Qkm QaBo Qa0k QaW7 QCK QaVu QaSF QaR3 QaTU Qa1g Qa12 QaB0 QaUH QaY3 QaR2 QZr QaUG Qe6 Qfg Qeo QjQ QN QYT Qxj QaCP QG QaP7 QaP8 QaFW QaMt Qms Qayz.
Import Qa13 QEz Qa7d.
Import QQ Qaj Qawd Qau Qai.
Import QM3 QdH QhJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QXr Q8j Qasb Qbg3 QPG Q2E Qau5 QaxB Qk1 QOH QaMr QP7 QCc QdI QfR QaeH QhJ QaBo Qa1h Qa8G QkO QkT QbUS Qcds Qcdt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbZ8.

 
End QcOI.

Module QdNF.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qax.
Definition Yd3O(args:list(exp 64)):=match args with
|[a;panLang.Const w;c;d;e;f;g;h]=>bool_decide(w=n2w 1 \/w=n2w 2)|_=>false end.
Definition Yfsl(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>
bool_decide(f=strlit "start_child")&&negb(Yd3O args)|_=>false end.
Definition Yfp8(_:mlstring):=true.
Example start_argument_table:forallb(YaE Yfsl Yfp8)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yljd args:Yd3O args=true ->
exists a w c d e f g h,args=[a;panLang.Const w;c;d;e;f;g;h] /\(w=n2w 1 \/w=n2w 2).
Proof.
destruct args as[|a[|b more]];try discriminate;destruct b;try discriminate.
destruct more as[|c[|d[|e[|f[|g[|h[|x rest]]]]]]];try discriminate.
intro H;apply bool_decide_spec in H;eauto 12.
Qed.
Theorem YiBQ {F}(start s:state 64 F)p args b ls rt:
code start=Yi ->reached QG.entry_call start p s ->YJ p(strlit "start_child")args ->
QJ.entry_call s(strlit "start_child")args b ls rt ->
exists kind,Ya(set_locals ls(dec_clock s))(strlit "kind")kind /\(kind=n2w 1 \/kind=n2w 2).
Proof.
intros C At Here(vs & A & L & Tick).
pose proof(YaT Yfsl Yfp8 start_argument_table QG.entry_call start p s C eq_refl At)as Good.
assert(Shape:Yd3O args=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];change(negb(Yd3O args)=false)in Good;apply negb_false_iff in Good;exact Good. }
destruct(Yljd _ Shape)as(a & w & c & d & e & f & g & h & -> & K).
cbn[extra.OPT_MMAP eval]in A;repeat match type of A with context[eval s ?x]=>destruct(eval s x)in A;[|discriminate A]end;injection A as <-.
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Ybli in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exists w;split;[reflexivity|exact K].
Qed.
End QdNF.

Module QdaN.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow.
Import Qav Qjq Qce Qah Qoj QnT Qag.
Import Qks QQG Qa2.
Import Qbw QpY QbU.
Import Qat QcW QhP ProtectedGlobal Qdd QO4 Qdr Qne Qam QQ.
Import QKj Qgg QnX QaM QJ QN QU QT Qak QaF Qap Qa7 QaX QZ QaJ QaC Qlu.
Import extra.
Import Qpi QKj QdW Qawg Qgg QnX QaM QJ QN QU QT Qak QaF Qap Qa7 QaX QZ QaJ QaC Qlu QQ QgB Qks QbF QY QAz Qav QgZ.
Import QcW Qmo.
Import Base.
Import Parameters SourceSemantics.
Import Qci Qks Qgg QT Qah Qdd Qau Qap Qbu Qaj QaN Qnp QQ QKj Qai QnX QckZ Qaf QfO Qao QJ Qac Qag Qaa QcR Qcl QN QG QkD Qam Qav QbU Qaw Qlu QpI QyU.

Import Qmc Qpi QbyI QbKF QdNF QGY Qbxj QaP QcW QaQ Qoe Qax QaU Qch QaZ Qd5.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Lemma YjhD {F}(s t:state 64 F)rec kind msg ret:
Ya s(strlit "rec")rec ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Ybgd,s)=(Some(panSem.Return ret),t) ->Yj t rec 16=panSem.Word kind.
Proof.
intros R K M E;unfold Ybgd,YaBd in E.
unfold Ya in R,K,M.
do 2(let u:=fresh "u" in destruct(YcM _ _ _ _ _ _ E)as(u & Store & Tail);
destruct(Ybi _ _ _ _ Store)as(L & Gl);
rewrite <-L in R,K,M;clear E Store L Gl;rename Tail into E).
destruct(Ybjw 16(Var Local(strlit "kind"))_ _ t ret rec kind R K E)as(v & Lv & _ & Wv & _ & E1).
rewrite <-Lv in R,M.
destruct(Ybjw 40(Var Local(strlit "msg"))_ _ t ret rec msg R M E1)as(w & _ & _ & _ & Ow & E2).
assert(Tag:Yj w rec 16=panSem.Word kind).
{ unfold Yj;rewrite Ow;[exact Wv|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;apply(f_equal w2n)in Eq;vm_compute in Eq;discriminate Eq. }
clear E E1;rename E2 into E.
do 2(rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;
cbn[evaluate_body]in E;destruct(eval _ _)as[?|]in E;[|discriminate];
destruct(is_valid_value _ _ _ _)in E;[|discriminate]).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate].
destruct(_<=?_)in E;[|discriminate];injection E as _ <-;exact Tag.
Qed.

Lemma YjRX {F}(s t:state 64 F)kind msg ret:code s=Yi ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yj t rec 16=panSem.Word kind.
Proof.
intros C K0 M0 E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & z & P & B & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ B)as(vs & pc & ls & sh & val & u & last & _ & _ & New & Tail & ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & b & loc & shape & rv & a & final & Args & L & Alloc & Body & ->).
injection Args as <-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,YyY in L;
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(Yya(n2w 104)alloc_entry _ _ Cu eq_refl Alloc)as(old & fp & _ & Fp & Below & _ & -> & _ & Gl).
set(rec:=Ypx(n2w 104)old)in *.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya entry(strlit "kind")kind)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K0).
assert(M:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M0).
destruct(Yp5 _ _ _ entry final _ Body)as(vv & pp & ll & ss & value & cleared & _ & Lookup & Zero & Finish).
pose proof(Yai _ _ _ _ _ _ _ _ _(Ca:code entry=Yi)YX1 Lookup)as ->.
pose proof(YaW6(set_locals ll(dec_clock entry))cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:YbNy final)by exact(Ygco mid final rec ret R Ps Finish).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)Ca).
assert(Kept:FLOOKUP(globals final)(strlit "scratch_ptr")=FLOOKUP(globals mid)(strlit "scratch_ptr")).
{ refine(globals_check_sound _ _(Yvk _ 0)Ybgd _ mid final _ Cm Finish);vm_compute;reflexivity. }
exists rec;split;[change(FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord rec));rewrite Cursor,Kept;exact Ps|].
exact(YjhD mid final rec kind msg ret R K M Finish).
Qed.

Lemma YkMa {F} fields(caller s:state 64 F)rec:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->(n2w off:word 64)<>n2w 16 /\exists w,Ya s key w) ->
Yaht caller(fill_resume fields)s ->
globals caller=globals s /\Yj caller rec 16=Yj s rec 16.
Proof.
revert s;induction fields as[|[off key]fields IH];intros s Rec Keys P.
- pose proof(YdFO YZr Yaam caller s eq_refl P)as ->;auto.
- destruct(YacM YZr Yaam caller s(Store(Yfl(strlit "cur_cont")off) (Var Local key)) (fill_resume fields)eq_refl P)as(u & Put & Tail).
destruct(Keys off key(or_introl eq_refl))as(Far & w & W).
destruct(YbE s u _(Var Local key)_ w(Ydy _ _ _ _ Rec)W Put)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Put)as(L & G).
destruct(IH u ltac:(rewrite G;exact Rec)ltac:(intros i k I;destruct(Keys i k(or_intror I))as[B[v V]];split;[exact B|exists v;unfold Ya;rewrite L;exact V])Tail)as[Global Tag].
split;[exact(eq_trans Global G)|rewrite Tag;unfold Yj;apply Other].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;exact(Far(eq_sym Eq)).
Qed.

Lemma Yk9L {F} (caller s:state 64 F)rec:
code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->
Yaht caller Ymh s ->
globals caller=globals s /\Yj caller rec 16=Yj s rec 16.
Proof.
intros C Rec Keys P.
pose proof(YbQe caller s _(YbQe caller s _ P))as Snap.
destruct(YgUZ caller s(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YHX)Snap)as(pc & ls & rt & v & mid & (vs & Args & Look & Clock) & Run & Sh & Path).
injection Args as <-.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with |-context[bool_decide ?P] => assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as <- <- <-.
pose proof(return_state _ _ _ _ Run)as End;subst mid.
destruct v as[[w]|fs|ty fs];try discriminate Sh.
match type of Path with Yaht _ _ ?st=>set(u:=st)in * end.
refine(YkMa YHX caller u rec Rec _ Path).
intros off key In;cbn[YHX List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;(split;[intro Bad;apply(f_equal w2n)in Bad;vm_compute in Bad;discriminate Bad|]).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |-exists _,Ya _ ?k _ =>destruct(Keys k ltac:(cbn[Yfw List.map List.In];intuition))as(x & X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.

Local Abbreviation child_body := (Yh guestFn_start_child).
Local Definition child_start_edges :=
[declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.
Local Example child_start_route_checked:
unique_route child_start_edges Yaqv child_body Qgg.YVf /\
spine_check child_start_edges Yaqv YZr child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition YdmP(p:prog 64):=match p with Dec k _ _(Seq _(Seq(If _(Raise _ _)_)_))=>bool_decide(k=strlit "csnap")|_=>false end.
Local Definition Yh08(f:funname):=bool_decide(f=strlit "start_child").
Local Example child_origins_checked:
YAm YdmP Yl2 Yh08 /\
excludes_site(YhI YdmP Yl2)(fun _=>true)QG.entry_call=true /\
YdmP QG.entry_call=false /\YdmP child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yh1n {F}(start caller:state 64 F)rec:
code start=Yi ->reached QG.entry_call start Qgg.YVf caller ->
FLOOKUP(globals caller)(strlit "cur_cont")=Some(ValWord rec) ->
exists kind,Yj caller rec 16=panSem.Word kind /\(kind=n2w 1 \/kind=n2w 2).
Proof.
intros Code At Cur.
destruct child_start_route_checked as(Route & Stops).
destruct(Ye9 _ _ _ _ _ _ Route Code At)as(en & Origin & Follow).
pose proof(YN _ _ Code _ _ Origin)as Ce.
destruct child_origins_checked as((D0 & P0) & E0 & Off0 & Mk).
assert(Fields:exists cm kind,Ya en(strlit "cm")cm /\Ya en(strlit "kind")kind /\(kind=n2w 1 \/kind=n2w 2) /\YiE en Yfw).
{ destruct(Ygb _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Origin Mk)
as(p & s & AtP & _ & [Bad|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YN _ _ Code _ _ AtP)as Cs.
destruct(YiBQ start s p args _ ls rt Code AtP Call Enter)as(kind & K & Two).
destruct(Yday s args _ ls rt Cs Enter)as(_ & a & b & c & d & x & f & g & h & _ & Cm & Kb & _ & _ & Sc).
exists a,kind;exact(conj Cm(conj K(conj Two Sc))). }
destruct Fields as(cm & kind & Cm & Kind & Two & Scalars).
pose proof(YxG _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(Yaht caller(Dec(strlit "csnap")One(Const(n2w 0))
(Seq YfX YaGe))en)in Path.
pose proof(Yab0 YZr Yaam caller en(strlit "csnap")One(Const(n2w 0))
(Seq YfX YaGe)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(YacM YZr Yaam caller _ YfX YaGe
eq_refl Enter)as(checked & Prefix & Rest).
destruct(YacM YZr Yaam caller checked YbVW _
eq_refl Rest)as(guarded & Guard & Tail).
assert(guarded=checked)by exact(YbYU _ _ _ _ _ Guard);subst guarded.
pose proof(YbQe caller checked _ Tail)as Before.
destruct(YacM YZr Yaam caller checked Yb4P Ymh
eq_refl Before)as(setup & Open & After).
assert(Cc:code checked=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Prefix);exact Ce).
assert(Keep:forall key,List.In key(strlit "cm"::strlit "kind"::Yfw) ->FLOOKUP(locals checked)key=FLOOKUP(locals en)key).
{ intros key In;cbn[Yfw List.map List.In]in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with |-context[FLOOKUP(locals checked)?key]=>rewrite(Ybl key YfX eq_refl _ _ _ Prefix Logic.I)end;
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(CmC:Ya checked(strlit "cm")cm)by(unfold Ya;rewrite Keep by(cbn;auto);exact Cm).
assert(KC:Ya checked(strlit "kind")kind)by(unfold Ya;rewrite Keep by(cbn;auto);exact Kind).
assert(Snap:exists w,Ya checked(strlit "csnap")w).
{ pose proof(YaKV(strlit "csnap")YfX eq_refl _ checked None Prefix Logic.I)as Shape.
unfold YH3 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals checked)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals checked)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W. }
destruct(YbI _ _ checked setup None Open Logic.I)
as(vs & body & ls & rt & value & out & Args & Lookup & Run & _ & ->).
unfold Ya in CmC,KC;cbn[extra.OPT_MMAP eval]in Args;rewrite CmC,KC in Args;injection Args as <-.
pose proof(Yai _ _ _ _ _ _ _ _ _ Cc YavO Lookup)as ->.
assert(Ls:ls=(FEMPTY |+ (strlit "msg",ValWord cm)) |+ (strlit "kind",ValWord kind)).
{ unfold lookup_code in Lookup;rewrite Cc,YavO in Lookup;destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _;reflexivity. }
destruct(YjRX(set_locals ls(dec_clock checked))out kind cm value Cc
ltac:(unfold Ya;cbn[set_locals locals];rewrite Ls,!FLOOKUP_UPDATE;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals];rewrite Ls,!FLOOKUP_UPDATE;reflexivity)Run)as(r & Rc & Tag).
set(z:=set_locals(locals checked)out)in *.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc).
assert(Sz:YiE z(strlit "csnap"::Yfw)).
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w & W);exists w;unfold Ya;change(FLOOKUP(locals checked)key=Some(ValWord w)).
rewrite Keep by(right;right;exact In);exact W. }
destruct(Yk9L caller z r Cz Rc Sz After)as(G & T).
rewrite G in Cur;change(FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Rc in Cur;injection Cur as <-.
exists kind;split;[rewrite T;exact Tag|exact Two].
Qed.
End QdaN.

Module QcOJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import QbCw QT QN QU QaX Qak Qat QdW QJw Qag QaP Qdu Qa3Y QQ QY Qbtx Qgg QgB Qac.
Import lemmas.
Import SourceSemantics.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import Qgg QcZ.
Import QbF.
Import Base.
Import Parameters.
Import panSem.
Import Qiq Qgg QT Qax QaU Qch Ql9 Qbi QcS QQ QaQ Qf9 Qai QcL Qac Qag Qaf Qao QJ QcR Qcl QbG QN QG Qjv Qaw.

Import QkT QdW Qbxj QdaN QaZ Qd5 QkO QrV QZ Qmo QU Qak QaC.
Import panLang.
Open Scope N_scope.

Local Abbreviation YkG := (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) := bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=
match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
| _=>false end.
Local Definition startup_call_mark p := Yavg(strlit "frame_start")p.
Local Definition startup_tail_mark p := Yae8 p || Yaqv p.
Local Example startup_origins_checked:
YAm startup_body_mark Yl2 startup_name /\
YAm startup_call_mark startup_tail_mark Yl2 /\
excludes_site(YhI startup_body_mark Yl2)(fun _=>true)QG.entry_call=true /\
excludes_site(YhI startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true /\
startup_body_mark QG.entry_call=false /\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>startup_name f |_=>false end.
Local Example only_startup_call:
List.forallb startup_call_mark(YeS invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark YkG=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:
Yaqv p=true ->p=Qgg.YVf.
Proof.
unfold Yaqv;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call & Zero).
apply YaNA in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Definition prologue_name(f:funname) := bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark(p:prog 64) :=
match p with Seq _(Dec k _ _(Seq(If _(Dec v _ _ _)_)_)) =>
bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v")
| _=>false end.
Local Definition invokes_prologue(p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>prologue_name f |_=>false end.
Local Definition prologue_call:prog 64:=match YkG with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:
YAm prologue_mark Yl2 prologue_name /\
excludes_site(YhI prologue_mark Yl2)(fun _=>true)QG.entry_call=true /\
prologue_mark QG.entry_call=false /\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:YeS invokes_prologue QG.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:
unique_route[declaration_tail;declaration_tail;seq_first]invokes_prologue YkG prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi evaluate.

Theorem YiQl {F}(start entry:state 64 F):
code start=Yi ->reached QG.entry_call start YkG entry ->
exists caller,Yl entry=Yl caller /\clock entry+1<=clock caller /\
(reached QG.entry_call start Ycq caller \/
reached QG.entry_call start Qgg.YVf caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0 & P0) & (D1 & P1) & E0 & E1 & Off0 & Off1).
destruct(Ygb _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs & _ & _ & Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(Yc9 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply YaNA in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygb _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent & pre & Path & InTail & [Tail|(g & a & l & r & Bad & _)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Ybzv in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call YDi)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qgg.YVf in InTail.
inversion InTail;subst;exact Path.
Qed.

Theorem YkiT {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start prologue en ->
exists entry,reached QG.entry_call start YkG entry /\
Yl en=Yl entry /\clock en+1<=clock entry.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0 & P0) & E0 & Off0 & Mk).
destruct(Ygb _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)
as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(Yc9 invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(Ye9 _ _ _ _ _ _ prologue_route_checked Code At)as(entry & Origin & Follow).
assert(Same:Yl s=Yl entry /\clock s=clock entry).
{ destruct Follow as(b1 & u1 & B1 & R1 & b2 & u2 & B2 & R2 & b3 & u3 & B3 & R3 & _ & <-).
cbn in B1;injection B1 as <-;cbn in B2;injection B2 as <-;cbn in B3;injection B3 as <-.
cbn[Yh guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs & _ & _ & Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
rewrite <-(proj2 Same);change(clock s-1+1<=clock s);lia.
Qed.

 
Theorem YkUC {F}(start en:state 64 F)ev rec:
code start=Yi ->reached QG.entry_call start prologue en ->Ypc en ev rec ->
exists x,reached QG.entry_call start Ycq x /\Yl en=Yl x /\clock en+2<=clock x.
Proof.
intros Code Visit Root.
destruct(YkiT start en Code Visit)as(entry & At & Same & Tick).
destruct(YiQl start entry Code At)as(x & Same2 & Tick2 & [Launch|Child]).
- exists x;split;[exact Launch|split;[exact(eq_trans Same Same2)|lia]].
- exfalso.
assert(Rx:Ypc x ev rec)by(change(Ypc(Yl x)ev rec);rewrite <-Same2,<-Same;exact Root).
destruct Rx as(_ & Cur & Zero).
destruct(Yh1n start x rec Code Child Cur)as(kind & Tag & Two).
rewrite Zero in Tag;injection Tag as Bad;destruct Two as[-> | ->];vm_compute in Bad;discriminate Bad.
Qed.

Local Lemma YhJX {F} k sh f args q(s t:state 64 F)r:
evaluate(DecCall k sh f args q,s)=(r,t) ->r<>Some Error ->r<>Some TimeOut ->clock t+1<=clock s.
Proof.
intros E Ne Nt;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|injection E as <- _;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]in E;[|injection E as <- _;contradiction].
destruct(clock s=?0)eqn:Z in E;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B in E.
pose proof(evaluate_clock _ _ _ _ B)as Cu;change(clock u<=clock s-1)in Cu.
destruct o as[[| | | |v|tag v|e]|];try(injection E as <- <-;first[contradiction|change(clock u+1<=clock s);lia]).
destruct(_ && _)%bool in E;[|injection E as <- _;contradiction].
destruct(evaluate(q,_))as[o t']eqn:Q in E;injection E as _ <-.
pose proof(evaluate_clock _ _ _ _ Q)as Ct;change(clock t'<=clock u)in Ct.
change(clock t'+1<=clock s);lia.
Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Yug with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:Yug=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Theorem YhRM {F}(s t:state 64 F)ev msg r:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->
evaluate(prologue,s)=(r,t) ->YasC r ->~YiL s msg ->clock t+1<=clock s.
Proof.
intros Ev Ptr E Exit Busy.
assert(Ne:r<>Some Error)by(intros ->;exact Exit).
assert(Nt:r<>Some TimeOut)by(intros ->;exact Exit).
destruct(Yaor s t ev msg r Ev Ptr E Ne)as(DP & DT).
destruct(Yj s msg 136)as[flag]eqn:Flag.
assert(Nz:flag<>n2w 0)by(intros ->;apply Busy;exists(n2w 0);auto).
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
pose proof(YUX s ev msg Ev DP Ptr)as Read;unfold Ya7,Yfl in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq Yug YjT,YBV s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
set(st:=YBV s msg)in *.
destruct(evaluate(Seq Yug YjT,st))as[o u]eqn:Main;injection E as -> <-.
change(clock u+1<=clock s);change(clock s)with(clock st).
pose proof(YNt st _ _ flag(Ybc st(strlit "msg")msg(n2w 136)eq_refl)DT Flag)as Rf.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st(panLang.Load One(increment(strlit "msg")(n2w 136)))with
|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Rf;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
rewrite evaluate_eqn in Main;cbn[evaluate_body]in Main;rewrite fix_clock_evaluate in Main.
destruct(evaluate(Yug,st))as[o1 u1]eqn:Pre.
assert(First:o1<>Some Error ->o1<>Some TimeOut ->clock u1+1<=clock st).
{ intros Ne1 Nt1;rewrite prologue_prefix_shape,evaluate_eqn in Pre;cbn[evaluate_body]in Pre;rewrite G in Pre.
change(evaluate(guarded_transfer,st)=(o1,u1))in Pre.
unfold guarded_transfer in Pre;cbn[Yug prologue Yh guestFn_frame_prologue body]in Pre.
rewrite evaluate_eqn in Pre;cbn[evaluate_body]in Pre.
destruct(eval _ _)as[v|]in Pre;[|injection Pre as <- _;contradiction].
destruct(bool_decide _)in Pre;[|injection Pre as <- _;contradiction].
lazymatch type of Pre with context[evaluate(?p,?st1)]=>destruct(evaluate(p,st1))as[o2 u2]eqn:B in Pre end.
injection Pre as -> <-.
exact(YhJX _ _ _ _ _ _ _ _ B Ne1 Nt1). }
destruct o1 as[o1|].
- injection Main as <- <-;exact(First Ne Nt).
- pose proof(First ltac:(discriminate)ltac:(discriminate))as A.
pose proof(evaluate_clock _ _ _ _ Main);lia.
Qed.

 
Theorem YhRN {F}(start en fin:state 64 F)r ev rec msg:
code start=Yi ->reached QG.entry_call start prologue en ->Ypc en ev rec ->
Yj en ev 112=panSem.Word msg ->evaluate(prologue,en)=(r,fin) ->YasC r ->~YiL en msg ->
exists x,reached QG.entry_call start Ycq x /\Yl en=Yl x /\clock fin+3<=clock x.
Proof.
intros Code Visit Root Ptr Run Exit Busy.
destruct(YkUC start en ev rec Code Visit Root)as(x & Launch & Same & Tick).
pose proof(YhRM en fin ev msg r(proj1 Root)Ptr Run Exit Busy).
exists x;split;[exact Launch|split;[exact Same|lia]].
Qed.
End QcOJ.

Module Qa1s.
 
Import Q81.
Import Qb5m Qa96 QIR QMY Q1o QauU Qbm QaI QrE QaR QK9.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgD QaCk QbM Qas QY QT QU QdI QbC QZ QaD QQ Qab Qdp QJ Qac QbW Qub QaNm QcU QabZ Qic QaLh Qie Qaq QaO Qad QaT QcC.
Import alignment.
Import Qalh Qac.
Import lemmas.
Import QAw QSR QIR QMY QrK Qj8 QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpM QY QT Qah Qb1 Qkj QU Qns Qyc Qc5 QbC Qce QZ Qap Qbg QhX QaE Qfn QaV QQ QaQ QdH Qfc QuT Q7n QyY Qab Qbq Qjn QAE QeG Qao QJ QaW Qbv Qag Qm9 Qes QhK Qft Qaa QaR QN QG QdE Qad Qbl QDL.
Import Qa10 QatF QadI QCc Qno Qtf QrF Qae.
Import HostMemory.
Import QaOL Qa95 QakC QdL Qaq QaT QbW.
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
Import Parameters.
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Import QIR Qbo QaR Qub QOx.
Import QaIJ QaNl Qa9 QaI Qbm QMY Q1o QrE.
Import HostMemory.
Import Qbf.
Import QT.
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
Import Parameters.
Import QbX QY QNj QLt QZ QaD QrK Qj8 QK9 QNM QN Qaq Qar QaO Qad QaT QcC.
Import QIR Qbo QaR Qub QOx.
Import QaIJ QaNl Qa9 QaI Qbm QMY Q1o QrE.
Import HostMemory.
Import Qaz6 QbUn Ql2 Qbge QQ Qaf Qaa QU QaL QbI.
Import QaNm QbUo Qa9y QbT Qmy Qayq QdL QaOL QakC Qa4 QON Qbb.
Import QMY Q1o QSR Q0t QaSL Qa96 QaRn Qalz Qbma.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition message_offsets:=[16;24;32;152;160].
 
Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {Yj6:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yj s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=YoW s tx fence /\words_kept msg s.

Lemma message_words_keep(s t:S)msg:
(forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.

Lemma message_offset_bound i:List.In i message_offsets ->16<=i /\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. Qed.
Lemma message_words_low(s t:S)bs tx msg fence first owns hp:
YZ s bs tx msg fence first owns ->Yo s hp ->
(forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _)H K i I;pose proof(message_offset_bound i I).
pose proof(Yl8 s h hp Ptr H)as Eq;subst h.
unfold Yj;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region(s t:S)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->
(forall a,YA fence(w2n first-w2n fence)a ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h & _ & _ & _ & Ptr & _ & _ & _ & _ & Fm & Mf & Fh & _)K i I;pose proof(message_offset_bound i I).
unfold Yj;apply K;unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YH<=w2n tx) (s t:S):
YZ s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yep tx log s ->(untouched_message msg)s tx fence ->
Yep tx log t /\(untouched_message msg)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St & Words).
destruct(Qalz.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F & U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:
YZ e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+YH<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
(forall i,List.In i message_offsets ->Yj site msg i=Yj e msg i) ->
Yep tx log e ->(untouched_message msg)e tx fence ->
Yep tx log site /\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee(St & Words).
destruct(QSR.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
YZ e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+YH<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yep tx log e ->(untouched_message msg)e tx fence ->
Yep tx log site /\(untouched_message msg)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee(St & Words).
destruct(Q0t.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe & U).
refine(conj Fe(conj U(message_words_keep e site msg(message_words_low e site bs tx msg fence first owns hp G H _)Words))).
pose proof G as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(YBg in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YLr in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owns bs 80 ->owns fence(w2n first-w2n fence) ->YaCm s in_block row dst key owns ->
owns tx 72 ->owns log YH ->
Yep tx log s ->(untouched_message msg)s tx fence ->
Yep tx log t /\(untouched_message msg)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St & Words).
destruct(QaSL.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe & U).
pose proof(proj1(YawM s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a K))Words))).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:
YZ s bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
owns bs 80 ->owns tx 72 ->owns log YH ->
List.In row tx_rows ->record_offset row<>32 ->
Yj s tx(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Yb5(record_key_size row)owns key ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yep tx log s ->(untouched_message msg)s tx fence ->
Yep tx log t /\(untouched_message msg)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St & Words).
destruct(Qa96.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe & U).
pose proof(proj1(YawM s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a R))Words))).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:
mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YH ->Ybt s log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->YZ s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Yep tx log s ->(untouched_message msg)s tx fence ->
Yep tx log t /\(untouched_message msg)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J & Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links & J0)St.
pose proof R as(h & os & fs & ws0 & Ptr & Ah & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & Tr & _ & _ & _ & Bounds).
destruct(Ybg s tx _ _ spec Tr Member)as(xs & q & ys & _ & (Dd & _) & _).
destruct(Yb32 s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write & Je).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YU5 s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yau en).
{ refine(YMx s en bs tx msg fence first h top owns log YH 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:YoW en tx fence).
{ destruct St as(St & _);refine(Ybmj s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold Yj;apply Write;
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg(message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))
as((Lf & Jf) & Sf).
split;[exact(conj(Yb8 fin t End Lf)(YA1 fin t tx log End Jf))|].
change((untouched_message msg) (Yl t)tx fence);rewrite End.
exact Sf.
Qed.

Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:
YZ e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
Ya50 e site bs tx msg owns ->
w2n log+YH<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yep tx log e ->(untouched_message msg)e tx fence ->
Yep tx log site /\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L Fee(St & Words).
assert(W:forall i,List.In i message_offsets ->Yj site msg i=Yj e msg i).
{ pose proof A as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _ & _ & Bl & Tr & Wa & Gr & _).
intros i In;pose proof(message_offset_bound i In).
unfold Yj;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Qbma.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe & U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.

 
Lemma message_words_field(s t:S)bs tx msg fence first owns hp off:
YZ s bs tx msg fence first owns ->Yo s hp ->off<=168 ->~List.In off message_offsets ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Mf & Fh & _)H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(Yl8 s h hp Ptr H)as Eq;subst h.
unfold Yj;apply K;[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.

End Words.
End Qa1s.

Module QbEt.
 
Import lemmas.
Import QAw QSR QIR QMY QrK Qj8 QaD.
Import Qa1s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpM QY QT Qah Qb1 Qkj QU Qns Qyc Qc5 QbC Qce QZ Qap Qbg QhX QaE Qfn QaV QQ QaQ QdH Qfc QuT Q7n QyY Qab Qbq Qjn QAE QeG Qao QJ QaW Qbv Qag Qm9 Qes QhK Qft Qaa QaR QN QG QdE Qad Qbl QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa10 QatF QadI QCc Qno Qtf QrF Qae.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+YH<=w2n tx.
Definition depth_journal(s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s /\
Yep tx log s /\(untouched_message msg)s tx fence.

Lemma depth_journal_frame(s t:S):
YG ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0 & Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & Fm & Msg & End & _).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)
(message_words_field s t bs tx msg fence first owns hp 48 Gr Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)
(fun a Fit Ne=>Keep a Ne ltac:(lia))) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in * by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls(en z:S)r:
mapped en ->YD en ev ->YG ev ->YdJ ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(YaX,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:YdX YaX en depth_journal YaX).
{ refine(YbdT en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbQ YaX en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.

End Words.
End QbEt.

Module QdaO.
 
Import QaD.
Import QRk Qalh QSR QrK Qj8.
Import Qa1s QbEt.
Import QKV Qan1.
Import Qaz3 QaA6 QbC Qh5 Qbc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV7 Qbg QZ QaE Qac Qaa Qae QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Import Q7n Qm9 Qes Qfn QaR QhK QfG Qaq QfU Qy7 QRT QarL Qc5 Qd7 Qadw Qiu QbM QhJ Qa2 Qad Qbx Qa9 QHM QHN.
Import QsF QazH.
Import Qbe Qan3 QT QalS QAV Qqv Qbw QaE Qbr QQ QMe Qab QJ Qag Qd1 QN Qik Qam.

Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@Yps f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qik.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbP 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yps in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import QAw QadI QatF QFo Qno Qtf QaW.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal(en z:S)r:
mapped en ->YD en ev ->YG ev ->YdJ ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(YaF,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall gate,reached YaF en Yy6 gate ->P gate ->YaqV gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->Yyh f=true ->f<>strlit "memcpy" ->YJ site f args ->
reached YaF en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->off<>24 ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St)hp top i Hi AA AK A B C Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)
_ _ Dom Byte _ LogBefore Count
(message_words_field s t bs tx msg fence first R hp i(proj1 Gr)Ptr Hi ltac:(unfold message_offsets;cbn;lia)Keep)Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h & _ & _ & _ & Ptr0 & _ & _ & _ & _ & Lo & Fit & End & _).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yad5 s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+ refine(YwK s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg
Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,
R fence(w2n first-w2n fence) ->
reached YaF en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->YdX root initial(Live R)q) ->
site_invariant_check(fun q=>extra q ||YaAS q)(fun q f=>outside_copy f &&mark q f)root=true ->
YdX root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Ya6c root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms(Ydf no_reads YgZ q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+ pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:YD s ev)by(unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(YKN _ _ _ _ _ Run Good)as ->.
destruct(YaGL _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yavj en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(QarL.Y2p _ _ _ _ Run)as[v V].
destruct(YKT YVO YnV dispatch_writer_exclusion YaF FEMPTY dispatch_message_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yo;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbE s t _ _ _ _(Ybc s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbE s t _ _ _ _(Ybc s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(YKN _ _ _ _ _ Run Good)as ->.
destruct(YaqU _ _ Frame)as(i & Inside & ->).
pose proof(proj2(Ybi _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yo;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(Ysh s t _ _(ev+n2w i)%w scratchStart Ms(Ydy s _ ev i SiteEv)
ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(QarL.Y2p _ _ _ _ Run)as[v V].
destruct(YKT Y3e YnV dispatch_frame_nested YaF FEMPTY dispatch_frame_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w & ->).
unfold Yj;apply(proj2(proj2(YbE s t _ _ _ _(Ydy s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:YD x ev)by(unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(YbP 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcG x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Yae3 x y args body ls rt ret(proj1 Mx)Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h(Yaa h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ymq h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(Ya3Q f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yo y hp)by(unfold Yo;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YgH body(set_locals ls(dec_clock x))a(proj1 Mx)
(Ya2n x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
* exact(YgH body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx)
(YSz x _ _ _ _ _ ev _(proj1 Mx)Cur(YZP ev Rec)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+ pose proof(YbQ YaF en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaN _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur
(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:YdX YaF en P Yy6).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(Ybd1 s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yaa h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ymq _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
pose proof(YP _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yaa h(n2w 24))in *.
set(R:=Yag owns h top).
assert(Expanded:YZ mid bs tx msg fence first R).
{ refine(Y8S s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ymq _ _)ltac:(lia)
(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_ & Cat) & Sep) & Rest) & Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:YaAp mid ev msg).
{ exact(Ya15 s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Yj8 mid site x ->YNV site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Yj8(fun _=>false)YNV(or_introl Region)To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)
as((((Rt & Cat) & Sep) & Rest) & Extra).
exact(conj(conj(conj(conj(Yd4 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:YdX YaF en P YaF).
{ refine(Check owns en YaF copy_leaf Y00 Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.

End Words.
End QdaO.

Module QdaP.
 
Import Qalh QSR QrK Qj8 QaD.
Import Qa1s QbEt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QAw QadI QatF QiN QfU Qaa Qao Qak Qap QY Qbo Qbg.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:
mapped en ->Yf0 en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached YaF en site x ->YJ site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YaPJ _ _ _ Here(or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(YmM 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(Yaqc x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(Y2X call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:Yo z hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top
(N.le_refl _)_ _ D B _ LogBefore _
(message_words_field call z bs tx msg fence first owns hp 48(proj1 Gr)Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)W)Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YHT call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(YwK call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold Yj;apply Keep;right;lia.
Qed.
End Dispatch.

End Words.
End QdaP.

Module QcOK.
 
Import alignment.
Import QS0 QaSL Qalh QMY QIR QaV4 QrK Qb5 Qck QbT Qf8.
Import Qa1s QbEt.
Import Qan1 Qy7 Qce.
Import QaE Qbq Qqv Qar6 Qars QKA QyY Qaeq QFo QRk QaxU QfU QsF QDL QaoK QarO.
Import QR2.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import extra.
Import QcT QaO Qar QauS QaV4 QfT QwC QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Import QarN Qard QaWm.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal(s t:S)side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(YBg side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YLr side bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaCm s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed & Fee & St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
mapped start ->reached QG.entry_call start(YkU transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ynp transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed & Saved);destruct KeyAt as(bs0 & Bs0 & Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YA0 x transaction_code body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->mapped x ->
(field=QfT.Ysz \/field=block_reads) ->
(exists key,Ya x(strlit "addr")key /\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed & Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key & Named & Query).
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(YA0 x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(Ya x(strlit "addr")actual)in Actual;
unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub
ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(mark_journal call z(Some true)YaC dst key(n2w 1)v Sub
ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.

End Words.
End QcOK.

Module QdaQ.
 
Import Qalh QSR QrK Qj8.
Import QbEt.
Import Qbka.
Import Qa1s QcOK.
Import Qan1 Qy7 Qce.
Import QaE Qbq Qqv Qar6 Qars QKA QyY Qaeq QFo QRk QaxU QfU QsF QDL QaoK QarO.
Import QR2.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import extra.
Import QcT QaO Qar QauS QaV4 QfT QwC QbT Qb5 QaT Qbb Qcq Qbm QaI QoG Qak Qby Qah.
Import QarN Qard QaWm.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).



Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:
mapped en ->YG ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u ->
(forall b len,base b len ->owns b len) ->
Yyh(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->
reached YaF en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yaf o ->
lower<=clock z ->YD call ev ->P call ->
YD en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(YaPP q _ args W Outer Here eq_refl). }
unfold YNV in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Ya3D q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Ya3b q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Ya3a mid u z q key ev p ls rt o lower P(fun _=>False)
(proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YzE s msg dst).
{ assert(EvMid:YD mid ev).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Ya3c mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YrT key top addresses Al Size)].
Qed.
End Storage.

End Words.
End QdaQ.

Module Qcyj.
 
Import Qalh QSR QrK Qj8 QaD.
Import Qa1s QbEt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->Yyh f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness & Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yyh in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YaMU x z f args body ls rt r P lower YuB account_leaf 5 M _ _ _ Non
(YaL3 f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply Y2B in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(YacD a A)as[tab ->].
destruct(YTh tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YkU tab)(strlit "htab_set")(Ynp tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbQ body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
destruct(YcG u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(Y3g(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top & Top & Grow).
destruct(Y3f sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbD name _(Ybw name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbD _ _(Ybw _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+ exact(YHT sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbD _ _(Ybw _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YUv input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.

End Words.
End Qcyj.

Module QcOL.
 
Import Qaa7 Qalh QbAJ QbuV QbAK Qa7w Qbka Qb5k Qb5l QaD.
Import Qa1s QbEt QdaO QdaP QcOK QdaQ Qcyj.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Words.
Context {Yj6:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yag
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=
forall depth,reached Yax after YaX depth ->
Yx depth=Yx after ->
~(exists te,Yj after msg 8=Word te /\Yj after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->
reached YaX depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YD call frame ->J frame call ->J frame y.

End Tail.

End Words.
End QcOL.

Module QdaR.
 
Import QbZx QSR Qalh QaZc Qj8 QaD.
Import Qa1s QbEt QcOL.
Import QaPx QaEm QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Section Words.
Context {Yj6:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YG frame ->Ysb after msg bs ->
YOT after msg stop ->Yc8 after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+YH<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YaAE depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof(YbQ YaX depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y7g=Some(ValWord msg)).
{ apply(YeC call frame 112 msg Active(Yca call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ysb call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold Yj in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydq raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(YbCs call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep
(message_words_low call head bs tx msg fence first owns written(proj1(proj1(proj1 Live)))H(fun a Fit _=>Keep a(or_introl Fit)))Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(YP _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.

End Words.
End QdaR.

Module QbIe.
 
Import QIR QMY QSR Qalz QaD Qj8 Qaz.
Import Qa1s.
Import QavX QZB Qaiq Qair QaCO.
Import Qcr QV7 Qbv QhN Qcv.
Import QatG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaub Qzv Qagl Q3N QSP QKu.
Section Words.
Context {Yj6:MessageWords}.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya7N:forallb(phrase_tree_check YuB account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback(msg bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log /\w2n log+YH<=w2n tx /\
Yep tx log u /\(untouched_message msg)u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).

Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan(b:prog 64):=YeM(fun q=>YuB q ||Yk6 q) (phrase_tree_check YuB account_leaf 8)b.
Lemma getter_plan: reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k(call z:S)body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YDq s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,YuB q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaU o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply Y2B in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(YacD a A)as[tab ->].
destruct(YTh tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YkU tab)(strlit "htab_set")(Ynp tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YJ q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbQ body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
destruct(YcG u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(Y3g(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top & Top & Grow).
destruct(Y3f sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbD name _(Ybw name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbD _ _(Ybw _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA t msg).
{ exact(YHT sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as <-.
exact(YGS sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
* exact(Yvn sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
* pose proof(YvM sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YUv input ctxt s0 k sub t a v D Reach High Run).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbD _ _(Ybw _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YUv input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:YdX body call Live body).
{ refine(YZN body call Live(fun q=>YuB q ||Yk6 q) (phrase_tree_check YuB account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaN _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms(Ydf no_reads YgZ a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(YbQ body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaN _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YaGc body call Live lower YuB account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YG ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qcr.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.

End Words.
End QbIe.

Module QdaS.
 
Import Qazu Q0t Qa2 Qj8 QaD QIR QMY Qaz.
Import Qa1s QbIe.
Import QavX QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Section Words.
Context {Yj6:MessageWords}.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)YkB=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->
owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
YZ entry bs tx msg fence first owns ->Yh0 entry written second ->
loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey & KeyLog & LogTx & Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbQ _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Ya75 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkB)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOq _ _ _ _ Re)(Yad _ _ _ D)).
pose proof(YvM entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(Yv(auth_row written a0))with written in L;lia. }
destruct(YaJU entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YZo o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(YaQV entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(YbD _ _(Ybw _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.

End Words.
End QdaS.

Module QdNG.
 
Import QbxH QaSL QIR QMY Qb9 Qalh Qaz6.
Import Qa1s QbEt.
Import QavX QZB Qaiq Qair QaCO.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import QbuW.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.

Import QaV4 QcT QfT QwC Qah QbZy.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).

Theorem journal_loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YG ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(YkU field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ynp field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->(live call /\Yc4 call tx) ->Yep tx log call ->(untouched_message msg)call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ call bs tx msg fence first Kx /\Yb5 20 Kx key
end) ->(live z /\Yc4 z tx) /\Yep tx log z /\(untouched_message msg)z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set") (Ynp field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(YA0 x field body ls rt(proj1 Mx)En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(YBg side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj call(YLr side bs tx msg)(record_offset row)=Word dst ->
YZ call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=YaC) /\Yb5(record_key_size row)Kx actual|None=>True end) ->
Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->
Yep tx log z /\(untouched_message msg)z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v
(YhY call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only & Size & Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b & len & O & C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply(Some true)YaC Kx ltac:(apply in_or_app;right;now left)I Slot R
(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R
ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yaha start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns
ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YA;rewrite(Ynn key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yj call msg 152=Word tab);unfold Yj.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.

End Words.
End QdNG.

Module QdaT.
 
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import Qa1s QbIe.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynx root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s YiA en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
live larger en /\Yb5 32 larger hp /\(Yc4 s tx ->Yc4 en tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(Yl8 _ hq hp Hq H)as ->.
destruct(YbNm s t hp clen _ _ _ ret Ms H Cap Clen(Yabk start s M Base Root)Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ymq hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n YF)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:YZ en bs tx msg fence first larger).
{ refine(Ya83 s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)
ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold YA].
rewrite(Ynn hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.

End Words.
End QdaT.

Module QdNH.
 
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import Qa1s QbIe.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QbAL QbuX Qh5 Qbo.
Import Qa1s QdaT.
Section Words.
Context {Yj6:MessageWords}.
Theorem reserved_set_code(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\Yc4 x tx in
(forall en x y v dst desc,reached root s YiA en ->reached YiA en(Yh guestFn_jset)x ->
Yb5 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->
Yj x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
(forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
live owns s ->Yc4 s tx ->(live owns t /\Yc4 t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback msg bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yl y=Yl x ->Q x ->Q y).
{ intros x y My E((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Yc4(Yl y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y(_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YbNk en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(Yn _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L
(Nm _(or_intror(or_intror(or_introl eq_refl))))
(message_words_low x y bs tx msg fence first larger h0(proj1(proj1(proj1(proj2 Jx)))) (table_heap_before _ _ _ _ Fm) (fun a Fit _=>table_older_words _ _ _ _ Fm a Fit))Fee St). }
destruct(Same fin t(YP _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yd4 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.

End Words.
End QdNH.

Module QdNI.
 
Import QaO.
Import Qazu Q0t QSR QbdO Qaz Qf8 Qalz Qj8 QaRn QaT.
Import QbIe.
Import Qagk Qa3 QaV QbC QfG.
Import Qb5n Qb5o QaGX QrW QaOI QaFH Qqw Qd7 QaW QdI QaA Qas Qh5 QJ.
Import Qa1s QdNH.
Import QU.
Import QbM.
Import QatG Qawt QZB Qair.
Import Qay9 QpP.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.


Import Qbkb Q58 QIP QaIR Qdp QbT Qmd Qah Qax Qiu Q2p QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QbAL QbuX Qh5 Qbo.
Import Qa1s QdaT.
Section Words.
Context {Yj6:MessageWords}.

Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy call ->
reached Ycy call YiC hs ->Ya hs(strlit "authority")key ->Yb5 20 owns key ->
lreach YiC hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yaf o ->lower<=clock t ->
YG child ->(forall a len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->
YbH bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yj head msg 152=Word tab ->
(forall x,reached Ycy call(Yh guestFn_jset)x ->Ybt x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycy call p x ->Ya x(strlit "addr")key ->Yb5 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->Yc4 x tx ->(live R y /\Yc4 y tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
live owns s ->Yc4 s tx ->(live owns t /\Yc4 t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Yn _ _ _ _ _ _ Hs(Yac _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YaNu call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(Yaig hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcG u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base(Yn _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ykg)ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (Yn _ _ _ _ _ _ Visit Rj))ltac:(left;apply Sub;left;right;split;reflexivity)
_ _ _(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
YiA en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X & RX)EvalX.
pose proof(YaN _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp /\len=32))p x y v(fun _ _ O=>or_introl O)Kind
(Yn _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.

End Words.
End QdNI.

Module QdNJ.
 
Import Qazu QaRn Qalz QCT QDp QaT.
Import Qa1s QbIe.
Import QZB.
Import QbZB Qb5p QIr Q3N Qm9 QRV QW1 QAy QT9.
Import QbK8 QdI Q83.
Import QdL.
Import QbHT QbDH QbDG Qa0g Qix Qax7 Qge.
Import Qzv.
Import QaCk.
Import QaX1 Qa4A Qa1f.
Import Qay9 QpP.
Import QatG.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import Qaz6 QamX QaT Qbb.
Import Qaqz Qaow Qaub Qagl QKu QhK QWB Qap QZ QmP QbT Qdp QaWm QfG Qb9 Qes Qfn.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\YbA s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start commit en ->lower<=clock t ->
Ybt en log ->
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->YG ev ->
YbH bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->Yj head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(Yc4 en tx ->Yc4 t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(Yc4 en tx ->Yc4 x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(Ybpp start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold Yo;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold Yj;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YDb s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YVK s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y1w en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YQn u v value Mu(YabG u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym2 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:Ybt u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YbJL start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YyG en u tx(proj1 Map)Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(Yx3 en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns YvT dst key val value
Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(YaxW en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(YP _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.

End Words.
End QdNJ.

Module QdNK.
 
Import Qazu QSR Qalz Qj8.
Import Qa1s QbIe.
Import QavX QZB Qaiq QOx.
Import Qbo QbZD.
Import QatG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.

Import QQP Qafw QAw Qavz QadI QatF QG Qap QY QZ Qbg Qc5 Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qaub Qzv Qagl Q3N QSP QKu.
Section Words.
Context {Yj6:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).


Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->
YG ev ->owns fence(w2n first-w2n fence) ->
evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->
evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0 & Rows0);split;[|exact(YDq ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YbNo s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YP _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_ & _ & (h & a0 & b0 & H & Al & Cap & _) & _) & _) & _).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0) & J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region
Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA y msg).
{ exact(YHT sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(Yl8 sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YGS sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
* exact(Yvn sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
* pose proof(YvM sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
* refine(YwK sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.

End Words.
End QdNK.

Module QdNL.
 
Import Qbma Qazu Qa2 Qj8 QaD Qah.
Import Qa1s QbIe.
Import QavX QZB Qaiq QOx.
Import QU.
Import Qbqc.
Import QY.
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

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QAw QadI QatF Qap Qb1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatG Qagk QaFH Qazq QXd QdP.

Import Qbsm Qa95 QbeT Ql2 Qtl Qah Qig Qcr QaR Qes Qa9 Qh5.
Section Words.
Context {Yj6:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0(watch:word 64->Prop)child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygk head ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->
lreach Ygk head q u ->YJ q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(body,entry)=(o,t) ->Yaf o ->
Yo head initial ->w2n initial<=w2n Yy ->
Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->
YG child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0 /\len=24)in
live entry /\Yc4 entry tx ->cache_below entry written ->
(live t /\Yc4 t tx) /\cache_below t written /\
(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0)Below.
pose proof(YbnD head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Ybbz head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(Yayr _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(Yoy _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(YvM entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbD journal_key _(Ybw journal_key 10)(Yh guestFn_htab_set)
ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YbRR entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

End Words.
End QdNL.

Module QdNM.
 
Import Qazu Qbsn QaSL Qalz Qf8 Qaz QaT QaO.
Import Qa1s QbIe QdaS.
Import QavX QZB Qair.
Import Qay9 QpP.
Import QatG Qh5.
Import QbC QU Qao.
Import Qbso QaJV QadC QaiF QYx Qdp QaR.
Import Qar.
Import Qaj QQ Qbv Qbg.
Import Qae Qc5 Qap.
Import QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaV QarP QaS Qan Qbw Qad6 QYx QrW Qbr QdH Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdq QiM Qvn Qmd Qax Qih Qaub QAw QaFX Qtf QCc Q7X Qcn QcH Qh0 QN6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq Qzv QKu QFo QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.

Import QXd QbZG QOr QakV QaB QEc QlG QbuW QaA Qas QwC QcT QfT.
Section Words.
Context {Yj6:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ymj x ->
QJ.entry_call x(strlit "recover_authority")[Ytu]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
YG child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child in

(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->
Yj head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yaf o ->
live x /\Yc4 x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Ykn owns key)written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child owns(fun p len=>p=key /\len=24)t /\Yc4 t tx /\Yb5 20(Ykn owns key)key /\
(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YJ Ymj(strlit "recover_authority")[Ytu])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z Ymj child[Ytu]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YP _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YP _ _ _ _ Run Mx).
destruct(Ydi u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(YbaP call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaB _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(YTh warm_addresses call mid None(proj1 Mc)SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(YA0 call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:YZ sub bs tx msg fence first(Ykn owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(YyX z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Ykn owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final & RowsF).
pose proof(YP _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own)Order Fr fin t Mf(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YDq fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z Ymj[Ytu]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v
Full ltac:(now left)I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.

End Words.
End QdNM.

Module QdNN.
 
Import Q0t QSR QIR QMY QaD Qj8 QfN.
Import Qa1s.
Import QavX QZB Qaiq Qair QaCO.
Import Qawt.
Import Qay9 QpP.
Import QatG.
Import QN6 QWB.
Import Qa2 Qau Qaj Q8g.
Import Qft Qag Qmc Qdd.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qa3r Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Import QtM.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Import QtM.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import QtM.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import Qbn QBS Qaah Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Q7V QMe Qd1 Qbv.
Import QamX QW1 QRV Qar Qa4.
Local Opaque evaluate Yi guestAst.

Import Q8O QW1 Q83 QavA.

Import QAw QCc QaFX Qarb Qa2Z Qa6 QfU Qain QabH Qfc QdH Qap Qae Q7X QamX QdZ.
Import QaLy Q8g QaiH Q62 Q6G QQN QaR Qes QIq QZ QhK QfG QWB Qaq QY QOx Qix Qbx Qa4 Qno QN9 Qbn.
Import QtM.

Import Qaub QV8 QFo QLQ Qzv QKu Qazu.
Import Qa1s QbIe.
Section Words.
Context {Yj6:MessageWords}.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after child ->
reached Yax after YaX depth ->Yx depth=Yx after ->
reached YaX depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->YaU r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit child msg tab a)child addresses Ex in
live entry /\Yc4 entry tx ->(live t /\Yc4 t tx) /\
(owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yep tx log entry ->(untouched_message msg)entry tx fence ->
Yep tx log t /\(untouched_message msg)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr & _ & rec0 & Cur & Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y4L entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(YvM entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:Ya9 start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry pl D Origin
(Yn _ _ _ _ _ _ At Rel)Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y65 input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(Yhk after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next & Hn & Grow).
unfold Yo in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbD key _(Ybw key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YjH entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qah.entry_ok journal_key Yq1)(functions guestAst)=true /\
keeps_key journal_key Yq1 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(Yao _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);
apply Names;cbn;tauto. }
destruct(YFU _ depth(proj1 M)To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(Y5k depth entry _(YN _ _(proj1 M)_ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(YadZ input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(YaiI entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWc entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(Yd7 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YapE entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry a D Origin
(Yn _ _ _ _ _ _ At Rel)NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(Y4X child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+ destruct(YU4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yaox t tx hp top Rows Sp1))))|].
split.
* unfold Yj in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.

End Words.
End QdNN.

Module QdNO.
 
Import QIR QMY QSR Qalz QaD Qj8 Qaz.

Import Q0t.
Import Qa1s.
Import QavX QZB Qaiq Qair QaCO.
Import QbPq.
Import Qay9 QpP.
Import QatG.
Import Qah.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import QaDX Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import QaIZ Qaub Qazu QaEh Qzv QKu QOx Qix QSP QWB Q3N QrW QN6.
Import Qa1s QbIe.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)ev addresses Ex u /\Yc4 u tx).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Theorem authorization_key_write(s t:S):
mapped s ->YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay & (Sc & Ix) & Tb & Wt) & Seed) & Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(Yl8 s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply YlI;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(YbCu s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>YbJD s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt & Ixt).
split;[|exact(Ya03 s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Yvn s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(YvM s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct Inside;lia.
+ subst a;right;destruct Fr as(Low & High & _);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
+ subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call(YkU tab)u ->
YJ(YkU tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Theorem loop_key_sites lower(origin:S)body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->
reached Ycy origin body call ->mapped call ->
YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & dst & ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydm Ycy=true)
(Yn _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
destruct(YcG x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjn en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog
_ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ykg.
- intros;apply W;lia.
Qed.
End Storage.

End Words.
End QdNO.

Module QdNP.
 
Import Q0t QSR QIR QMY QaD Qj8 QfN.
Import Qa1s.
Import QavX QZB Qaiq QOx.
Import QbZJ.
Import Qay9 QpP.
Import QatG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN QfT QwC Q9P QdZ Qan Qht Qcp QCM Qaz QQP QaE Qawr Qast QP6 QFo QiN Qam QfU Qqv Qy7 QHM QHN.
Import Qaeh QWB Qawc Qain QavR QavS QatY Qal7 QN5 Qbv QKV Qan1 QarO Qars QKA QsF Qama QbC.
Import Qap QLQ QDi Q3u QSP QrW QbI Qiu Qjn Qbr QcZ.

Import QN6 Qagl Qzv Q5V.

Import QAV Qbw Qah.

Import Qaub QAw QatF QadI Qan3 Qbe Qik.
Import HostMemory.
Section Words.
Context {Yj6:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@Yps f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qik.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbP 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yps in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.



Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a)frame addresses Ex in
mapped x ->YD x frame ->YG frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->Yps f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call /\Yc4 call tx ->(live t /\Yc4 t tx) /\
(w2n log+YH<=w2n tx ->Yep tx log call ->(untouched_message msg)call tx fence ->
Yep tx log t /\(untouched_message msg)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv & Gr & (Cold & Cache) & Fields) & Rows0).
destruct Inv as(Lay & Scan & Tabs & Watch).
assert(Old:forall a,YiS pl bo a \/Yit frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YbCt x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _ & Tx & Fm & Mf & End & _).
pose proof(YaUW x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YgH body call a(proj1 M)(YSz x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top
(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))Fee0 St);now rewrite Globals. }
split;[|exact(YGS call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0 & S0 & T0 & K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA & _)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0 & _ & _ & _ & H0 & _ & _ & B0 & B1 & B2 & B3 & B4 & _).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+ now rewrite Globals.
+ intros;now rewrite Globals.
+ intros;now apply Low.
- refine(YwK call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+ now rewrite Globals.
+ intros;now apply Low.
+ apply Word;exact(YZP frame Fr).
Qed.

End Words.
End QdNP.

Module QdNQ.
 
Import Qazu QSR Qalz Qj8.
Import Qa1s QbIe.
Import QavX QZB Qaiq QOx.
Import Qbqc.
Import QY.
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

Import SourceSemantics Parameters.
Import Qzv Q5V Qamv QalT Qes Qm9 Qfn Qiu QDi QbI QZ Qad Qae Qbg.

Import Qqw Qa3 QKu Q3N.

Import Qagl QAw QadI QatF Qap Qb1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QatG Qagk QaFH Qazq QXd QdP Qh5.
Section Words.
Context {Yj6:MessageWords}.
Local Example accepted_calls:
allcalls(strlit "recover_authority")YiC=[] /\
allcalls(strlit "validate_authorization_checks")YiC=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YkI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg) /\
Yh0 s written second /\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u /\Yc4 u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YG ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.

Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem accepted_body_run(m last:S)r:
mapped start ->reached QG.entry_call start Ygk head ->
lreach Ygk head YiC m ->
evaluate(YiC,m)=(r,last) ->YaU r ->lower<=clock last ->
(forall q f xs u b ls rt o t,YKo f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach YiC m q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->live call ->live t /\(Track call ->Track t)) ->
live m ->live last /\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x /\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls & Rs) & J0);split.
2:{ intros First;destruct(J0 First)as(A & C & L & Fee & St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YDq s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YKo f=true ->
lreach YiC m q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Yfo _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old & J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post & J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Yal1 q=true ->lreach YiC m q s ->evaluate(q,s)=(o,t) ->
YaU o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout & Tables & Pair & Words) & _ & (Cold & Cache) & Fields) & Rows0) & J0);pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(Ya7x start s q(proj1 M)(Yn _ _ _ _ _ _ Global(Yn _ _ _ _ _ _(Yac _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Ybxn s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp & mid & fin & H & Site & Dst & Pub & End & Live & Top & Size & Cells & Names).
pose proof(Yac _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(YvM s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YRB written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ymq _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+ intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+ intros c Fit;apply Cells;now left.
- apply(Yvn s mid written second hp _ Pair H Top(Ymq _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite <- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))
D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0
(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Lim & _).
pose proof(Yl8 s h0 hp H0 H)as Eq0;subst h0.
refine(YGS s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top(Ymq _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_
D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+ intros k[->| ->];apply Names;discriminate.
+ intros a Low _;apply Cells;now left.
- refine(YwK s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned
H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)
(Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+ intros a Low _;apply Cells;now left.
+ unfold Yj;apply Cells;right.
destruct rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz & Cap);change(w2n(Yaa hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach YiC m YUZ mid)by(exact(Yqt _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEG YUZ mid Joint(fun _=>false)YbhS Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqt _ _ _ _ _ _ At V)as Caller.
pose proof(Yac _ _ _ _ Caller)as VC.
pose proof(YbQ _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaN _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(YbLr f Write)as(W & Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YP _ _ _ _ Pub Mm) (f_equal(@Yx _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(Ybyl m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.

End Words.
End QdNQ.

Module QdaU.
 
Import QaD.
Import QaM5 Qbsn Qalz Qalh.
Import QbEt QdaR QdaS.
Import Qf8.
Import QbZz Qaz6.
Import QdNG.
Import QaXg QavX QbZA QZB.
Import QdNI.
Import QbZC QdI.
Import QdNJ.
Import Qd7.
Import QbZE QaOI QaDV.
Import QdNK.
Import Qay9 QpP.
Import Qbsm QbZF Qau.
Import QdNL.
Import QbUp Qa0f.
Import QatG QbK9 Qcr Qh5.
Import Qazq QXd QbZH.
Import QdNM.
Import QbxH Qah Qba.
Import Qb5P QwC.
Import QdNN.

Import Qazu QbZI Qby QCM QaA Qas.
Import Qa1s QbIe QdNO.
Import QtM.
Import Qih.
Import Qbso.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Q7n QuT Qns Qyc QpM QND Qao Qc5 Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov Qm9 Qes Qfn QAE QaG QhX QcU Qic QaR QHV Qagy QhK QaA QbC Qas QgA QfG Qaq Qfc QdE Qkj Qbo Qad QY QZ Qae QW8 QFx QhJ Qjn Qaq5 QeG QaE Qcl QaM QdH Qaa Qac Qag QaW QJ Qaf QG QQ QN QT Qab QaQ Qft QU Qaj Qai Qbg Qbl Qcx ProtectedGlobal Qah Qa2.
Import QtM.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qard QarN Q9P Qht Qcp QQP QaE Qawr Qast QFo Qy7 QHM QHN.

Import Qawc Qain QavR QavS QatY Qal7 QN5 Qan1 QarO Qars Qama QbC.
Import Qap.

Import Qagl Qzv Q5V.
Import QAV.
Import QakU Qajs Qagx Qar Qaq QYx Qaio Qa3 QKu Qalv QIq QDZ.
Import QbZK Qaub QaIa.
Import Qa1s QdNP.
Import QaPx QaOS QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.

Import QdZ Qan.
Import Qa3w QgA QaR QaN Qai QhK QP6.

Import QKV QsF.
Import QWB Qkj Qaeh QZw Qbg.

Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QbP1 QOr QadC Qdp QlG QbDF Qay6 Qes.
Import QbUq QbUr QbZL Qagk QaRf QdP Qa3 Qzv QLQ Qqw.
Import Qa1s QdNQ.
Section Words.
Context {Yj6:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycy call ->Yx call=Yx after ->
(exists depth,reached Yax after YaX depth /\Yx depth=Yx after /\reached YaX depth Ycy call) ->
YD call frame ->YzE after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env /\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YEZ head Yl3 written 20 24 second ->Yyf head second upper 20 24 ->Data frame head ->YSS call head written ->
reached Ycy call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaU r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback msg bs tx log fence head ->loop_rollback msg bs tx log fence last) /\forall a,Yit frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->Yho start pl ->w2n YF<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start Yax after ->
opened_child_layout after frame ->Ysb after msg bs ->
YOT after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YbA after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
YbH bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached Yax after p x ->Ybt x log) ->
Yc4 after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth & ToDepth & EqDepth & ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(YiS pl bo a \/auth_band start bs a) \/Yit frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbg.reached_byte_order _ _ _ _ Global),(Qbg.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yyt after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(YaTl call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(YaTm written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(Yacg head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold Yo in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(Y4X frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower Yax after msg packet Yax after D Origin(reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\Yc4 x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key)x /\Yc4 x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Ykn owns key)L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YDq x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach Ygk head Ymj sc ->
QJ.entry_call sc(strlit "recover_authority")[Ytu]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
(exists q,lreach Ymj sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\Yb5 20(Ykn owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q & Path)En Run Fin live(Old & J0).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))as Rc.
pose proof(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Path))as Ru.
assert(Cur:YD u frame).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep(Yn _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YDq x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Ybum after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yacg head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:YZ y bs tx msg fence first owns).
{ exact(Yd4 y bs tx msg fence first(Ykn owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Ykn owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached Ycy call b entry ->mapped entry ->
(forall field x,reached b entry(YkU field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key /\Yb5 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(Yn _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(proj1 Mcall)
(eq_refl:keeps_key sk_key Ydm Ycy=true)Inside));exact Key. }
assert(Child:YD x frame).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key /\YZ sub bs tx msg fence first Kx /\Yb5 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _(YkU ?field)_ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(Yn _ _ _ _ _ _ ToCall(Yn _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=Ykn owns selected in YKo f=true ->List.In f loop_readers ->
lreach Ygk head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(b,entry)=(o,y) ->Yaf o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,Ya entry(Ya53 f)key /\Yb5 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YkU field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key /\Yb5 20 R key).
{ intros field x Vis Ne.
rewrite(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YbnG entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(Yn _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach Ygk head Ymj sc ->P sc ->
lreach Ymj sc q u ->YJ q(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yaf o ->lower<=clock y ->
exists key,Ya u(strlit "rec")key /\Ext key y /\Yb5 20(Ykn owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqt _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lq))as Mu.
destruct(YbAK sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz
(ex_intro _ YPL Path0)En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key
ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Ybyk head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YboM head sc y o lower P(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y46 check[Ytu;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y
Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Ykn owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key)
(Inc _ _ Own)Order Rec Outside m y o M(Yn _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqt _ _ _ _ _ _ Lex Path)as Lq.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YD u frame)by(unfold YD;rewrite G;exact Active).
destruct(Yps f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)
Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(Ybof head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YbBq f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycy call p x ->Ya x(strlit "addr")key ->Yb5 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in
live x ->Yc4 x tx ->(live y0 /\Yc4 y0 tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(Yn _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YaVJ _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa(Yn _ _ _ _ _ _ Global VisX)ClockX
(JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yad _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out
M Base0 Global(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link
(fun x AtX=>JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yaig m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qcr.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcG u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaN _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(Yn _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg
ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiQ _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yad _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0(Yn _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia)Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH & Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.

End Words.
End QdaU.

Module QdNR.
 
Import Qalh Q0t QrK Qj8 Qa7w QZG QpP QfN Qf8.
Import Qa1s QbEt Qcyj.
Import QtM.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qa3r Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Import QtM.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaT Qa9 Qaq Qar QaO QU Qad.
Import QrE QbW Qbm Qcb Qbx.

Import QAw QCc QadI Q18 QagL Qa6 Q7X QRV Qa4 Qap Qae.
Import QCM QOz QQP QwC Qao Qbr Qcp Qafw.
Import QtM.
Section Words.
Context {Yj6:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Definition journal_read_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call(YkU tab)u ->
YJ(YkU tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
YG ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & tab & ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(Yn _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
destruct Seed as(Seed & Fee & St).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(YcG x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjn en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog
_ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ykg.
- intros;apply W;lia.
Qed.
End Storage.

End Words.
End QdNR.

Module QdNS.
 
Import Qalh Q0t QrK Qj8 Qa7w QZG QpP QfN Qf8.
Import Qa1s QbEt Qcyj.
Import QtM.
Import Qft Qag Qmc Qdd.
Import Qao.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.

Import QIr Qh5 Qb9 QcH QlV Qos Qh0 Qig QrF Qno Qtf Qf3 Qcm Qah QdI Q83 QpP QcX.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qa3r Q8O QhK QY4 Qaj Qcn QdZ Qai QG.
Import QtM.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaH5 QaW QA5 QbK Qau QafO QY4 QQ5 QhK QcU QT QG QQ QJ Qaf Qab Qad QgA Qaq Qas QaA QbC.
Import QtM.
Open Scope N_scope.

Import SourceSemantics.
Import Q9P QajF Qcp Qai QdZ Qan QaR QfV Qcs QfN QfW Qaa Qao Qbr QU Qae QbX.
Import QtM.
Import panProps.

Import QakR Qaj Qh5.
Import finite_map.
Import string.
Import mlstring.
Import Qbn QBS Qaah Qdp QrE QcQ Qbo.
Import panLang.
Import QhN QQP Q7V QMe Qd1 Qbv.
Import QamX QW1 QRV Qar Qa4.
Local Opaque evaluate Yi guestAst.

Import Q8O QW1 Q83 QavA.

Import QAw QCc QaFX Qarb Qes Qa2Z Qa6 QfU Qain QabH Qfc QdH Qap Qae Q7X QamX QZ QdZ.
Section Words.
Context {Yj6:MessageWords}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YH<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after ev ->
reached Yax after YaX depth ->Yx depth=Yx after ->
reached YaX depth YaF en ->reached YaF en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->YaU r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec & _ & rec0 & Cur & Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)) & Fee & St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y4L s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:Ya9(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(Yn _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read s w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ykg).
pose proof(Y65 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YjH s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yhk after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as <-.
assert(Check:List.forallb(Qah.entry_ok journal_key Yq1)(functions guestAst)=true /\
keeps_key journal_key Yq1 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)
Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore
(Yao _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(YaFa input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd4 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+ destruct(Yhk after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)
Name Keep(proj1 Gr)Cold Cache)).
+ split.
* destruct(YU4 s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia)High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(YNH t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
* destruct(YFU _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(Y5k depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Ya1s input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.

End Words.
End QdNS.

Module QdNT.
 
Import QZw Qalh QbAJ QbuV QbAK Qa7w Qbka Qb5Q Qb5R QaD.
Import Qa1s QbEt QdaO QdaP QcOK QdaQ Qcyj QdNR QdNS.

Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Import Qaan Qjn QaQ.

Import Qa1s QcOL.
Section Words.
Context {Yj6:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yag
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
wrapper_packet_origin start lower Yax after msg packet ->Covered ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->YD after frame ->mapped depth ->
reached preparation after YaX depth ->Yx depth=Yx after ->

w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached YaX depth YaF en ->Yf0 en(frame+n2w 112)%w) ->
YaC5 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
QcOL.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
Yj after frame 112=Word msg ->
forall site f args x body ls rt o y,YDU f=true ->YJ site f args ->
reached YaX depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_ & Plain)Auth NZ.
pose proof(Yn _ _ _ _ _ _(Ytf after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YD depth frame)by(unfold YD;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Yca depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:YdJ frame)by(apply YkS;rewrite <-(proj2 M);
apply(Yca depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YD call frame).
{ unfold YD;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yam _ _(proj1 active_writer_table)YaX depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YDU in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te & Env & Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(YafO depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yj in *;rewrite Mem;exact NZ)
ltac:(unfold Yj in *;rewrite Mem;exact Env)ltac:(unfold Yj in *;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbQ YaX depth site x _ args YaF ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient & Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)
by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+ pose proof(Yn _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbQ YaX depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Sub))Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower Yax after p sub Decls Begin Origin(Yn _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbQ YaF call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(Yn _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(Yn _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last QfT.Ysz fn setloc out result CoverR Rec MapA(or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QfT.Ysz
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(Yn _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0(Yn _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(YaqW u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.

End Tail.

End Words.
End QdNT.

Module QdaV.
 
Import QaPx QaEm QN6 QLQ QDi Q3u QSP QrW QbI Qiu Qbr QcZ Qac.
Import QdZ Qan.
Import QaQN QgA QaR QaN Qai QhK QP6.
Import QKV QsF.
Import QWB Qkj Qaeh Qaa7 Qbg.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QaNE QwC.
Import QaIZ QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QaHG QdI.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QdZ Qan.
Import Qa3w QgA QaR QaN Qai QhK QP6.

Import QKV QsF.
Import QWB Qkj Qaeh QZw Qbg.

Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.

Import Q2h QwC.

Import QZG QaA Qas Qaz.

Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import QtM.

Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QtM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QMb QL5 Qtf Qno.
Import HostMemory.

Import QUm QWg QaV QdW QTO Qaq Qap.
Import QaYe QaOS QZw QtM QPG QaIa QdH.
Import Qa1s QdaU.
Open Scope N_scope.
Import QPG Qaan QbAW QaYe QaM5 Qalh Qalz QZw QaOS QaH Qay QMY Q1o QIR.
Import Qa1s QbEt QdaR QdaU QdNT.
Section Words.
Context {Yj6:MessageWords}.

 
Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
reached QG.entry_call start Yax p ->
ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->
words_kept msg p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->
Yep tx log s /\(untouched_message msg)s tx fence.
Proof.
intros D start U P Root(Orders & Origin & Names & (Layout & Link & Handles & Msg & _) & Live & Fields & Scan0 & (Recipient & Target) & Rows & Storage0 & Fee)Words Run Time.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit & Nib & SpPl & PlBs & KeyBo & KeyArr & ArrBuf & BufTx & Geo & BsKey & KeyLog & Room & Span & Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog & LogBo & BoArr & ArrTx & FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)
by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yc5(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Ykg _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child
D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack
PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
BsKey KeyLog ltac:(lia)Joint)as(Loop & JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(Ya7o start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child
D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target
Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,Yep tx log q /\(untouched_message msg)q tx fence ->YZ q bs tx msg fence first owns ->
Yx s=Yx q ->memaddrs s=memaddrs q ->be s=be q ->Yep tx log s /\(untouched_message msg)s tx fence).
{ intros q(Fq & Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(YaQ YI preparation p)as(work & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp & _ & Bp & _).
destruct(YCh p s work(proj1 Ma)Run W)as[(Same & _)|(depth & finish & v & j & _ & Entry & Body & _ & Same & _ & _ & To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(Yn _ _ _ _ _ _(Ytf p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbN _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaN _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached YaX depth YaF en ->Yf0 en(child+n2w 112)%w).
{ intros en Hit.
destruct(YcH _ _ _ U P)as(Up & Pp).
refine(Yue start p depth en cut child _ M(Qau.Yad _ _ _ D)Up Pp
(Yn _ _ _ _ _ _ Root(Ytf p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_ & High & _);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth
(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD & StorageD).
assert(LiveD:QrF.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)
by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA depth msg)
by exact(Yyt p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YD depth child)by(unfold YD;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 Md);
apply(Yca depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)
depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child
D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
destruct End as(DataF & JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.

End Words.
End QdaV.

Module QdaW.
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QtM.
Import Q2h QwC.
Import QZG QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QMb QL5 Qtf Qno.
Import HostMemory.
Import QUm QWg QaV QdW QTO Qaq Qap.
Import alignment.

Import Qaan QZw QNO.
Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.
Import QaD.
Import QrF QIR Q1o QSR Q0t QsJ Qf8 QacN QyV Qakq Q99 Qajj.
Import QVP QayW Qayb.
Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.
Import QayX.
Import Qaiw Qaza QazR QawS QhL.
Import Qe6.
Import Qeo.

Import Qfg.
Import Qph.
Import Qcj.
Import QagQ.
Import Q7f QamC QaoS Q7Z Qlr QkL QahZ Qlv Qje Qavm QHW Q6h QcO QlT Qfm QK9 QMY.
Import QcY.
Import Qcy.
Import QbT.
Import Qbh.
Import QmO.
Import QoQ.
Import QeH.
Import Qan.


Import QpU.
Import Qq5.


Import QZs.
Import QdJ.
Import Qar.
Import QZC.
Import QafW Qaxf Qaqc QafJ QaqB Qaom QaeD QPG QaeW Qf0 Qdy Qdb QaZ Qa8 QZE QaW QVx Q2E Q8j QXr Qnw Qgp.
Import Qk1.
Import Qms.
Import QbH.
Import QaN.
Import QTu.
Import ffi.
Import List.
Import QaBo QaTU.
Import QcC.
Import Qas Qwg QaR3 QaZ QdN Qf0 Qdy QdW Qac Qcl Qa8 QrV Qa0j Qbcq.
Import QaSF Qbiu.
Import QaUH Qbuv Qfm QkT QSL Qeg Qaq Qar.
Import Qbxk.
Import Qbz9 Qbuw QbAa.
Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.
Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.
Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.
Import Qe6 Qq5 QpU.
Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.
Import QaY3.
Import Qa0k QYT QvR.
Import Qa1g.
Import Qa12 Qa1h QbHk QNW QaT Qeu Qng Qg6 Qad.
Import Parameters SourceSemantics.
Import QaOP Qfm Qkm Qa0k QaW7 QCK QaVu QaSF QaR3 QaTU Qa1g Qa12 QaB0 QaUH QaY3 QaR2 QZr QaUG Qe6 Qfg Qeo QN QYT Qxj QaCP QG QaP7 QaP8 QaFW QaMt Qms Qayz.
Import Qa13 QEz Qa7d.
Import QQ Qaj Qawd Qau Qai.
Import QM3 QdH.
Import QXr Q8j Qasb Qbg3 QPG Q2E Qk1 QOH QaMr QP7 QCc QdI QfR QaeH QhJ QkO QkT.
Import Qcdt QbUS QbZ8 Qcds Qa4O Qaan Qaxf QaFv Qau5 QaxB Qa1h Qa8G QaBo.

Import Qnl QP7 QfR QaA Qnt Qaz QaJ QOx QcC QdI Qag QhL Qcl QaeD QPG QaSM QTu QaeH QbH Qaj QK9.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma prepared_address_rows(s:S)bs pl rows n bo arr tx log buf msg fence first src dst(owns:word 64->N->Prop):
YZ s bs tx msg fence first owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Yau s ->w2n(YE bs)+59<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yj s msg 16=panSem.Word src ->Yj s msg 32=panSem.Word dst ->
(YcL bs src \/YiV s bs tx msg fence first src) ->
(YcL bs dst \/YiV s bs tx msg fence first dst) ->
YaL7 s msg.
Proof.
intros R Sub Links KeyTx J From To Src Dst.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
pose proof(Yu5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yd8 s bs tx msg fence first _ owns R Sub)Links KeyTx)as Ix.
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),fence,first,src,dst.
exact(conj(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Rows)))(conj J(conj From(conj To(conj Src Dst))))).
Qed.

 
Lemma launch_journal(s z x:S)log:
Ybt x log ->evaluate(Ytn,z)=(None,x) ->Yx z=Yx s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(J & _)Store Same;destruct(Ybi _ _ _ _ Store)as(_ & G).
rewrite <-(f_equal snd Same:globals z=globals s),<-G;exact J.
Qed.

 
Theorem Yiet input ctxt s0 k lower(x p:S)msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Ynu start(lower+1) ->Ygd start(lower+1) ->YhD start(lower+1) ->
lower+1+1<=clock x ->Q2E.Yajd start x p msg ->
forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->YaL7 s msg.
Proof.
intros D start U P Systems Txs Res TimeX Launch s Prep Ts.
destruct(created_launch_links input ctxt s0 k lower x p msg D U P Systems Txs Res TimeX Launch)
as(sc & c & child & bo & arr & pl & rows & n & bs & ws & tx & log & buf & dir & floor & fence & first & packet & stop & base & wide &
Rsc & TimeP & ToP & Entry & Inc & Open & _ & Msgs & _ & _ & Words & Mc).
pose proof(Yamx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
destruct Launch as(s1 & z & o & ls & rt & ch & t & w & lw & Rp & Prep1 & _ & Store & Same & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PX & _).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
destruct Orders as(O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & _).
destruct(Ybdh input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s child
D U P O1 O2 O3 O4 O5 O6 O7 O8 O9 Rp Open Prep ltac:(lia))as(((R & _) & _ & ((Links & _) & _) & _) & _ & Cells & _).
destruct R as(R & _).
destruct Entry as(_ & _ & _ & _ & (_ & _ & _ & ArrTx & _) & _ & _ & _ & Room & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyArr & _).
pose proof Open as(_ & Names & _ & _ & (_ & _ & (src & FromCell & SrcQ) & dst & ToCell & DstQ) & (_ & _ & _ & Place) & _).
pose proof(launch_journal s z x log(Names Ycq x PX)Store Same)as Jn.
pose proof(YaH _ _ _ _ ToP)as Tsc.
pose proof(Yc8U input ctxt s0 k lower D U P Res)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(At16:YA msg 176(msg+n2w 16)%w)by(unfold YA;rewrite Yq by lia;lia).
assert(FromSc:Yj sc msg 16=panSem.Word src).
{ unfold Yj in FromCell |-*;rewrite <-(Words _ At16),<-(Msgs _ At16);exact FromCell. }
pose proof(proj1(Sender sc Rsc ltac:(lia))msg src Mc FromSc)as SrcAl.
destruct(Place dst ToCell)as(DstAl & _).
assert(KeyTx:w2n(YE bs)+59<=w2n tx).
{ lia. }
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src dst wide R _ Links KeyTx _ _ _ _ _).
- intros b len O;apply O4;left;exact O.
- exact Jn.
- rewrite(Cells 16 ltac:(lia));exact FromCell.
- rewrite(Cells 32 ltac:(lia));exact ToCell.
- right;exact(YbLt s bs tx msg fence first src wide SrcAl SrcQ R).
- right;exact(YbLt s bs tx msg fence first dst wide DstAl DstQ R).
Qed.

 
Theorem YjVu input ctxt s0 k lower(x p:S)msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Ynu start(lower+1) ->Ygd start(lower+1) ->YhD start(lower+1) ->
lower+1+1<=clock x ->Q2E.Yaoe start x p msg ->
forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->YaL7 s msg.
Proof.
intros D start U P Systems Txs Rest TimeX Launch s Prep Ts.
destruct Launch as(s1 & z & o & ls & rt & child & t & w & lw & sc & els & Rp & Prep1 & _ & Store & Same & _ & Ro & Ent & Open & Ep & Mo & Mw & Men & Gen & WP & EP & PX & Rc & (m & Mc) & Enter & Route).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
set(e:=set_locals els(dec_clock sc))in *;set(en:=set_locals lw(dec_clock w))in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YgcY sc els _ m(YN _ _(proj1 M)_ _ Rc)Mc Enter)as Me.
assert(CE:reached Ydd sc Yjo e).
{ assert(Shape:exists key sh q,Ydd=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
destruct Shape as(key0 & sh0 & q0 & Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
assert(m=msg).
{ pose proof(YaKw _ _ _ _(strlit "msg")_ w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rc CE))Route)as L.
pose proof(eq_trans(eq_sym(Mw:FLOOKUP(locals w)(strlit "msg")=_))(eq_trans L Me))as E;injection E as E;exact(eq_sym E). }
subst m.
assert(ToP:reached Ydd sc Yax p)
by exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)(Yn _ _ _ _ _ _ WP EP))).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
pose proof(YaH _ _ _ _ ToP)as Tsc.
pose proof(YQA input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as Facts.
destruct(YOf input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve & Links & FeeSite).
pose proof Facts as(e1 & b1 & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (env & Indexed) & _).
assert(Indexed1:YEz start sc env(lower+1)).
{ destruct Indexed as((pr & md & R1 & R2 & R3 & R4 & R5 & R6) & pre & mid & fst0 & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & ws0 & cells0 & (A1 & A2 & A3 & A4 & A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YYd input ctxt s0 k lower D U P Rest)as Warm.
destruct(Yct2 input ctxt s0 k lower sc els w lw o ls rt child t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Gen Mo Ent Open
ltac:(rewrite <-Ep;exact EP)ltac:(rewrite <-Ep;exact TimeP) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))
as(bo & arr & pl & rows & n & bs & ws & key & tx & log & buf & dir & floor & fence & first & packet & stop & HeapSc & OpenS & _ & _ & _ & _ & Later).
rewrite <-Ep in OpenS,Later.
destruct(ordinary_preparation input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp OpenS Prep ltac:(lia))as(((R & _) & _) & _ & _).
destruct(@QdaV.ordinary_preparation_journal(fun i c=>c=Yj p msg i)input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp OpenS(fun i _=>eq_refl)Prep ltac:(lia))as((LinksS & Owner) & _ & Kept).
pose proof OpenS as((_ & _ & Sponge & PlBs & _ & KeyArr & ArrBuf & BufTx & _ & BsKey & _ & Room & Stop & StopHi) & _ & Names & _ & ((Rq & _) & _) & (_ & _ & (src & FromCell & SrcQ) & _) & _ & ((ptr & _ & PtrBs & _ & ToCell) & _) & _).
pose proof(launch_journal s z x log(Names Ycq x PX)Store Same)as Jn.
pose proof Rq as(hq & _ & _ & _ & _ & _ & _ & BsTx & TxF & FMsg & _).
pose proof(Yc8U input ctxt s0 k lower D U P Rest)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(FromSc:Yj sc msg 16=panSem.Word src).
{ destruct Later as((hp & top & Hp & _ & _ & _ & Low) & _).
pose proof(Yl8 _ _ _ Hp HeapSc)as E;subst hp.
unfold Yj in FromCell |-*;rewrite <-Low;[exact FromCell| |];rewrite Yq by lia;lia. }
pose proof(proj1(Sender sc Rc ltac:(lia))msg src Mc FromSc)as SrcAl.
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src ptr _ R _ LinksS ltac:(lia)_ _ _ _ _).
- intros b len O;left;left;left;exact O.
- exact Jn.
- rewrite(Kept 16 ltac:(cbn;auto));exact FromCell.
- rewrite(Kept 32 ltac:(cbn;auto));exact ToCell.
- right;exact(YbLt s bs tx msg fence first src _ SrcAl SrcQ R).
- left;left;lia.
Qed.
End QdaW.

Module Qcyk.
Import QmW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QjQ QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import Qac QO6 Q3B Qbg.
Import Qfg QcY QrV Qeo QjQ Qxx QkO.
Import QYb Q2O QZ QWv QMC QMk Qc5 Qbv QbU Qaa QrW QpM QAV Qah Qce QJh QaE Qa7 Qau.
Import Qdd.
Import Qph.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QXt QtK.
Import Qfm QcOH QdC.
Import Qa8G Qk1 Qeo QjQ Qe6 Qms QbUS QbZ8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcOI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Import QcOJ QAr Qec QMR QX6 Qk1 Qcx.
Local Opaque evaluate guestAst Yi.
Lemma Ygyo start low high:low+1<=high ->YhD start(low+1) ->YhD start high.
Proof.
intros Le;replace high with(low+N.of_nat(N.to_nat(high-(low+1)))+1)by lia.
generalize(N.to_nat(high-(low+1)));clear high Le;intros m Base;induction m as[|m IH].
- replace(low+N.of_nat 0)with low by lia;exact Base.
- replace(low+N.of_nat(S m))with(low+N.of_nat m+1)by lia;exact(YdLO start(low+N.of_nat m)IH).
Qed.




 



 
End Qcyk.

Module QaT6.
Import QmW.
 
Import QKV QsF.
Import QyY QKA.
Import QR2 QDL.
Import QCM QS0 QfT Qdp.
Import QtM.
Import Q2h QwC.
Import QZG QaA Qas Qaz.
Import QOz.
Import QTZ Qyu Qfc QiN Qau Qcx QZ.
Import Qc5.
Import QRk Qqv QpM Qyc Qce Qam Qah.
Import Qao.
Import QAw Qm9 Qes Qfn Qns QJ Qbv Qb1 Qjn.
Import Qwd QfU.
Import QPE QpP.
Import QCc.
Import QrF.
Import QNO QdI.
Import Qcl Qec QSE QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QY QT Qb1 Qa2 Qkj QU QsJ Qau QbC Qbg QhX QaE Qaj Qfn QQ QaQ QdH Qfc QuT Qab Qai Qbq Qjn QAE QhJ QEJ QP4 QeG QJ QaW Qac Qag QRQ Qy5 Qub QIZ QcU Qic QHV Qm9 Qes QhK Qcx Qft Qaa QaR QMA QN QG QdE Qad Qbo Qbl QcC.
Import QMb QL5 Qtf Qno.
Import HostMemory.
Import QUm QWg QaV QdW QTO Qaq Qap.
Import alignment.

Import Qaan QZw QNO.
Import Qae.
Import QaJ.
Import QjD.
Import Qak.
Import QaF.
Import QbK.
Import QaD.
Import QrF QIR Q1o QSR Q0t QsJ Qf8 QacN QyV Qakq Q99 Qajj.
Import QVP QayW Qayb.
Import Qaf.
Import QlK.
Import QhN.
Import QQN.
Import Qd7.
Import QayX.
Import Qaiw Qaza QazR QawS QhL.
Import Qe6.
Import Qeo QjQ.

Import Qfg.
Import Qph.
Import Qcj.
Import QagQ.
Import Q7f QamC QaoS Q7Z Qlr QkL QahZ Qlv Qje Qavm QHW Q6h QcO QlT Qfm QK9 QMY.
Import QcY.
Import Qcy.
Import QbT.
Import Qbh.
Import QmO.
Import QoQ.
Import QeH.
Import Qan.


Import QpU.
Import Qq5.


Import QZs.
Import QdJ.
Import Qar.
Import QZC.
Import QafW Qaxf Qaqc QafJ QaqB Qaom QaeD QPG QaeW Qf0 Qdy Qdb QaZ Qa8 QZE QaW QVx Q2E Q8j QXr Qnw Qgp.
Import Qk1.
Import Qms.
Import QbH.
Import QaN.
Import QTu.
Import ffi.
Import List.
Import QaBo QaTU.
Import QcC.
Import Qas Qwg QaR3 QaZ QdN Qf0 Qdy QdW Qac Qcl Qa8 QrV Qa0j Qbcq.
Import QaSF Qbiu.
Import QaUH Qbuv Qfm QkT QSL Qeg Qaq Qar.
Import Qbxk.
Import Qbz9 Qbuw QbAa.
Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.
Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.
Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QjQ QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.
Import Qe6 Qq5 QpU.
Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.
Import QaY3.
Import Qa0k QYT QvR.
Import Qa1g.
Import Qa12 Qa1h QbHk QNW QaT Qeu Qng Qg6 Qad.
Import Parameters SourceSemantics.
Import QaOP Qfm Qkm Qa0k QaW7 QCK QaVu QaSF QaR3 QaTU Qa1g Qa12 QaB0 QaUH QaY3 QaR2 QZr QaUG Qe6 QYT Qxj QaCP QaP7 QaP8 QaFW QaMt Qms Qayz.
Import Qa13 QEz Qa7d.
Import Qawd Qau.
Import QM3.
Import QXr Q8j Qasb Qbg3 QPG Q2E Qau5 QaxB Qk1 QOH QaMr QP7 QCc QdI QfR QaeH QhJ QaBo Qa1h Qa8G QbUS Qcds Qcdt.
Import QbZ8.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QjQ QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import Qac QO6 Q3B Qbg.
Import Qfg QcY QrV Qxx QkO.
Import QYb Q2O QZ QWv QMC QMk Qc5 Qbv QbU Qaa QrW QpM QAV Qah Qce QJh QaE Qa7 Qau.
Import Qdd.
Import Qph.
Import QXt QtK.
Import Qfm QcOH QdC.
Import Qa8G Qeo QjQ Qe6 Qms QbUS QbZ8.
Import QcOI.
Import QcOJ QAr Qec QMR QX6 Qk1 Qcx.
Import QdaW Qcyk.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma Ykiu(start s z x p en:state 64 HostMemory.HostMemory)ev rec msg:
mapped start ->reached QG.entry_call start Yax p ->evaluate(preparation,p)=(None,s) ->
evaluate(Ytn,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypc x ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
YaL7 s msg ->YaL7 en msg.
Proof.
intros M Rp Prep Store Same(w0 & V)Ren Eq Root Floor Gap Rows.
destruct(evaluate_invariants _ _ _ _ Prep)as(Ds & _ & Bs & _).
destruct(Ybi _ _ _ _ Store)as(_ & G).
assert(CurZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-G;exact(proj1(proj2 Root))).
destruct(YbE z x _ _ _ _(Ydy z _ rec 24 CurZ) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_ & _ & Keep).
refine(YhxT s en msg _ _ _ _ Rows).
- change(globals(Yl en)=globals s);rewrite Eq;exact(eq_trans G(f_equal snd Same)).
- now rewrite Ds,(Qbl.YbN _ _ _ _ Ren),(Qbl.YbN _ _ _ _ Rp).
- now rewrite Bs,(Qbg.reached_byte_order _ _ _ _ Ren),(Qbg.reached_byte_order _ _ _ _ Rp).
- intros a Bound;change(memory(Yl en)a=memory s a);rewrite Eq;change(memory x a=memory s a).
rewrite Keep;[now rewrite(f_equal fst Same:memory z=memory s)|].
intro E;subst a.
rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem YggM input ctxt s0 k lower(x en:state 64 HostMemory.HostMemory)ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
Ynu start(lower+1) ->Ygd start(lower+1) ->YhD start(lower+1) ->
setter_tables_from start(lower+1+1) ->Yh6 start(lower+1) ->
lower+1+1<=clock x ->reached QG.entry_call start Ycq x ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypc x ev rec ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yj en ev 112=Word msg ->~YiL en msg ->YaL7 en msg.
Proof.
intros D start U P Systems Txs Res Setters Au Tx Rx Ren Eq Root Fr Floor Gap Ptr Busy.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(AllReady:forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower+1<=clock sys ->Yalz start sys).
{ intros sys Rs Ts.
destruct(YbUh input ctxt s0 k sys(lower+1)D U P Rs Ts)as(b & f & B & F & _ & Ready & [E|Later]).
- subst f;exact Ready.
- exact(proj1(YbI7 input ctxt s0 k lower D U P Systems Txs sys b f Rs Ts B F Later)). }
destruct(YggS input ctxt s0 k(lower+1)x D U P Rx ltac:(lia)AllReady)as(p & m & Cases).
assert(Mem:forall a,memory en a=memory x a)by(intros a;change(memory(Yl en)a=memory(Yl x)a);now rewrite Eq).
assert(Name:forall s o ls rt child t,
reached QG.entry_call start Yax p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->
reached QG.entry_call start YnZ o ->Ya o(strlit "msg")m ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
(exists z,evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w) ->msg=m).
{ intros s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open Snap.
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
assert(T:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(YdIE input ctxt s0 k o ls rt t child lower D U P Ro Ent Open T m Mo)as(_ & _ & Act & _).
assert(E:child=ev).
{ destruct Snap as(z & Store & Same & _);destruct(Ybi _ _ _ _ Store)as(_ & G).
pose proof(YOm p s(YN _ _(proj1 M)_ _ Rp)Prep(strlit "ev")(or_introl eq_refl))as K.
assert(Px:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child)).
{ rewrite G,(f_equal snd Same:globals z=globals s),K,Ep;exact Act. }
pose proof(eq_trans(eq_sym Px)(proj1 Root))as E;now injection E. }
subst child.
pose proof(YggH input ctxt s0 k(lower+1)x p s o ev t m ls rt rec D U P Setters Au ltac:(lia)Rp Prep Ts Ro Mo Ep Ent Open Snap Fr Gap(proj1(proj2 Root)))as Cell.
unfold Yj in Ptr,Cell;rewrite Mem,Cell in Ptr;now injection Ptr. }
assert(OpenCase:forall s o ls rt child t,
reached QG.entry_call start Yax p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->
reached QG.entry_call start YnZ o ->Ya o(strlit "msg")m ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
(exists z,evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w) ->
YaL7 s m ->YaL7 en msg).
{ intros s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open Snap Rows.
destruct Snap as(z & Store & Same & Sv).
pose proof(Ykiu(set_clock k s0)s z x p en ev rec m M Rp Prep Store Same Sv Ren Eq Root Floor Gap Rows)as Rows1.
enough(msg=m)as E by(rewrite E;exact Rows1).
exact(Name s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Sv)))). }
destruct Cases as[Created|[Called|(child & Act & Link & Flag)]].
- pose proof(Yiet input ctxt s0 k lower x p m D U P Systems Txs Res Tx Created)as Rows.
destruct Created as(s & z & o & ls & rt & child & t & w & lw & Rp & Prep & Ts & Store & Same & Snap & Ro & Ent & Open & Ep & Mo & _).
exact(OpenCase s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Snap)))(Rows s Prep Ts)).
- pose proof(YjVu input ctxt s0 k lower x p m D U P Systems Txs Res Tx Called)as Rows.
destruct Called as(s & z & o & ls & rt & child & t & w & lw & sc & els & Rp & Prep & Ts & Store & Same & Snap & Ro & Ent & Open & Ep & Mo & _).
exact(OpenCase s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Snap)))(Rows s Prep Ts)).
- exfalso;apply Busy.
assert(ev=child)by(pose proof(eq_trans(eq_sym(proj1 Root))Act)as E;now injection E);subst child.
assert(m=msg).
{ unfold Yj in Ptr,Link;rewrite Mem,Link in Ptr;now injection Ptr. }
subst m;exists(n2w 0);split;[unfold Yj in Flag |-*;rewrite Mem;exact Flag|now left].
Qed.

 
Definition YbRT(start:state 64 HostMemory.HostMemory)high:=
Ynu start high /\Ygd start high /\YhD start high /\
Yh6 start high.

Lemma YlB3 start low high:low+1<=high ->YbRT start(low+1) ->YbRT start high.
Proof.
intros Le(Systems & Txs & Res & Au).
refine(conj _(conj _(conj(Ygyo start low high Le Res)_))).
- intros bo arr pl rows n bs cell sys fin rv Places Rs Run Time Req.
destruct(Systems bo arr pl rows n bs cell sys fin rv Places Rs Run ltac:(lia)Req)as(A & Rest);split;[|exact Rest].
intros s t child R Ac E T;exact(A s t child R Ac E ltac:(lia)).
- intros bo arr pl rows n bs cell en last v Places Re Run Time;exact(Txs bo arr pl rows n bs cell en last v Places Re Run ltac:(lia)).
- exact(Yn2 start(low+1)high Le Au).
Qed.

Theorem YlBD input ctxt s0 k cut(x en fin:state 64 HostMemory.HostMemory)r ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
setter_tables_from start(clock(x)) ->
cut+1<=clock x ->2<=clock x ->YbRT start(clock x-1) ->
reached QG.entry_call start Ycq x ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypc x ev rec ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->YasC r ->cut<=clock fin ->
Yj en ev 112=Word msg ->~YiL en msg ->
Yhjj en.
Proof.
intros D start U P Setters Cut Two(Systems & Txs & Res & Au)Origin Visit Frame Root Fr Floor Gap Run End Time Ptr Busy.
assert(E:exists low,clock x=low+1+1)by(exists(clock x-2);lia).
destruct E as(low & E).
assert(E1:clock x-1=low+1)by lia.
rewrite E1 in Systems,Txs,Res,Au;rewrite E in Setters.
assert(U0:YC QG.entry_call start(low+1))
by(intros q a f args b ls sh C S A E0 B;exact(U q a f args b ls sh C S A E0 ltac:(lia))).
assert(P0:YB QG.entry_call start(low+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Index:YaL7 en msg).
{ refine(YggM input ctxt s0 k low x en ev rec msg D U0 P0 Systems Txs Res Setters Au ltac:(lia)Origin Visit Frame Root Fr Floor Gap Ptr Busy). }
assert(Ev:YD en ev)by(change(YD(Yl en)ev);rewrite Frame;exact(proj1 Root)).
exact(YhxR input ctxt s0 k cut en r fin ev msg D U P Visit Run Time Ev Fr Ptr
(Ygao input ctxt s0 k en msg D Visit Index)).
Qed.

Theorem YlyF input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
setter_tables_from start(cut+1+1) ->YbRT start(cut+1+1) ->Yig start cut.
Proof.
intros D start U P Setters Prior x en r fin ev rec msg Cut Origin Visit Frame Root Fr Floor Gap Run End Time Ptr Busy.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:Ypc en ev rec)by(change(Ypc(Yl en)ev rec);rewrite Frame;exact Root).
destruct(YhRN start en fin r ev rec msg C0 Visit Re Ptr Run End Busy)as(y & Launch & Same & Tick).
assert(Ry:Ypc y ev rec)by(change(Ypc(Yl y)ev rec);rewrite <-Same;exact Re).
exact(YlBD input ctxt s0 k cut y en fin r ev rec msg D U P(setter_tables_up _(cut+1+1) (clock y)ltac:(lia)Setters)ltac:(lia)ltac:(lia)
(YlB3 start(cut+1)(clock y-1)ltac:(lia)Prior)Launch Visit Same Ry Fr Floor Gap Run End Time Ptr Busy).
Qed.
End QaT6.

Module QbZ9.
Import HostMemory.
Import Qkm QTe.
Import Lia.
Import Base Classical.
Import panLang.
Import panSem panProps pan_commonProps.
Import QG QaN Qai QdC Qc6 Qnb.
Open Scope N_scope.

 
Lemma YgX6 {F}(start:state 64 F)cut:
clock start<cut ->Yf1 start cut.
Proof.
intros Past;split.
- intros head pre child At Prefix On Time.
pose proof(YaH _ _ _ _ At).
pose proof(YaH _ _ _ _(Ycf head pre Prefix));lia.
- split.
+ intros head pre site fin child At Prefix On Time.
pose proof(YaH _ _ _ _ At).
pose proof(YaH _ _ _ _(Ycf head pre Prefix));lia.
+ intros fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time.
pose proof(YaH _ _ _ _ Fin).
pose proof(YaH _ _ _ _ Stage).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock mid<=clock ready)in Le;lia.
Qed.

Lemma YgXR(start:state 64 HostMemory.HostMemory)cut:
clock start<cut ->YTL start cut.
Proof.
intros Past;split.
- intros head At Time;pose proof(YaH _ _ _ _ At);lia.
- split;[apply YgX6;lia|exact(proj2(proj2(YgX6 start cut Past)))].
Qed.

 
Theorem YkTv(start:state 64 HostMemory.HostMemory)(Work:N->Prop):
(forall cut,clock start<cut ->Work cut) ->
(forall cut,cut<=clock start ->
YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
(forall high,cut<high ->Work high /\YTL start high) ->
Work cut /\YTL start cut) ->
forall cut,YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
Work cut /\YTL start cut.
Proof.
intros Past Step.
assert(Sweep:forall fuel:nat,forall cut,clock start<cut+N.of_nat fuel ->
YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
Work cut /\YTL start cut).
{ induction fuel as[|fuel IH];intros cut Size U P.
- split;[apply Past|apply YgXR];lia.
- destruct(N.lt_ge_cases(clock start)cut)as[End|Inside].
+ exact(conj(Past cut End)(YgXR start cut End)).
+ apply(Step cut Inside U P);intros high Later.
destruct(Ya6w QG.entry_call start(cut+1) (high+1)ltac:(lia)U P)as(Uh & Ph).
exact(IH high ltac:(lia)Uh Ph). }
intros cut;apply(Sweep(S(N.to_nat(clock start)))cut);lia.
Qed.
End QbZ9.

Module Q8W.
Import HostMemory.
Import Qkm QTe.
Import Lia.
Import Base Classical.
Import panLang.
Import panSem panProps pan_commonProps.
Import QG QaN Qai QdC Qc6 Qnb.
Import QbZ9 QXT QAr.
Open Scope N_scope.

 
Definition Ydc6(start:state 64 HostMemory.HostMemory)cut:=
YC QG.entry_call start cut ->
YB QG.entry_call start cut ->Yig start cut.

Theorem YlBW(start:state 64 HostMemory.HostMemory)(Work:N->Prop):
(forall cut,clock start<cut ->Work cut) ->
(forall cut,cut<=clock start ->
YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
(forall high,cut<high ->Work high /\YTL start high) ->
(forall high,cut<high ->Ydc6 start high) ->
Ydc6 start cut /\Work cut /\YTL start cut) ->
YbAk start /\
(forall cut,YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
Work cut /\YTL start cut).
Proof.
intros Past Step.
assert(Both:forall cut,YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
(Ydc6 start cut /\Work cut) /\YTL start cut).
{ apply(YkTv start(fun cut=>Ydc6 start cut /\Work cut)).
- intros cut End;split;[|exact(Past cut End)].
intros _ _ x en r fin ev rec msg Time At;pose proof(YaH _ _ _ _ At);lia.
- intros cut H U P IH.
destruct(Step cut H U P(fun high L=>conj(proj2(proj1(IH high L)))(proj2(IH high L)))
(fun high L=>proj1(proj1(IH high L))))as(T & W & R).
exact(conj(conj T W)R). }
split.
- intros cut U P.
destruct(Ya6w QG.entry_call start cut(cut+1)ltac:(lia)U P)as(U1 & P1).
exact(proj1(proj1(Both cut U1 P1))U P).
- intros cut U P;destruct(Both cut U P)as((_ & W) & R);exact(conj W R).
Qed.
End Q8W.

Module Q1B.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.



Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo Qe6 Qfm Qfg.
Import Qa0j QaVu.

Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.

Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import QaR3 QaVu Q3w Qnb Qsm QAd.


Import QAr Q2O.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
End Q1B.

Module Q0J.
Import QYo.
Import Qbqf Qxx.
Import Qbg2 QmW QaGC Qbkm Qa8U.

Import QXT.
Import QTe QFR.
Import Qbj1 Qnb Qsm.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QjQ QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo QjQ Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo QjQ Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QjQ QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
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

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.


Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs Qsg.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qy9 Qkf.
Import Qu2 Qajt.
Import Qu3 BBPc.
Import Qt7 Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QcK QR0.

Import BBCopy Qqd.
Open Scope N_scope.
Local Opaque evaluate.

Import QtF.
Local Opaque evaluate.

 

Definition withdrawal_inputs(start:state 64 HostMemory.HostMemory):=
Ygw start ->
(forall b,reached QG.entry_call start YaW b ->
YlA YaW b(YiJ start)YTH) ->
QaTI.YbSD start.

 
Definition Ya2c(start:state 64 HostMemory.HostMemory):=
Ygw start ->
(forall b,reached QG.entry_call start YaW b ->
YlA YaW b(YiJ start)YTH) ->
Qa5l.YcHP start.

Definition YlpZ :=forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> Y1Y input=18 ->YPD input=62 ->le64 input 474<=200000000 ->Yyj input<=134217712 ->
forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YWV res out ->
let start:=set_clock k s0 in let root:=QG.entry_call in
Ybpu start /\YbAk start /\(YaJ8 start ->YaXC start) /\
((Yc9i start \/YeSG start) /\forall lower,YC root start(lower+1) ->
YB root start(lower+1) ->Yftn start(lower+1)) /\
(YbjL start ->YLa start ->Ygw start ->QRs.YazX root start YSQ) /\
(YbjL start ->YLa start ->Ygw start ->forall b,reached root start YaW b ->Yfje start b /\YlA YaW b(YiJ start)YTH) /\
Ya2c start /\withdrawal_inputs start /\(forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YTL start lower).
End Q0J.

Module Qcdu.
Import QYo.
Import Qbqf Qxx.
Import Qbg2 QmW QaGC Qbkm Qa8U.

Import QXT.
Import QTe QFR.
Import Qcx.
Import QbHs.
Import Q0J.

Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QG Qai Qcy QJ QN Qaj QbK.
Import QQ Qap Qaa Qbj QcY Qa5 QaN.
Import Qcr Qfg Qeo QjQ Qe6 Qhn.
Import Qfm Qku QcB Qaeu Qx5 QwD.
Import Qxd Qi1 Qkq Qkx QnM QkF.
Import QeP Qb2 QbG Qld.
Import QtF Qhq QvT Qa5Q QaB0.
Import QZr QYT.
Import Qxj QaCP Qms QFJ QxO QxA.
Import Qv4 Qayz Qyw Qyx Qyz Qys Qxs.
Import QRc Qu4 QaVv Qsc Qazr Qju Qnb.
Import Qsm QAd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Definition Ylp0 :=forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> Y1Y input=18 ->YPD input=62 ->le64 input 474<=200000000 ->Yyj input<=134217712 ->
forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YWV res out ->
let start:=set_clock k s0 in let root:=QG.entry_call in
Ybpu start /\YbAk start /\(YaJ8 start ->YaXC start) /\
((Yc9i start \/YeSG start) /\forall lower,YC root start(lower+1) ->
YB root start(lower+1) ->Yvc start lower /\YbCG start(lower+1)) /\
(YbjL start ->YLa start ->Ygw start ->QRs.YazX root start YSQ) /\
(YbjL start ->YLa start ->Ygw start ->forall b,reached root start YaW b ->Yfje start b /\YlA YaW b(YiJ start)YTH) /\
Ya2c start /\withdrawal_inputs start /\(forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YTL start lower).
End Qcdu.

Module QdNU.
Import QYo.
Import Qbqf Qxx.
Import Qbg2 QmW QaGC Qbkm Qa8U.

Import QXT.
Import QTe QFR.
Import Qcdu.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QiD QapH Qfm Qhq Qku Qb2.
Import QwD Qkq QaE QaN Qc6.
Import QaB0 QZr.
Import QeP QaNz Qazr QcB QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ QJ Qxd Qi1.
Import QcY QN QYT Qxj QaCP Qx5.
Import QG QnM Qxs Qu4 Qju Qms.
Import QFJ Qv4 Qayz QaJl QcLm QvU BBCopy.
Import QsN QdA Qbj Qaz5 Qa5 Qgj QbAj.
Import Qab QQ Qaj Qbp2 QaSH Qb8 Qap.
Import QkB Qk4 QaBq Qsq QuX Qau Qwz.
Import Qnb Qsm QAd.
Import Q0J.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QdNU.

Module QdNV.
Import QYo.
Import Qbqf Qxx.
Import Qbg2 QmW QaGC Qbkm Qa8U.

Import QXT.
Import QTe QFR.
Import QdNU.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj Qfm Qhq Qku Qb2 QwD.
Import Qkq QvU Qbj.
Import QeP Qazr QcB Qa5 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ QJ Qxd Qi1.
Import QcY QN Qxj Qx5 QG.
Import QnM Qxs Qu4 Qju Qms QFJ Qv4.
Import Qaj Qap QkB Qk4 Qcch Qsq QaB0.
Import QZr QYT QaCP Qayz.
Import QbY6 QxA Qsc QbPD Qk8 Qmp QaCr.
Import Qccg QbdE QuC QvS Qaa QaR2 QaUG.
Import Qnb Qsm QAd.
Import Q0J.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QdNV.

Module QdNW.
Import QYo.
Import Qbqf Qxx.
Import Qbg2 QmW QaGC Qbkm Qa8U.

Import Q1B.
Import QXT.
Import QTe QFR.
Import QdNV.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj Qmp Qfm Qhq Qku Qb2.
Import QwD Qkq QvU QeP.
Import Qk4 QcB QkF Qai Qkx Qe6.
Import Qfg Qeo QjQ QJ Qxd Qi1 QcY QN.
Import Qxj Qk8 Qx5 QG Qsq QnM.
Import Qu4 Qju QkB QaVu QYT QZr QvS.
Import Qaa QuC Qms QFJ QaR3 QaSF QaUH.
Import QaW7 QaY3 Qa0k Qa1g Qa12 QaTU Qnb.
Import Qsm QAd.
Import Q0J.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QdNW.

Module QbQn.
Import QYo.
Import Qbqf Qxx.
Import Qbg2 QmW QaGC Qbkm Qa8U.

Import QXT.
Import QTe QFR.
Import QdNW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj Qmp Qfm Qhq Qku Qb2.
Import QwD Qkq QvU QeP.
Import Qk4 QcB QkF Qai Qkx Qe6.
Import Qfg Qeo QjQ QJ Qxd Qi1 QcY QN.
Import Qxj Qk8 Qx5 QG Qsq QnM.
Import Qu4 Qju QkB Qa13 QaBo QvS Qaa.
Import QuC Qms QFJ QCK QaP7 QaP8 QaFW.
Import QaOP QaMt Q7Y Qnb.
Import Qsm QAd.
Import Q0J.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QbQn.

Module Qb55.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QMH Qb2 QT Qb7 Qai QJ QeW Qaa QN QG Qlz.
Import words.
Import Q67 Qaby QpX Qrw.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 Qb2 QvS QwD QY QahM Qkq Qb7 Qdh QuC QvU Qej QanD QCK QQn QeP Qk4 QcB QaM QkF QpZ Qfr Qkx Qo4 Qqh Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP Qad QnM Qu4 Qju Q7Y QadW QFJ QqT QSO Qam Qbl.
Import Qam5 QP6 QCk.
Import QN6.
Import Qms Qa8 QNW QiK.


Import QaqA QaqV Qarg QalK Q7x.
Import Q9I QAD.
Import QUw.
Import QZE.
Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 Qau QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qas Qcj Qh8 QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo Qag Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr QkL Qlr Qlv QcU QcY QaR QN Qih QG Qaz QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi Qcx.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qje Qacv Qvw QZ6 QeX QlI Qcz Qjy QJ Qoq.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import QuQ.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import panSem.
Import QEd QazF QET Qhi Qb4 Q6h Q7Z Qje QkL Qlv QcU Qih QMI Qlz Qg6 QadT QgF Qps QXr Qasb Qag1 QX3.
Import QaQ Qb2.
Import Q7f.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QaB Qax3 Qaw9 Qaws Qdm QVe Qb2 Qafj Qb0 QT Qah QU QahM Qb7 Qdh Qau QKS QJO QpB Qtp Qan QJe Qaj QaN QvY Qej Qba Qb4 Qaxa QQ Q2j QLf QpZ Qab Qai Qaf QJ Qo4 Qac Qqh QZ3 Qaa QN QG Qaz Qby Qagm QadW QSO Qam Qlz.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y QGI Qan6 Qms Qaok QY QiK QNW Qa8.
Import Qzg Qap8 Qarh QeW.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw QAS Q8j.
Import panSem.
Import Qps QXr Qasb Q7f Q8j.
Import QUZ QMw QaFs QaB5 QaBr.
Import Qlo.
Import panSem.
Import panSem.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
Import Qbd.
Import Qaz.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qb4.
Import Qgh.


Import Qcs.


Import QKt.
Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq.
Import panSem.
Import QtG Qab7.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QafC.

Import QakK Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Local Opaque evaluate.

Import QNF QJe Qcx QaMt Qawd QaFW QWj QX6.
Local Opaque evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 







Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
 



 
End Qb55.

Module Qcdv.
Import QaXb QbDS.
Import QmW QaY9 Qa7i QbgP QaMs Qa8U Qbct.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QjQ QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo QjQ Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.



Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo QjQ Qe6 Qfm Qfg.
Import Qa0j QaVu.

Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.

Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo QjQ Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import QaR3 QaVu Q3w Qnb Qsm QAd.


Import QAr Q2O.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qbkm QaFW.

 
End Qcdv.

Module Qcm3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qawd QaOP Qau Qaj QaBo QQ Qai QJ QbW Q64 QvH Qa8 QQ3 QN QG QaO QaP7 QaP8 QaFW QaMt Qms QaT QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbLm QbHY.
Import QeW.

Import QTu QaFW QaMt.
Import QLS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qan QaBo Qbt Qai QJ QOp QHq Qzg QVg QUf QPN QIy Qcx Qa8 QN Qih QG Qaz Qms QdZ.
Import QX2 QcC.
Import QjU.
Import Qec.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaXb QbDS.
Import QX2.
Import QTE.
Import QaBo Qaa.
Import QFr Q3w.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgj Qmp Qfm Qhq Qku Ql7 Qb2 QvS QwD QY QU QahM Qkq Qb7 Qdh QuC QvU Qan Qaj Qej QanD QCK QQn QeP Qk4 QcB QaM QQ QkF QpZ Qai Qfr Qkx Qe6 Qfg Qeo QJ Qo4 Qqh Qw8 Qxd Qi1 QcY QN Qxj Qk8 Qih Qx5 QG Qsq QwP Qad QnM Qu4 Qju QkB Q7Y QadW QFJ QqT QSO Qam Qbl QdZ Qae.
Import Qam5 QP6 QCk.
Import QN6 Qau.
Import QaN Qms Qcx Qa8 QNW QiK.
Import QjU.
Import Qec.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Import QaqA QaqV Qarg QalK Q7x.
Import Q9I Qab QAD.
Import QUw.
Import QZE Qb5y QaMt.
Import QNB.
Import QaXb QvS.
Import QmW QaY9 Qa7i QbgP QaMs Qa8U Qbct.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.



Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo Qe6 Qfm Qfg.
Import Qa0j QaVu.

Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.

Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import QaR3 QaVu Q3w Qnb Qsm QAd.


Import QAr Q2O.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qbg2 Qk1 Q7Y Qcx QNB.
Import Q0j Qec QX6.
Import QcmZ QbIc QaN.
Import QX2 QbZ3 QbUP QaFW Qb55.

 









 
End Qcm3.

Module Qbu2.
Import QaXb QvS.
Import QmW QaY9 Qa7i QbgP QaMs Qa8U Qbct.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.

Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo Qe6 Qfm Qfg.
Import Qa0j QaVu.
Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.
Import QaR3 QaVu Q3w Qnb Qsm QAd.
Import QAr Q2O.
Import ListNotations.
Import Qbg2 Qk1 Q7Y Qcx QNB QbZ3.
Import Q0j Qec QX6.
Import QcmZ QbIc QaN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qawd QaOP Qau Qaj QaBo QQ Qai QJ QbW Q64 QvH Qa8 QQ3 QN QG QaO QaP7 QaP8 Qms QaT QcC.
Import QbLm QbHY.
Import QeW.

Import QTu QaFW QaMt.
Import QLS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qan Qbt Qai QJ QOp QHq Qzg QVg QUf QPN QIy Qcx Qa8 QN Qih QG Qaz Qms QdZ.
Import QcC.
Import QjU.
Import Qec.
Import QaXb QbDS.
Import QX2.
Import QTE.
Import QaBo Qaa.
Import QFr Q3w.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgj Qmp Qfm Qhq Qku Ql7 Qb2 QvS QwD QY QU QahM Qkq Qb7 Qdh QuC QvU Qan Qaj Qej QanD QCK QQn QeP Qk4 QcB QaM QQ QkF QpZ Qai Qfr Qkx Qe6 Qfg Qeo QJ Qo4 Qqh Qw8 Qxd Qi1 QcY QN Qxj Qk8 Qih Qx5 QG Qsq QwP Qad QnM Qu4 Qju QkB Q7Y QadW QFJ QqT QSO Qam Qbl QdZ Qae.
Import Qam5 QP6 QCk.
Import QN6 Qau.
Import QaN Qms Qcx Qa8 QNW QiK.
Import QjU.
Import Qec.
Import ListNotations.
Import QaqA QaqV Qarg QalK Q7x.
Import Q9I Qab QAD.
Import QUw.
Import QZE Qb5y QaMt.
Import QNB.
Import QaXb QvS.
Import QmW QaY9 Qa7i QbgP QaMs Qa8U Qbct.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.

Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo Qe6 Qfm Qfg.
Import Qa0j QaVu.
Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.
Import QaR3 QaVu Q3w Qnb Qsm QAd.
Import QAr Q2O.
Import ListNotations.
Import Qbg2 Qk1 Q7Y Qcx QNB.
Import Q0j Qec QX6.
Import QcmZ QbIc QaN.
Import QX2 QbZ3 QbUP QaFW Qb55.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yd6o input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
YhD start(cut+1+1) ->
(cut<=clock start ->Ynu start(cut+1+1) /\Ygd start(cut+1+1)) ->
Y7x start(cut+1) /\(cut<=clock start ->Ybjl start(cut+1)).
Proof.
intros D start U P R Returns.
destruct(YcH _ _ _ U P)as(Up & Pp).
destruct(N.le_gt_cases cut(clock start))as[Limit|Late].
- destruct(Returns Limit)as(Sys & Tx).
pose proof(Yigo input ctxt s0 k(cut+1)D U P Sys Tx R)as Cr.
split;[exact Cr|intro _Limit].
refine(Yjew input ctxt s0 k D cut Up Pp _ R Sys Tx Limit).
intros x m At Time Name;exact(Cr x m At ltac:(lia)Name).
- split;[|intro Bad;lia].
intros x m At Time;exfalso;pose proof(YaH _ _ _ _ At);lia.
Qed.

 
Theorem YhFx input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
Yb3 start(cut+1) ->YhD start(cut+1+1) ->Ygd start(cut+1+1) ->
YhD start(cut+1) ->Yh6 start cut.
Proof.
intros D start U P Seeds Prior Txs Here.
destruct(Yd6o input ctxt s0 k cut D U P Prior
(fun _=>conj(YAv input ctxt s0 k(cut+1)D U P Seeds)Txs))as(Cr & Wr).
pose proof(Ycuu input ctxt s0 k cut D U P Here)as Pack.
exact(YewS input ctxt s0 k cut D U P
(YeBZ _ _(YbLz _ _ Pack))Cr Wr).
Qed.
End Qbu2.

Module Qcm4.
Import QaXb QvS.
Import QmW QaY9 Qa7i QbgP QaMs Qa8U Qbct.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.



Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo Qe6 Qfm Qfg.
Import Qa0j QaVu.

Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.

Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import QaR3 QaVu Q3w Qnb Qsm QAd.


Import QAr Q2O.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qbg2 Qk1 Q7Y Qcx QNB QbZ3.
Import Q0j Qec QX6.
Import QcmZ QbIc QaN.

Import Qbu2.

 
Theorem Yh7C input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in

(forall cut,YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->YhD start(cut+1)) ->
(forall cut,YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->cut<=clock start ->
Ynu start(cut+1+1) /\Ygd start(cut+1+1)) ->Ybpu start.
Proof.
intros D start Steps Returns cut U P.
destruct(YcH _ _ _ U P)as(Up & Pp).
destruct(Yd6o input ctxt s0 k cut D U P(Steps(cut+1)Up Pp) (Returns cut U P))as(Cr & Wr).
pose proof(Ycuu input ctxt s0 k cut D U P
(Steps cut U P))as Pack.
exact(YewS input ctxt s0 k cut D U P
(YeBZ _ _(YbLz _ _ Pack))Cr Wr).
Qed.
End Qcm4.

Module Qb56.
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
Import Parameters.
Import SourceSemantics.

Import QN Qbp QpV QKJ QY Qag Qap QZ QbV Qbr QaF QJ QG QT QQ QjR Qao Qbv QkZ Qxl Qp1 Qer Qab Qd6 Qaqy QKD Qk5 Qbe QxX QHj Qam Qnv QcK QbA QeV Qj6 Qh1 Qkb QhS Qom Qxp QjM.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YatB(o:S)ev rec(x:S):=
rjbL o ev rec x /\record_words o x rec /\Yj x ev 88=Yj o ev 88.

Lemma setup_data(o x z:S)ev rec:
Yx z=Yx x ->YatB o ev rec x ->YatB o ev rec z.
Proof.
intros E(L & W & H);split;[exact(rjbL_data o x z ev rec E L)|].
split;[intros i I|];unfold Yj;rewrite(f_equal fst E:memory z=memory x);[exact(W i I)|exact H].
Qed.

Lemma YbPY(x z o:S)ev rec:
YG ev ->w2n rec+104<=w2n ev ->YatB o ev rec x ->rjbL o ev rec z ->
(forall a,w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
(w2n a<w2n ev \/a=(ev+n2w 88)%w) ->memory z a=memory x a) ->
YatB o ev rec z.
Proof.
intros(_ & Roof & _)Gap(_ & W & H)L Keep;split;[exact L|].
change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=96 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- intros i I;transitivity(Yj x rec i);[|exact(W i I)].
assert(E:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
apply Keep;[lia| | |left;lia];intro Bad;apply(f_equal w2n)in Bad;rewrite O in Bad by lia;lia.
- transitivity(Yj x ev 88);[|exact H].
apply Keep;[rewrite O by lia;lia| | |right;reflexivity];intro Bad;apply(f_equal w2n)in Bad;rewrite !O in Bad by lia;lia.
Qed.
Lemma setup_store(x z o:S)ev rec a e r:
YuS[72;184]a e=true ->YG ev ->w2n rec+104<=w2n ev ->
YatB o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaU r ->YatB o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
refine(YbPY x z o ev rec Fe Gap Ix(YarP x z o ev rec a e r Sq Fe Gap(proj1 Ix)Run Flow)_).
pose proof(proj1 Ix)as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
intros addr _ _ _ Aw;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro E0;subst addr.
assert(i=72 \/ i=184)by(cbn in In;intuition lia).
destruct Aw as[Low|Same];[rewrite Off in Low by lia;lia|apply(f_equal w2n)in Same;rewrite !Off in Same by lia;lia].
Qed.
Theorem YkZI(start e y o:S)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(YatB o ev rec)site f args) ->
YatB o ev rec e ->evaluate(YdN(Yh f0),e)=(r,y) ->YaU r ->
YatB o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=YatB o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(setup_data o x z ev rec E)).
assert(Check:Yj7 YqI(effect_function Yx1 5)(YdN(Yh f0))=true)
by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(Yzp _ e Q T _(Yoq _ _ Q T Yx1 _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live & Words & Log).
pose proof Live as((Sx & Ox) & Bf & Ba).
assert(Step:YcE f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|];split.
- intros i I;exact(proj2(YahD _ e ev rec(rec+n2w i)%w _ M Fe Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At(conj Sx(Words i I))Enter Body Fl)).
- destruct(Yayv x ev rec 88 Fe Gap Sx eq_refl)as(K & _ & _ & _ & _ & Apart & _).
exact(proj2(proj2(YBk _ e ev rec(ev+n2w 88)%w _ M Fe Gap K site f args Test Here
x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
pose proof(proj1(proj1 Sx))as Ev.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(YbPY x z o ev rec Fe Gap Ix _ _).
2:{ intros a _ _ _[A| ->];apply Mem;left;[lia|rewrite Yq by lia;lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgN Yhe _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
refine(YbPY x z o ev rec Fe Gap Ix(YEE start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Live Enter Body Fl)_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root'|];destruct site';cbn[YJ]in Here';try contradiction;destruct Here' as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
intros a A B1 B2 _;exact(Hz a A B1 B2).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(setup_store x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End Qb56.

Module QdNX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qcj QT Qb8 QaK Qap QbV Qgx QbQ Qaj Qask Qte QQ QjR Qab Qai QJ Qac Qa7l Qa3j Qaa QaG QN QG QKi Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QpV Qb56 QKJ Qbr QCD QbKd Qgw QY QZ Qafx QMG Qia QpG QkZ.
Lemma Ykn4 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre r,evaluate(YdN(Yh(Yaz op)),h)=(r,pre) ->YaU r ->
rjbL h ev rec pre /\record_words a pre rec /\(r=None ->Yj pre ev 88=Yj a ev 88).
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yi7 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y5H input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.

intros pre r Run Flow.
assert(Inv:YatB h ev rec pre).
{ refine(YkZI start h pre h _ ev rec r Kind(proj1 M)Root Mh Fr Gap _ _ Run Flow).
2:{ change(YatB(Yl h)ev rec(Yl h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))(conj(fun i _=>eq_refl)eq_refl)). }
intros site f args W Ne Here x p ls rt rv z At Full Enter Eval Good.
pose proof Full as(((St & Obs) & BG) & _).
destruct(Ybed input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At
(conj(conj St(fun _ _=>eq_refl))BG)Enter Eval Good)as(((Next & _) & Bz) & Keep).
refine(YbPY x z h ev rec Fr Gap Full(conj(conj Next _)Bz)_).
- intros q Watch;rewrite Keep;[exact(Obs q Watch)|].
destruct Watch as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- intros q LowQ _ _ _;exact(Keep q LowQ). }
destruct Inv as(L & Words & Log);split;[exact L|];split.
- intros i I;rewrite(Words i I);exact(f_equal(fun x=>Yj x rec i)Eq).
- intros _;rewrite Log;exact(f_equal(fun x=>Yj x ev 88)Eq).
Qed.
End QdNX.

Module QcOM.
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
Import Parameters.
Import SourceSemantics.

Import QN Qbp QpV QKJ QY Qag Qap QZ QbV Qbr QaF QJ QG QT QQ QjR Qao Qbv QkZ Qxl Qp1 Qer Qab Qd6 Qaqy QKD Qk5 Qbe QxX QHj Qam Qnv QcK QbA QeV Qj6 Qh1 Qkb QhS Qom Qxp QjM.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaMl Qbu.
Definition price_before(f0:decl 64):=before_mark Yqw(YdN(Yh f0)).
Definition Yfuv f:=Yx1 f && negb(bool_decide(f=strlit "extend_memory")).
Lemma YhIQ f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yj7 YqI(effect_function Yfuv 5)(price_before f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Definition Yaww(o:S)ev rec(x:S):=
rjbL o ev rec x /\Yj x ev 32=Yj o ev 32.

Lemma YghT(o x z:S)ev rec:
Yx z=Yx x ->Yaww o ev rec x ->Yaww o ev rec z.
Proof.
intros E(L & H);split;[exact(rjbL_data o x z ev rec E L)|].
unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact H.
Qed.
Lemma YghU(x z o:S)ev rec a e r:
YuS[72;184]a e=true ->YG ev ->w2n rec+104<=w2n ev ->
Yaww o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaU r ->Yaww o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
split;[exact(YarP x z o ev rec a e r Sq Fe Gap(proj1 Ix)Run Flow)|].
transitivity(Yj x ev 32);[|exact(proj2 Ix)].
pose proof(proj1 Ix)as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Theorem Yjsk(start e y o:S)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(Yaww o ev rec)site f args) ->
Yaww o ev rec e ->evaluate(price_before f0,e)=(r,y) ->YaU r ->
Yaww o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=Yaww o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(YghT o x z ev rec E)).
pose proof(YhIQ f0 Kind)as Check.
refine(Yzp _ e Q T _(Yoq _ _ Q T Yfuv _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live & Log).
pose proof Live as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcE f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(K:Yls ev rec(ev+n2w 32)%w).
{ split;[right;rewrite Off by lia;lia|].
intros i I Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Apart:Ytw x ev(ev+n2w 32)%w).
{ pose proof Sx as((_ & _ & _ & base & sp & cap & fp & top & Lb & _ & Lc & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite Lb in Hb;injection Hb as <-;rewrite Lc in Hc;injection Hc as <-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YBk _ e ev rec(ev+n2w 32)%w _ M Fe Gap K site f args Test Here
x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
apply Bool.andb_true_iff in B as(B & Ne);apply Bool.negb_true_iff in Ne.
assert(Diff:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
split.
2:{ transitivity(Yj x ev 32);[apply Mem;left;rewrite Yq by lia;lia|exact Log]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(YgN Yqw _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' & R & H).
exact(Writers site' f args Wr Diff H x p ls rt r0 z R Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YghU x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End QcOM.

Module QdNY.
Import Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQy QTa Qrq QT QN QQ Qap QY Qvf QeN Qa9h Qgx QhF Qbc QaF QaX Qak Qat QeK Qhz Qbh Q33 Qam Qbq Qeq QcZ Qh1 Qa7 QU QJ QbA QxF QuE.
Open Scope N_scope.

Import QaMl QaM Qb3B.

Definition Ycrc {F} p(s:state 64 F)q u:Prop:=
forall target x,caller_path Yqw target x q u ->
caller_path Yqw target x p s.

Lemma YeSW {F} k sh name args q(s t:state 64 F)ret vs b ls rt val z:
evaluate(DecCall k sh name args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)name vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Ycrc(DecCall k sh name args q)s q(set_var k val(set_locals(locals s)z)).
Proof.
intros E Read Look Body target x Path.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Read,Look in E.
destruct(clock s=?0)eqn:Tick;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate,Body in E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[A B];apply bool_decide_spec in A,B.
assert(Ent:entry_call s name args b ls rt)by(exists vs;auto).
eapply after_bind;[reflexivity|exact Ent|exact Body|exact A|exact B|exact Path].
Qed.
Theorem Yk3b {F} fuel p root(start s t:state 64 F)ev ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->YG ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,Ycrc p s tail u /\reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last /\globals u=globals s /\
forall off,off<232 ->off<>16 ->Yj u ev off=Yj s ev off.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Site E.
Ltac same_pricing_scan S st last:=injection S as <- <-;exists st,last;split;[intros target x P;exact P|];split;[assumption|split;[assumption|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]].
- same_pricing_scan Scan s t.
- destruct p;try solve[same_pricing_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn[scan_message_operands]in Scan;destruct(Yrh f)as[cost|]eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yw5 s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(Yguj s mid _ f _ ev cost Price M Fm Ev Bind)as(G & Keep).
destruct(IH rest mid last q consumed Next(YP _ _ _ _ Call M)Fm(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))G)Ev)At Body)as(u & final & Lift & R & Tail & Exit & Gu & Cells).
exists u,final;split;[intros target x P;exact(YeSW _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Args Look Call target x(Lift target x P))|];split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End QdNY.

Module QdNZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.
Import backend_common.

Import QN Qa77 QQ Qap QaE QY QbON QmJ QdNY QahO QJ Qac QaM Qag Qbc5 Qob Qat QeK QeT QacB Qhw QaQZ QbF3 QT Qabx QbX9 QctX QbGN Qgx Qy8 QciT QaX Qid Qab Qaa.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate Yi guestAst.

Theorem Yj31 {F}(s t:state 64 F)ev gas cur key tail rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(YavX key tail,s)=(Some(panSem.Return rv),t) ->
exists a b c d i j k l fee delta(u last:state 64 F),
FLOOKUP(locals s)(strlit "out_start")=Some(YiK a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(YiK i j k l) /\
Ycrc(YavX key tail)s(Y0z tail)u /\
reached(YavX key tail)s(Y0z tail)u /\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y0z tail,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\YAr[strlit "out_start";strlit "out_size"]s u /\ Yx u=Yx s /\
w2n fee+100<=w2n gas /\w2n delta<274877906944 /\
(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(YeSW _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Args L Body)as L1.
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YavX key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",YgM);(strlit "n1",YgM);(strlit "s2",YgM);(strlit "n2",YgM)],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ycw9 entry z value C Body)as(f & delta & -> & Limit).
pose proof(YciT entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
pose proof(YeSW _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail Arg Look Call)as L2.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YaEU st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YD u ev)by(unfold YD;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(YePd u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin & Paid).
assert(Slots:YAr[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(YePs entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
assert(Lift:Ycrc(YavX key tail)s(Y0z tail)u)by(intros target x P;exact(L1 target x(L2 target x P))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(YeCE entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
Theorem YkQN {F} op(s t:state 64 F)ev gas cur rv:
(op=244 \/op=250) ->mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
let prog:=Yh(Yaz op)in let tail:=after_access prog in
exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,
reached prog s(YavX(Ygx op)tail)at_quote /\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(YiK a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(YiK i j k l) /\
Ycrc prog s(Y0z tail)at_payment /\
reached prog s(Y0z tail)at_payment /\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y0z tail,at_payment)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\YAr[strlit "out_start";strlit "out_size"]at_quote at_payment /\ YD at_payment ev /\ Yj at_payment ev 32=panSem.Word cur /\
w2n fee+100<=w2n gas /\w2n delta<274877906944 /\
(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Yk3b 8 prog prog s s t ev rv(YeTa op)6(scanned_to_quote op Op)M Fr Ev(reached_root _ s)Run)as(v & e & Scan & Reach & Body & Eouter & Globals & Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg & z & Read & Exec & DeclEnd).
destruct(Qid.YPI _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in *.
assert(At:reached prog s(YavX(Ygx op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:YD u ev)by(unfold YD;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i[32;64] ->Yj u ev i=Yj s ev i)by(intros i[<-|[<-|[]]];apply Cells;lia).
destruct(Yj31 u z ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al Exec)
as(a & b & c & d & i & j & k & l & fee & delta & paid & last & Off & Size & Next & Visit & Quote & Payment & Equote & Slots & Data & Fee & Delta & Capped & Extent).
assert(Lp:Yj paid ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YD paid ev)by(unfold YD;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yl t=Yl last)by(rewrite Eouter,DeclEnd;exact Equote).
assert(Lift:Ycrc prog s(Y0z tail)paid).
{ intros target x Path;apply(Scan target x).
eapply after_dec;[reflexivity|exact Read|reflexivity|exact(Next target x Path)]. }
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj Lift(conj(Yn _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent)))))))))))))).
Qed.
End QdNZ.

Module Qcyl.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.
Import backend_common.
Import words.
Import Parameters.

Import QN Qa77 Qbu QaMl QT Qgx QbYa QQ Qap QaE QY QJ QhS QU Qac QmJ Qbc5 Qob QdNZ Qa8 Qaa QaM Qci Qb3C Qab Qah Qce QbA QcHB QkZ QjR QbKd Qat QzG Qa7 Qj3 QaYT QcaE QbQ Qaw BBCopy.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate Yi guestAst.

Definition Yb6U {F} op(h:state 64 F)ev cur:=
forall z,evaluate(before_mark Yqw(Yh(Yaz op)),h)=(None,z) ->
length_at z ev cur.
Theorem YkfA {F} op(s t:state 64 F)ev gas cur rv:
(op=244 \/op=250) ->mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
let p:=Yh(Yaz op)in
exists(en closed next last:state 64 F)result a b c d i j k l(fee delta:word 64),
reached p s YcX en /\ Ya en(strlit "expand_by")delta /\evaluate(YcX,en)=(Some(panSem.Return result),closed) /\
reached p s(YapX op)next /\ evaluate(YapX op,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\
FLOOKUP(locals next)(strlit "out_start")=Some(YiK a b c d) /\FLOOKUP(locals next)(strlit "out_size")=Some(YiK i j k l) /\
w2n fee+100<=w2n gas /\w2n delta<274877906944 /\
(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n cur+w2n delta) /\
(YD en ev ->Yj en ev 32=panSem.Word cur ->Yj next ev 32=panSem.Word(cur+delta)%w /\YD next ev) /\ (Yb6U op s ev cur ->length_at en ev cur).
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run p.
destruct(YkQN op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(q & paid & endc & a & b & c & d & i & j & k & l & fee & delta & At & Off & Size & Lift & Pay & X & Body & OuterExit & Args & Ep & Lp & Fee & Limit & Capped & Fits).
destruct(YgzG op paid endc rv fee delta Op(eq_trans(YlG _ _ _ _ Pay)(proj1 M))X Body)
as(site & en & closed & next & last & result & Site & Slots & Visit & Arg & Expand & After & Data & Loc & Tail & InnerExit & finish & Prefix & Snapshot).
pose proof(Yn _ _ _ _ _ _ Pay Visit)as Reach.
exists en,closed,next,last,result,a,b,c,d,i,j,k,l,fee,delta;split;[exact Reach|split;[exact Arg|split;[exact Expand|split;[exact(Yn _ _ _ _ _ _ Pay After)|split;[exact Tail|split;[exact(eq_trans OuterExit InnerExit)|]]]]]].
split;[rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off|].
split;[rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size|].
split;[exact Fee|split;[exact Limit|split;[exact Capped|split;[exact Fits|]]]].
split.
2:{ intro Writers;apply(YdDw finish en ev cur(eq_sym Snapshot)).
destruct(YgP _ _ _ _(YgzH op Op)_ _ _ _ _(reached_root _ paid)Body)
as(caller & stop & Path & _).
destruct(YfW _ _ _ _ _ Path)as(z & Z & Frame).
rewrite Prefix in Z;injection Z as <-.
destruct(YfW _ _ _ _ _(Lift _ _ Path))as(early & Exec & Same).
exact(YdDw early finish ev cur(eq_trans Frame(eq_sym Same))(Writers early Exec)). }
intros Active Length;split.
- unfold Yj;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ye1v en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active Length Arg Expand).
- unfold YD;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yao _ _(proj1 active_writer_table)(YcX,en) (eq_trans(YlG _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active).
Qed.
Theorem Ykfz {F} op(s t:state 64 F)ev gas cur rv:
(op=244 \/op=250) ->mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
let p:=Yh(Yaz op)in
exists(expansion closed entry final:state 64 F)cost_result started off size delta,
reached p s YcX expansion /\Ya expansion(strlit "expand_by")delta /\
evaluate(YcX,expansion)=(Some(panSem.Return cost_result),closed) /\
reached p s(Yh guestFn_generic_call)entry /\ evaluate(Yh guestFn_generic_call,entry)=(Some(panSem.Return started),final) /\(started=ValWord(n2w 1) ->Yl t=Yl final) /\
Ya entry(strlit "out_start")off /\Ya entry(strlit "out_size")size /\w2n delta<274877906944 /\
(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(size=n2w 0 \/w2n off+w2n size<=w2n cur+w2n delta) /\
(YD expansion ev ->Yj expansion ev 32=panSem.Word cur -> YD entry ev /\ Yj entry ev 32=panSem.Word(cur+delta)%w /\ (size=n2w 0 \/w2n off+w2n size<=w2n(Y8(memory entry)ev 32))) /\ (Yb6U op s ev cur ->length_at expansion ev cur).
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run p.
destruct(YkfA op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(en & closed & next & last & result & a & b & c & d & i & j & k & l & fee & delta & At & Arg & Expand & After & Tail & Outer & Off & Size & Fee & Limit & Capped & Fits & Stored & Before).
destruct(YfVO op next last a b c d i j k l rv Op(eq_trans(YlG _ _ _ _ After)(proj1 M))Off Size Tail)
as(site & fin & Visit & O & Z & E & Middle & Frame).
pose proof(Yn _ _ _ _ _ _ After Visit)as Site.
assert(Actual:Y2l(YnY op)=DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(YnY op)))(snd(Yj9(YnY op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site E)as(vs & pc & ls & rt & started & final & z & Args & Look & Entry & Body & _ & TailRun).
pose proof Look as LocalLook.
rewrite(YlG _ _ _ _ Site),(proj1 M)in Look.
destruct(Yf3b op site vs pc ls rt _ _ Op O Z Args Look)as(-> & Foff & Fsize).
assert(Exit:started=ValWord(n2w 1) ->Yl t=Yl final).
{ intros ->;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs' & b' & ls' & rt' & val & z' & u & A & L & B & K & Back).
rewrite Args in A;injection A as <-;rewrite LocalLook in L;injection L as <- <- <-;change(evaluate(Yh guestFn_generic_call,set_locals ls(dec_clock site))=(Some(panSem.Return val),z'))in B;rewrite Body in B;injection B as <- <-;rewrite TailRun in K;injection K as <-.
assert(End:snd(Yj9(YnY op))=after_started)by(destruct Op as[->| ->];reflexivity).
rewrite End in TailRun;apply started_skip in TailRun;[rewrite Outer,Middle,Back,TailRun;reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
eexists en,closed,_,final,result,started,_,_,delta;split;[exact At|split;[exact Arg|split;[exact Expand|split;[exact Entry|split;[exact Body|split;[exact Exit|split;[exact Foff|split;[exact Fsize|split;[exact Limit|split;[exact Capped|split;[exact Fits|]]]]]]]]]]].
split;[|exact Before].
intros A L;destruct(Stored A L)as(Length & Enext);destruct(Frame ev Enext)as(Act & Keep).
assert(Same:Yj site ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite Keep;[exact Length|intro Eq;apply Qa7.Ydg in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }
split;[exact Act|split;[exact Same|]].
change(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n(theWord(Yj site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
Lemma YknJ {F} op(h t en:state 64 F)ev gas cur rv:
(op=244 \/op=250) ->mapped h ->YG ev ->YD h ev ->
Yj h ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Yj h ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
reached(Yh(Yaz op))h Ybm en ->
Yb6U op h ev cur ->Y8o en ev.
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run R Helpers.
destruct(Ykfz op h t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(x & closed & entry & final & exp_result & started & off & size & delta &
At & Arg & Expand & Visit & Call & Exit & Off & Size & Limit & Capped & Window & Placed & Before).
pose proof(YeU6 op h entry en Op(proj1 M)Visit R)as Eq.
subst entry.
destruct(Before Helpers)as(A & L).
exists off,size;exact(conj Off(conj Size(proj2(proj2(Placed A L))))).
Qed.

Corollary YknK {F} op(h t en:state 64 F)ev rv:
(op=244 \/op=250) ->mapped h ->YG ev ->YD h ev ->
Yab h ev ->Y7 h ->YdU h ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
reached(Yh(Yaz op))h Ybm en ->
Yb6U op h ev(Y8(memory h)ev 32) ->Y8o en ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R.
destruct(Yub h ev Buf Arena(Range ev Ev))as(Len & Gas & Cap & Al & Roof).
exact(YknJ op h t en ev _ _ rv Op M Fr Ev Gas Cap Len Roof Al Run R).
Qed.
End Qcyl.

Module QdN0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QbA.
Import Qcj QT Qb8 QaK Qap QbV Qgx QbQ Qaj Qask Qte QQ QjR Qab Qai QJ Qac Qa7l Qa3j Qaa QaG QN QG QKi Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Import QpV Qb56 QKJ Qbr QCD QbKd Qgw QY QZ Qafx QMG Qia QpG QkZ.

Import QbA.
Import QcOM Qcyl QbYa Qbu QaMl QcK.
Lemma Ykn3 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
Yb6U op h ev(Y8(memory h)ev 32).
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yi7 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y5H input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.

intros pre Run.
assert(Same:before_mark Yqw(Yh(Yaz op))=price_before(Yaz op))
by(destruct Lop as[->| ->];reflexivity).
rewrite Same in Run.
assert(Inv:Yaww h ev rec pre).
{ refine(Yjsk start h pre h _ ev rec None Kind(proj1 M)Root Mh Fr Gap _ _ Run Logic.I).
2:{ change(Yaww(Yl h)ev rec(Yl h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))eq_refl). }
intros site f args W Ne Here x p ls rt rv z At Full Enter Eval Good.
pose proof Full as(((St & Obs) & BG) & _).
destruct(Ybed input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At
(conj(conj St(fun _ _=>eq_refl))BG)Enter Eval Good)as(((Next & _) & Bz) & Keep).
refine(conj(conj(conj Next _)Bz)_).
- intros q Watch;rewrite Keep;[exact(Obs q Watch)|].
destruct Watch as([(i & Small & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- transitivity(Yj x ev 32);[|exact(proj2 Full)].
apply Keep;rewrite Yq by(destruct Fr as(_ & Rf & _);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Inv as(((St & _) & _) & Len).
split;[exact(proj1(proj1 St))|rewrite Len;apply Ybo].
Qed.
End QdN0.

Module QcON.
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
Import alignment.
Import SourceSemantics Parameters.
Import QaVm QcaA QbjP QY Qkw Qa2 Qb8 QcK QcW QZ QbF Qap QaE QR8 QsY QQ QiP QgB QoL Qab Qbq QoB QkT QJ Qac Qag QiX Qj4 Qaa QN QG Qj3 QPe Qaw.
Import QbjW QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaG0 QaVl Q5W QaYT QbrL QaIQ QKJ QaT5 Qcc QbS.

Lemma YknR input ctxt s0 k(s t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->YlW s ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yn5 s ev rec ->Y8o s ev ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YEd s t ev rec.
Proof.
intros D R M Arena Fr Gap St Args Chain N Log Fits Run.
pose proof(YaYF s t ev rec(proj1 M)Arena Fr Gap St Log Args Run)as Site.
pose proof(YaTW s t ev rec tail root stack Chain N M Arena Fr Gap St Log Site)as Entry.
destruct(Ydm2 input ctxt s0 k s t ev rec tail root stack D R Fr Gap Log Entry)
as(child & cr & msg & (_ & Cur & _) & _ & (_ & Words & _) & _ & _ & _ & _ & Out).
split.
- intros i I;apply Words;lia.
- intros _ fresh Lookup;split.
+ rewrite Cur in Lookup;injection Lookup as <-;exact(Out Fits).
+ exact(proj1(YdOC input ctxt s0 k s t ev rec D R M Arena Fr Gap St Args Run)fresh Lookup).
Qed.
End QcON.

Module Qcm5.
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
Import Parameters.
Import SourceSemantics.

Import QN Qbp Qjf QKJ Qag QY Qap QWz QpV QZ QbV QaF QaJ QQ Qqk Qa2 QT QFK Qbq Qae0 QcK Qaim Qbr Qaqy Qv6 QaB Qqs Qak Qb8 Qj3 Qamt Qab.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Definition Yahm {F}(o s:state 64 F)ev rec :=
Ydo o s ev rec /\record_words o s rec.

Lemma YgQd {F}(o s t:state 64 F)ev rec:
Yx t=Yx s ->Yahm o s ev rec ->Yahm o t ev rec.
Proof.
intros E(B & W);split;[exact(YqN o s t ev rec E B)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory t=memory s);exact(W i I).
Qed.

Lemma YdQN {F}(s t o:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
Yahm o s ev rec ->Yahm o t ev rec.
Proof.
intros Fr Gap Gl Keep(Bank & Old);split;[exact(Yawz s t o ev rec Fr Gap Gl Keep Bank)|].
intros j J;unfold Yj;rewrite Keep;[exact(Old j J)|].
intros i I E;apply(f_equal(@w2n 64))in E.
assert(i<=216)by(cbv[Yjf List.In]in I;intuition lia).
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdQr {F}(s t o:state 64 F)ev rec a e:
YuS Yjf a e=true ->YG ev ->w2n rec+104<=w2n ev ->
Yahm o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->Yahm o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ s ev dst v Safe(proj1(proj1(proj1(proj1 Bs))))A V)as(i & scalar & In & -> & ->).
exact(YdQN s t o ev rec Fe Gap(proj2(Ybi _ _ _ _ Run))
(fun addr Away=>proj2(proj2(YbE _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.

Lemma YgPb {F}(s t o:state 64 F)ev rec:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yahm o s ev rec ->evaluate(Yo2,s)=(None,t) ->Yahm o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1(proj1 Bs))))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbD k _(Ybw k 3)(Yo2)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YdQN s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(YbjC entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybo entry ev 64)(Ybo entry ev 72)(Ybo entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Away;apply Other;apply Away;cbn[Yjf List.In];auto 8.
Qed.

Lemma YgPd {F}(s t o:state 64 F)ev rec r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yahm o s ev rec ->evaluate(YHU,s)=(r,t) ->YaU r ->Yahm o t ev rec.
Proof.
intros M Fr Gap(Q & W)Run Flow;split.
- exact(YeFj s t o ev rec r M Fr Gap Q Run Flow).
- intros i I;transitivity(Yj s rec i);[|exact(W i I)].
exact(Yb98 YHU s t ev rec 2 r reject_push_effect M Fr Gap
(proj1 Q)Run Flow(rec+n2w i)%w(or_introl(ex_intro _ i(conj I eq_refl)))).
Qed.

Lemma Ykz6 {F}(s t o:state 64 F)ev rec rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yahm o s ev rec ->evaluate(YOy,s)=(Some(panSem.Return rv),t) ->Yahm o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(YaB Yo2 _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(YdQr s u o ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(YdQr u v o ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(YgPb v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(YgPd w t o ev rec _(YP _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.

 
Theorem YgRE {F}(s t:state 64 F)ev rec flag:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\Yahm s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(Yb8H s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yahm s u ev rec).
{ apply(YdQN s u s ev rec Fr Gap Gl);[|exact(conj(conj Sx(fun a _=>eq_refl))(fun i _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
pose proof(Ykz6 u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(YgQd s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
End Qcm5.

Module Qb0a.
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
Import Parameters.
Import QTS QaIv QasW QT QU Qeq QeO Qgw QpG Qga QaK QZ QbF Qap QaE Qgx QQ Qbp QaH QJ Qac Q7B QiU QN QEZ Qay QgS QhH.
Import QbjW.
Import Qa0a Qa7 QY.
Import QyZ QbS.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Import QavU QatA Qc2z QaGf Qbul Qt3 Qkv Q06 Qf7 Qad QqM QbS Qcc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qb8.

Import QaT5 QanK QbZ.

Definition Yb96(a y:S)ev rec :=
YD y ev /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y /\
(forall i,i=72 \/ i=80 ->Yj y rec i=Yj a rec i).

Definition YdUA(a:S)op ev rec lower :=
(forall h y r,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return r),y) ->
lower<=clock y ->YEd a y ev rec) /\
(forall h y exn,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
lower<=clock y ->Yb96 a y ev rec).

Lemma Ye4i op(a out:S)ev rec lower:
List.In op[240;241;242;244;245;250] ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
YdUA a op ev rec lower ->
evaluate(Yz,a)=(None,out) ->lower<=clock out ->YEd a out ev rec.
Proof.
intros Kind Fetch M Fe Gap(Success & Failed)Call Time.
pose proof(reached_root Yz a)as Site.
set(en:=YaY a(n2w op)).
pose proof(Yis Yz a a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:Y9D op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YaIM op Valid))as Fn.
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(YyM Yz a en z op _ _ rv(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(YEd a(Yl z)ev rec).
rewrite Fin;apply(Success x y val Visit Eq Eval).
exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Visit Call Eval)).
- destruct(YyL Yz a en z op _ _ exn(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:Yb96 a z ev rec).
{ change(Yb96 a(Yl z)ev rec).
rewrite Fin;apply(Failed x y exn Visit Eq Eval).
exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Visit Call Eval)). }
destruct Both as(Ez & Cz & Bz & Slots).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(YEd a(Yl out)ev rec).
rewrite End;change(YEd a u ev rec);split.
+ intros i I;unfold Yj;rewrite Words by exact(proj2(Yzf ev rec i Fe Gap I)).
exact(Slots i I).
+ intro No;exfalso;apply No;unfold YD;rewrite Keys by(now left);exact Ez.
Qed.
End Qb0a.

Module QdaX.
Import Qcyl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbr Qa4m QaEf Q4k QCD QXH QatA Qbcd QbwE QT QU QaK Qap QaE Qgx QbK QaM QQ QbZ QjR Qbp Qab Qai QaH QoB QaaR QJ Qac Qag QkZ QiU Qaa QN QG Qay Qj3 QzG.
Import QbjW.
Import QbjX Qa0a.
Import QxF.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbDs Qa8A QbrL QaIP Qart Qb8 QbS Qad QeJ QbOO Qaj QZ QhE QqM.


Import BBCopy QaYT QY QT Qap QaE Qgx QbKd QbQ QQ QbYa QcaE QJ QbA QN Qj3 Qaw.

Import QpV QcON Qcm5 QaT5 QKJ Q5W Qaqy Qcc QCD Q4k QaG0 Qkv.

Lemma YkFx(en mid post fin t:S)ev rec flag rv:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->Yaw en ev rec ->
evaluate(Ybm,en)=(Some(panSem.Return flag),mid) ->flag<>ValWord(n2w 1) ->
Yl post=Yl mid ->mapped post ->
evaluate(QCD.after_started,post)=(Some(panSem.Return rv),fin) ->
Yl t=Yl fin ->YEd en t ev rec.
Proof.
intros M Fr Gap St Call Reject Fp Mp Tail Exit.
destruct(YgRE en mid ev rec flag M Fr Gap St Call Reject)as(_ & Live).
assert(Post:Yahm en post ev rec).
{ change(Yahm en(Yl post)ev rec);rewrite Fp;exact Live. }
change(YEd en(Yl t)ev rec);rewrite Exit;change(YEd en fin ev rec).
destruct Post as(Bank & Words);split.
- intros i I;assert(Small:i<=96)by lia;transitivity(Yj post rec i);[|apply Words;lia].
exact(Yb98 _ post fin ev rec 1 _ started_tail_checked Mp Fr Gap(proj1 Bank)Tail Logic.I
(rec+n2w i)%w(or_introl(ex_intro _ i(conj Small eq_refl)))).
- intro Bad;exfalso;apply Bad.
exact(proj1(proj1(proj1(YLp post fin en ev rec _ 1 _
started_tail_checked Mp Fr Gap Bank Tail Logic.I)))).
Qed.

Lemma YknY input ctxt s0 k lower(a h t:S)op ev rec tail root stack rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh(Yaz op))h ->
(op=244 \/op=250) ->mapped h ->YG ev ->w2n rec+104<=w2n ev ->YD h ev ->
Yab h ev ->Y7 h ->YdU h ->
nested_frames root stack((ev,rec)::tail) ->
Yb6U op h ev(Y8(memory h)ev 32) ->
(forall pre,evaluate(YdN(Yh(Yaz op)),h)=(None,pre) ->
YaK pre ev rec tail /\Yaw pre ev rec /\Yn5 pre ev rec /\record_words a pre rec) ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YEd a t ev rec.
Proof.
intros D start U P Hit Kind M Fr Gap Ev Buffer Arena Copy Nest Helpers Prefix Run Time.
set(f:=Yaz op)in *.
assert(Args:fst(Yj9(Yh f))=fst(Yj9(YnY op)))
by(unfold f;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f)))QCD.after_started))
by(unfold f;destruct Kind as[->| ->];reflexivity).
destruct(Yafs op _ h t rv Kind Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre Pre)as(Chain & Stack & Log & Words).
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
pose proof(path_mapped _ _ _ _ M R)as Men.
assert(Pub:YEd en t ev rec).
{ destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ exact(YkFx en mid post fin t ev rec flag rv Men Fr Gap St E Fail Fp Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(Yn _ _ _ _ _ _ Hit R)as Reach.
pose proof(Ya4 _ _ _ _ _ _ _ _ R Run E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P Reach ltac:(lia))as Ga.
pose proof(YknK op h t en ev rv Kind M Fr Ev Buffer Arena Copy Run R Helpers)as Fits.
change(YEd en(Yl t)ev rec);rewrite Eq.
refine(YknR input ctxt s0 k en mid ev rec tail root stack D Reach Men Ga Fr Gap St Q _ Nest _ Fits E).
- refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
exact(Yim pre en ev rec _(eq_sym(f_equal fst Data:memory pre=memory en))(proj2(proj2 Chain))).
- intros l Cell;apply Log;unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
split;[|exact(proj2 Pub)].
intros i I;rewrite(proj1 Pub i I);unfold Yj;rewrite <-(f_equal fst Data:memory pre=memory en);apply Words;lia.
Qed.
End QdaX.

Module QcOO.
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
Import Parameters.
Import SourceSemantics.

Import QN Qbp Qjf QKJ Qag QY Qap QWz QpV QZ QbV QaF QaJ QQ Qqk Qa2 QT QFK Qbq Qae0 QcK Qaim Qbr Qaqy Qv6 QaB Qqs Qak Qb8 Qj3 Qamt Qab.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Import Qcak QY Qkw Qjf Qb8 QZ Qap QWz QaV QpV QQ QeV Qab QaCR Qb4C QN Qj3 Qajf Qaw Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.


Import Qcm5 QtS QRJ QanE QeV QjN Qafx.
Local Example refund_quiet_l:evm_free Yeu Yo2=true.
Proof. vm_compute;reflexivity. Qed.
 

Lemma Ykz7 {F}(s t o:state 64 F)ev rec rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yahm o s ev rec ->evaluate(YOy,s)=(Some(Exception evm_tag rv),t) ->Yahm o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YEM(Yt5 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t rv(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t rv(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))refund_quiet_l End)as(w & Cond & Push).
pose proof(YdQr s u o ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(YdQr u v o ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(YgPb v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(YgPd w t o ev rec _(YP _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.

Lemma Yf3f {F}(s t:state 64 F)ev rec err:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Y7 s ->child_arena s rec ->
Yaw s ev rec ->
evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->Yahm s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev & Cur & (empty & Empty) & _) & _).
destruct(Ybz9 s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yahm s u ev rec).
{ apply(YdQN s u s ev rec Fr Gap Gl);[|exact(conj(conj Sx(fun a _=>eq_refl))(fun i _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }

apply(YgQd s last t ev rec).
{ unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity. }
destruct Cases as[->| ->].
- exact(Ykz7 u last s ev rec err Mu Fr Gap Iu Branch).
- assert(Gu:Y7 u)by(unfold Y7,YaL in *;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in *;rewrite Gl;exact Ar).
split;[exact(YdDO u last s ev rec err Mu Fr Gap Gu Au(proj1 Iu)Branch)|].
intros i I;transitivity(Yj u rec i);[|exact(proj2 Iu i I)].
apply(proj2(YcDH u last rec err Mu Gu Au Branch));right.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QcOO.

Module QdN1.
Import Qcyl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbr Qa4m QaEf Q4k QCD QXH QatA Qbcd QbwE QT QU QaK Qap QaE Qgx QbK QaM QQ QbZ QjR Qbp Qab Qai QaH QoB QaaR QJ Qac Qag QkZ QiU Qaa QN QG Qay Qj3 QzG.
Import QbjW.
Import QbjX Qa0a.
Import QxF.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbDs Qa8A QbrL QaIP Qart Qb8 QbS Qad QeJ QbOO Qaj QZ QhE QqM.


Import BBCopy QaYT QY QT Qap QaE Qgx QbKd QbQ QQ QbYa QcaE QJ QbA QN Qj3 Qaw.

Import QpV QcON Qcm5 QaT5 QKJ Q5W Qaqy Qcc QCD Q4k QaG0 Qkv.


Import Qb0a QdaX QcOO Qkw Qbr Qbh Qgw Qia Qjp.

Lemma Ykn2 input ctxt s0 k lower(a:S)op ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
(op=244 \/op=250) ->mapped a ->Yab a ev ->Y7 a ->YdU a ->
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yn5 a ev rec ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->
Yb6U op h ev(Y8(memory h)ev 32)) ->
(forall h pre r,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->
evaluate(YdN(Yh(Yaz op)),h)=(r,pre) ->YaU r ->
rjbL h ev rec pre /\record_words a pre rec /\(r=None ->Yj pre ev 88=Yj a ev 88)) ->
YdUA a op ev rec lower.
Proof.
intros D start U P Site Kind M Buffer Arena Copy(Ev & Cur & Chain)Nest Log Help Prefix.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
split.
- intros h t v R Eq Run Time.
refine(YknY input ctxt s0 k lower a h t op ev rec tail root stack v D U P
(Yn _ _ _ _ _ _ Site R)Kind(path_mapped _ _ _ _ M R)Fr Gap _ _ _ _ Nest(Help h R Eq)_ Run Time).
+ change(YD(Yl h)ev);rewrite Eq;exact Ev.
+ change(Yab(Yl h)ev);rewrite Eq;exact Buffer.
+ change(Y7(Yl h));rewrite Eq;exact Arena.
+ change(YdU(Yl h));rewrite Eq;exact Copy.
+ intros pre Pre.
destruct(Prefix h pre None R Eq Pre Logic.I)as(((St & Obs) & _) & Words & Same).
refine(conj(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_))(conj St(conj _ Words))).
* apply(Yo4 a pre ev rec _ _ Chain(proj1(Ypi _ _ _ _ _ Nest))).
intros p I;rewrite(Obs p I);exact(f_equal(fun z=>memory z p)Eq).
* intros l Cell;apply Log;rewrite <-(Same eq_refl);exact Cell.
- intros h t err R Eq Run Time.
pose proof(path_mapped _ _ _ _ M R)as Mh.
set(f:=Yaz op)in *.
assert(Args:fst(Yj9(Yh f))=fst(Yj9(YnY op)))
by(unfold f;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f)))QCD.after_started))
by(unfold f;destruct Kind as[->| ->];reflexivity).

assert(Live:Yaw t ev rec /\record_words a t rec).
{ destruct(Yacn op _ h t err Kind Args Cut Mh Run)as[Early|(pre & en & mid & Pre & Data & Visit & Q & E & Exit)].
- destruct(Prefix h t _ R Eq Early eq_refl)as(((St & _) & _) & Words & _);exact(conj St Words).
- destruct(Prefix h pre _ R Eq Pre Logic.I)as(((St & _) & _ & Ga) & Words & _).
pose proof(Yei pre en ev rec(eq_sym Data)St)as Se.
assert(Ge:Y7 en).
{ unfold Y7,YaL in *;rewrite <-(f_equal snd Data:globals pre=globals en);exact Ga. }
pose proof Ge as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof Se as(_ & (base & cap & top & _ & _ & T & B & _) & _).
rewrite Sp in T;injection T as <-.
assert(Ar:child_arena en rec)by(exists fp,sp;auto).
destruct(Yf3f en mid ev rec err(path_mapped _ _ _ _ Mh Visit)Fr Gap Ge Ar Se E)
as((Active & _) & Keep).
change(Yaw(Yl t)ev rec /\record_words a(Yl t)rec).
rewrite Exit;split;[exact Active|].
intros i I;change(Yj mid rec i=Yj a rec i);rewrite(Keep i I).
unfold Yj;rewrite <-(f_equal fst Data:memory pre=memory en);exact(Words i I). }
destruct Live as(( (A & C & Empty & _) & _) & W).
refine(conj A(conj C(conj Empty _)));intros i I;apply W;lia.
Qed.
End QdN1.

Module QcOP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qcj QT Qb8 QaK Qap QbV Qgx QbQ Qaj Qask Qte QQ QjR Qab Qai QJ Qac Qa7l Qa3j Qaa QaG QN QG QKi Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QpV Qb56 QKJ Qbr QCD QbKd Qgw QY QZ Qafx QMG Qia QpG QkZ.

Import QdNX QdN0 QdN1 Qb0a QaT5 Q5W Qcc QbS BBCopy.
Lemma Ykn5 tail root stack input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
YdU a ->Yn5 a ev rec ->YaK a ev rec tail ->
nested_frames root stack((ev,rec)::tail) ->YEd a u ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Copy Log Chain Nest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
refine(Ye4i op a u ev rec lower _ Fa Ma Fr Gap _ Body Low).
- destruct Lop as[->| ->];cbn[List.In];tauto.
- exact(Ykn2 input ctxt s0 k lower a op ev rec tail root stack
D U P Site Lop Ma Pb Arena Copy Chain Nest Log
(Ykn3 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2)
(fun h pre r R F=>Ykn4 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h R F pre r)).
Qed.
End QcOP.

Module QdaY.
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

Import QN QJ QG QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak QaK Qac QaqF Qjf QaRo Qaw BBCopy QaE QmK QaUR QaH Qay Qdi QiT QcO Qy9 Qcc QbS Qb8 QbQ Qj9 QuX QaT5 Qai QeJ QvZ QiD QuH QlB QcOP Q5W Qkv.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate Yi guestAst.

Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Definition YkZo(start:St)cut:=forall head x y,
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->cut+1<=clock y ->YUh x ->~YpH head ->
YbL start x ->YaoE start head(cut+1+1) ->
forall pc u(b:word 8),let site:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz site ->
eval site Yan=Some(ValWord(w2w b)) ->
evaluate(Yz,site)=(None,u) ->Yl y=Yl u ->
YaaI(w2n b)=false ->Ypr(w2n b)=false ->
~YadP b ->w2n b<>64 ->Y7 site ->YdU site ->
(forall ev,YD site ev ->YJA(memory site)ev=true) ->List.In(w2n b)Yao1 ->~(160<=w2n b<=164) ->w2n b<>93 ->w2n b<>71 ->cut+1<=clock u ->~(w2n b=49 \/w2n b=63 \/w2n b=59) ->w2n b<>60 ->w2n b<>84 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer site b ->YqC(dec_clock x)y j ->List.In(w2n b)[240;241;242;245] ->
forall ev rec tail root stack,
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yaw x ev rec ->Yab x ev ->
(qbb site ev rec u \/YS7 start site site u ev rec tail cut) ->
YEd site u ev rec.

Theorem Ykj6 input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
YkZo start cut ->YatA start cut.
Proof.
intros D start U P Rest.
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result.
destruct(classic(w2n b=244 \/w2n b=250))as[Op|OtherOp].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _ ev rec tail root stack Chain Nest Ex Bf Result).
cbn[List.In]in Kind|-*;intuition. }
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(RM & Floor & _ & _ & AW & Core & _).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log _ msg fence first
(Yqp bs pl rows n bo arr tx log _ msg fence first site(dec_clock x)eq_refl AW)(proj1 X))as(_ & Links & W1 & W2).
pose proof RM as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yiw site _ _ _ _ _ _ _ _ _ _ _ _ RM Core)as Handles.
assert(Ba:Yab site ev)by(change(Yab(Yl site)ev);exact Bf).
exact(Ykn5 tail root stack input ctxt s0 k cut site u(w2n b)ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Call ltac:(lia)Op Fetch Fe Gap(proj1 X)Ba Arena RM(conj Floor(conj Order Handles))Links W1 W2 Copy
(YM9 site ev rec(proj1(proj1(proj2 X)))) (conj(proj1 Chain)(conj(proj1(proj2 Chain))(Yim x site ev rec _ eq_refl(proj2(proj2 Chain)))))Nest).
Qed.
End QdaY.

Module QdN2.
Import Qcw1 Qcw2.
Import Qgx.
Import Qcmd Ql0 QaEM Qet QvZ QwI Qbp QcO.
Import QccR Qb9 Qh5 Qmk.
Import QjY QeD QGm Qas Qcj QlJ Qfq QeJ QaK Qcc QbQ Qaj QaD Qk4 Qte QQ QbS Qab Qai QJ QgK QoQ QbUf QbZp QbKW Qmz QGU Qi0 QB7 Qiv Qw4 QeX QaR QN Qaq QdY QG Qad.
Import Qb5b.
Import Qau.
Import QbUh QaSB.
Import QaRR QaKL QaKG Qcf.
Import Qb5c Qu5 QdZ.
Import Qcn.
Import QaV Qan5 Qj9.
Import Qb5d Qb5e Qb5f QaCS QmO QnF QcU QaA QdI QbC QfR QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA QiD Qkh QJf QGw Qf3 QvN Q84 QeD Qb9 QfR QaBG QCE QahW Quw Qiw Qas QY QT QlJ QRi Qfq QeJ Qan QoU QaK Qap QaE QbQ Qaj QuH QGB QaD QhE Qsb QdN QQ QbZ Qab QlB Qai Qao QJ QeR Qac Qag QaMo QgK QbDU QP7 Qao3 QaEK QaBJ Qi0 QB7 Qiv QbAs Qw4 QbuM QbDV QbDW Qbxy Qbxz Qapf QeX Qaa QaG QaR QN Qa3 QG Qaz Qby QaO QcC.
Import Q2T QbDX.
Import Q9H QbD2 QaQL QbHN QbD3 QbHO QoQ Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbPT Qaw QoC QyJ.
Theorem YkDA op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yab s ev ->Ycx bs tx msg fence first s ev ->(op=241 \/op=242) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->
YrE s msg ->Yrv s bs tx msg fence first ->
Ybt s log ->Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->
Yf9 chosen s ->YeO dir(w2n arr+128)(w2n tx)chosen s ->
w2n YF<=w2n bs ->
Ygo start Yz s ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=Yh(Yaz op)in forall h z r,reached Yz s opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,z) ->Yaf r ->G h ->
forall pre,evaluate(Yey op,h)=(None,pre) ->Yau pre.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf9 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yd8 s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/YnT s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>YiP q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YcoU s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YWl bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(YC2 s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Yy5 start s lower M(Qau.Yad _ _ _ D)U Pair Site ltac:(lia))as Arena.
assert(Ah:Y7 h)by(change(Y7(Yl h));rewrite E;exact Arena).
pose proof(YeYZ tag input ctxt s0 k lower s t h z op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Fr Gap(proj1 X)Buf Ah Arena Incl Room
(pinned_frame tag s h bs pl rows n bo arr tx log buf msg fence first ws kb O ltac:(lia)ltac:(lia)E Pin)
(conj Gh(Ym8 _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2 Target
(fun b len H=>or_introl H))as Prefix.
intros pre Eval;destruct(Prefix pre None Eval Logic.I)as(_ & _ & ((_ & Links) & _) & _);exact Links.
Qed.
End QdN2.

Module QcOQ.
Import QaCR Qb4C.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbv Qxl QY QT Qn9 QU QZ Qap QaF QbV QTs QLv QFp Qbr QatO Qj9 Qsb QQ Qpp Qer Qab QJ Qag QVO Qj6 QN Qk5 Qam Qav.
Import Qao.
Import QxX Qbe Qd6 QeL Qqw Qis Qa3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import Qaj0 Qaqy.

Lemma Ye4q ev rec off i:
YG ev ->w2n rec+104<=w2n ev ->off<=96 ->i<=216 ->
(rec+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(_ & Roof & _)Gap Loc I E;apply(f_equal(@w2n 64))in E.
change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YkMN {F} off(x z o:state 64 F)ev rec r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaU r ->
Yj z rec off=Yj x rec off.
Proof.
intros Mx Fe Gap Loc((Sx & Ox) & Bx)Run Flow.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@YCz F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qav.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbI _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
unfold Yj;apply Keep;intros i In.
apply(Ye4q ev rec off i Fe Gap Loc);cbn in In;intuition lia.
Qed.

Lemma Yh0k {F} off(s t o:state 64 F)ev rec stmt r bound:
Yj7 YJt bound stmt=true ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec s ->
(forall site f args,bound f=true ->Yaz6 f=false ->YJ site f args ->
Yha stmt s(YYl rec off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->YaU r ->YYl rec off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x /\Yj x rec off=Yj s rec off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _(H & Slot);split;[exact(YoF o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yx z=Yx x ->Q x ->Q z)
by(intros x z E(H & Slot);split;[exact(YoF o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YDL bound f=true ->YJ site f args ->
Yha stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply YsG;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(Yaz6 f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix & Slot)Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
unfold Yaz6 in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+ split;[exact(YTY _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
exact(proj2(YahD _ s ev rec(rec+n2w off)%w _ M Fe Gap
(or_introl(ex_intro _ off(conj Loc eq_refl)))site f args Stack Here
x p ls rt r0 z At(conj(proj1(proj1 Ix))Slot)Enter Body Fl)).
+ apply bool_decide_spec in Credit;subst f.
split;[exact(Yau6 _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YamB Look)as ->.
rewrite <-Slot;unfold Yj.
apply(YF7(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(Ye4q ev rec off i Fe Gap Loc);cbn in I;intuition lia.
}
refine(Yawx stmt s Q Same(fun p=>YJt p || arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(Ydf _(YbP 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix & Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YJt in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply Ya8C in Rc;subst q.
exact(conj(Ybj2 x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YkMN off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+ destruct q;try discriminate Sp.
split;[exact(Ybly x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite <-Slot;unfold Yj.

pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_ =>
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body)));apply(Ye4q ev rec off i Fe Gap Loc);cbn in In;intuition lia.
Qed.

Lemma Ygcx {F} off(s t o:state 64 F)ev rec stmt r:
(stmt=Yyd \/stmt=YAF) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec s ->
evaluate(stmt,s)=(r,t) ->YaU r ->Yj t rec off=Yj s rec off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yj7 YJt Yaz6 stmt=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(Yh0k off s t o ev rec stmt r Yaz6 Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.
End QcOQ.

Module Qcm6.
Import QaM.
Import QaCR.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QaB QyJ Q8v QayA Qci Qxq QjN QY QT Qkw QU Qb8 Qap Qgx QCD QaV QBF QLv QFp QQu Qbr QatO Qj9 QpV QaM QQ QeV Qbp Qab QaCq QJ Qac Qag Qaj0 QVO QbuH QN Qk5 QRJ QcE.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Import QcOQ QaT5 Qcm5 QcOO Qaqy QbGO QaYT.

Definition retained(e t:S)rec:=forall i,i=72 \/ i=80 ->Yj t rec i=Yj e rec i.

Lemma Yj4x(e t:S)ev rec op r:
(op=241 \/op=242) ->mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall pre rr,evaluate(Yey op,e)=(rr,pre) ->YaU rr ->
rjbL e ev rec pre /\retained e pre rec) ->
paid_ready e(Yaz op) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
(forall en mid,reached(Yh(Yaz op))e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->Yzd en ->
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(Yey op,e)=(None,pre) ->
caller_path YbU tgt v(Yh(Yaz op))e ->
Yx pre=Yx v ->Yx en=Yx v ->YDt v en ->
(Ya67 v ev ->Y8o en ev) ->(exists rv,r=Some(panSem.Return rv)) ->YEd en mid ev rec) ->
YEd e t ev rec /\
(forall err,r=Some(Exception evm_tag err) ->Yaw t ev rec).
Proof.
intros Op M Fe Gap Prefix Ready Run Fl Success.
assert(Local:Yaw t ev rec ->retained e t rec ->
YEd e t ev rec /\ (forall err,r=Some(Exception evm_tag err) ->Yaw t ev rec)).
{ intros St W;split;[split;[exact W|intros Bad;exfalso;exact(Bad(proj1(proj1 St)))]|auto]. }
set(p:=Yh(Yaz op))in *.
assert(Cut:exists tgt reject pay,prefix_target YbU nil p=Some tgt /\
tgt=Seq(If YyF reject pay)QCD.after_started /\
QcE.falls_through(If YyF reject pay)=true /\
(reject=Yyd \/reject=YAF) /\(pay=cc_pay \/pay=Yum)).
{ unfold p;destruct Op as[->| ->].
- exists YQb,YAF,Yum;destruct call_cut as(C & Sh & Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YQc,Yyd,cc_pay;destruct cc_cut as(C & Sh & Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt & reject & pay & Cut0 & Sh & FT & Kr & Kp).
assert(PathCase:evaluate(Yey op,e)=(r,t) \/
exists u last,caller_path YbU tgt u p e /\reached p e tgt u /\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(YgP _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YCt _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaU r)by(destruct r;exact Fl ||contradiction).
destruct PathCase as[Early|(u & last & Path & Site & Bind)];[destruct(Prefix t r Early Flow)as((B & _) & Pointer);exact(Local(proj1 B)Pointer)|].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre & Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:retained e u rec).
{ intros i I;unfold Yj;rewrite <-(f_equal fst Data:memory pre=memory u);exact(Slot i I). }
assert(Done:Yaw last ev rec ->retained u last rec ->
YEd e t ev rec /\ (forall err,r=Some(Exception evm_tag err) ->Yaw t ev rec)).
{ intros St W;apply Local;[exact(Yei last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)St)|].
intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last);exact(eq_trans(W i I)(K i I)). }
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If YyF reject pay,u)=(None,m) /\
evaluate(QCD.after_started,m)=(r,last)) \/
exists err,evaluate(If YyF reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaB _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_ & Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m & IfRun & TailRun)|(err & IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:Yaw m ev rec ->retained u m rec ->
YEd e t ev rec /\ (forall err,r=Some(Exception evm_tag err) ->Yaw t ev rec)).
{ intros St Same;apply Done.
- exact(proj1(YLp m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)).
- intros i I;assert(Small:i<=96)by lia;transitivity(Yj m rec i);[|exact(Same i I)].
exact(Yb98 _ m last ev rec 1 _ started_tail_checked Mm Fe Gap St TailRun Flow
(rec+n2w i)%w(or_introl(ex_intro _ i(conj Small eq_refl)))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+ pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
apply Tail.
2:{ intros i I;exact(Ygcx i u m e ev rec _ None Kr Mu Fe Gap ltac:(lia)Q IfRun Logic.I). }
destruct Kr as[->| ->].
* exact(proj1(proj1(YchM u m e ev rec Mu Fe Gap Q IfRun))).
* exact(proj1(proj1(Ychp u m e ev rec Mu Fe Gap Q IfRun))).
+ destruct(YgAF pay _ _ _ _ ev Kp(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm & Addresses & Fits).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
* assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y0r m last _ Hs TailRun)as(v & ->).
split;[|intros err Bad;discriminate Bad].
change(YEd e(Yl t)ev rec).
rewrite Exit,(QCD.started_skip m last v Hs TailRun).
change(YEd e(Yl m)ev rec);rewrite SFm.
pose proof(Success en mid Inner Ien
(Y1b _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data))
Call pre u tgt Exec Path Data MGen Addresses Fits(ex_intro _ v eq_refl))as Pub.
split;[|exact(proj2 Pub)].
intros i I;transitivity(Yj en rec i);[apply(proj1 Pub);exact I|].
unfold Yj;rewrite(f_equal fst MGen:memory en=memory u);exact(K i I).
* destruct(YgRE en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_ & (St & _) & Words).
apply Tail;[exact(Yei mid m ev rec(f_equal(@Yx HostMemory.HostMemory)SFm)St)|].
intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),<-(f_equal fst MGen:memory en=memory u);apply Words;lia.
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+ apply Done.
2:{ intros i I;exact(Ygcx i u last e ev rec _ _ Kr Mu Fe Gap ltac:(lia) (conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl). }
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
* exact(proj1(proj1(Ydmi u last e ev rec err Mu Fe Gap Q IfThrow))).
* exact(proj1(proj1(YdlC u last e ev rec err Mu Fe Gap Q IfThrow))).
+ assert(H:exists en mid,reached p e(Yh guestFn_generic_call)en /\Yx en=Yx u /\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl last=Yl mid).
{ destruct Kp as[->| ->];[exact(YbDP _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YboE _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en & mid & Inner & MGen & Throw & SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
destruct Ien as((Sen & _) & _ & Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le & _)).
destruct(proj1(proj2 Sen))as(stkbase & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(Yf3f en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)as((St & _) & Words).
apply Done;[exact(Yei mid last ev rec(f_equal(@Yx HostMemory.HostMemory)SF)St)|].
intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),<-(f_equal fst MGen:memory en=memory u);apply Words;lia.
Qed.
End Qcm6.

Module QdN3.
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
Import alignment.
Import SourceSemantics Parameters.
Import QaVm QcaA QbjP QY Qkw Qa2 Qb8 QcK QcW QZ QbF Qap QaE QR8 QsY QQ QiP QgB QoL Qab Qbq QoB QkT QJ Qac Qag QiX Qj4 Qaa QN QG Qj3 QPe Qaw.
Import QbjW QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaG0 QaVl Q5W QaYT QbrL QaIQ QKJ QaT5 Qcc QbS.

Import Qb38 QakG Qax5 Qai QayA.

Lemma Yj4d input ctxt s0 k lower(s t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yzd s ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yn5 s ev rec ->Y8o s ev ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YEd s t ev rec.
Proof.
intros D R M Arena Fr Gap St Rows U P Time Chain N Log Fits Run.
pose proof(Ybw2 s s t ev rec tail root stack M Arena eq_refl Fr Gap St Chain N Log Rows Run)as Entry.
destruct(YeWS input ctxt s0 k lower s t ev rec tail root stack D U P Time Run R Fr Gap Log Entry)
as(child & cr & msg & (_ & Cur & _) & _ & (_ & Words & _) & _ & _ & _ & _ & Out).
split.
- intros i I;apply Words;lia.
- intros _ fresh Lookup;split.
+ rewrite Cur in Lookup;injection Lookup as <-;exact(Out Fits).
+ exact(proj1(YdK0 input ctxt s0 k lower s t ev rec D R M Arena Fr Gap St Rows U P Time Run)fresh Lookup).
Qed.
End QdN3.

Module QcOR.
Import Qcyl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbr Qa4m QaEf Q4k QCD QXH QatA Qbcd QbwE QT QU QaK Qap QaE Qgx QbK QaM QQ QbZ QjR Qbp Qab Qai QaH QoB QaaR QJ Qac Qag QkZ QiU Qaa QN QG Qay Qj3 QzG.
Import QbjW.
Import QbjX Qa0a.
Import QxF.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbDs Qa8A QbrL QaIP Qart Qb8 QbS Qad QeJ QbOO Qaj QZ QhE QqM.


Import BBCopy QaYT QY QT Qap QaE Qgx QbKd QbQ QQ QbYa QcaE QJ QbA QN Qj3 Qaw.

Import QpV QcON Qcm5 QaT5 QKJ Q5W Qaqy Qcc QCD Q4k QaG0 Qkv.


Import Qb0a QdaX QcOO Qkw Qbr Qbh Qgw Qia Qjp.

Import Qcm6 QdN3 QXH QaCq QaV QyJ QbGO QaM QLv Qxq QeV.
Lemma Yj4w input ctxt s0 k lower(a:S)op ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
(op=241 \/op=242) ->mapped a ->Yab a ev ->Y7 a ->YdU a ->
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yn5 a ev rec ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->forall final res,evaluate(Yh(Yaz op),h)=(res,final) ->Yaf res ->QaCq.paid_ready h(Yaz op)) ->
(forall h t rv,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return rv),t) ->
forall v tgt,caller_path YbU tgt v(Yh(Yaz op))h ->Ya67 v ev) ->
(forall h pre r,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->
evaluate(Yey op,h)=(r,pre) ->YaU r ->
rjbL h ev rec pre /\record_words a pre rec /\(r=None ->Yj pre ev 88=Yj a ev 88)) ->
YdUA a op ev rec lower.
Proof.
intros D start U P Site Kind M Buffer Arena Copy(Ev & Cur & Chain)Nest Log Ready Fit Prefix.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Body:forall h t r,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(r,t) ->Yaf r ->
lower<=clock t ->YEd a t ev rec /\
(forall err,r=Some(Exception evm_tag err) ->Yaw t ev rec)).
{ intros h t r R Eq Run Fl Time.
pose proof(path_mapped _ _ _ _ M R)as Mh.
assert(Step:YEd h t ev rec /\
(forall err,r=Some(Exception evm_tag err) ->Yaw t ev rec)).
{ refine(Yj4x h t ev rec op r Kind Mh Fr Gap _(Ready h R Eq t r Run Fl)Run Fl _).
- intros pre rr E L;destruct(Prefix h pre rr R Eq E L)as(I & W & _).
split;[exact I|];intros i J;transitivity(Yj a rec i);[apply W;lia|].
exact(eq_sym(f_equal(fun z=>Yj z rec i)Eq)).
- intros en mid Inner((St & Obs) & _ & Ga)Rows E pre v tgt Exec Path Data Same Addr Output(rv & ->).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ R Inner))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Inner Run E)as Le.
refine(Yj4d input ctxt s0 k lower en mid ev rec tail root stack D Hit
(path_mapped _ _ _ _ Mh Inner)Ga Fr Gap St Rows U P ltac:(lia)_ Nest _
(Output(Fit h t rv R Eq Run v tgt Path))E).
+ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yo4 a en ev rec _ _ Chain(proj1(Ypi _ _ _ _ _ Nest))).
intros p I;rewrite(Obs p I);exact(f_equal(fun z=>memory z p)Eq).
+ intros l Cell;apply Log.
rewrite <-(proj2(proj2(Prefix h pre None R Eq Exec Logic.I))eq_refl).
unfold Yj;rewrite(f_equal fst Data:memory pre=memory v),<-(f_equal fst Same:memory en=memory v);exact Cell. }
split;[|exact(proj2 Step)].
split;[|exact(proj2(proj1 Step))].
intros i I;rewrite(proj1(proj1 Step)i I);exact(f_equal(fun z=>Yj z rec i)Eq). }
split.
- intros h t rv R Eq Run Time;exact(proj1(Body h t _ R Eq Run Logic.I Time)).
- intros h t err R Eq Run Time;destruct(Body h t _ R Eq Run eq_refl Time)as((W & _) & K).
destruct(K err eq_refl)as((A & C & Empty & _) & _);exact(conj A(conj C(conj Empty W))).
Qed.
End QcOR.

Module QdaZ.
Import QaV.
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
Import HostMemory.
Import QyJ Qaw8 QeD Qkg Qcj QY QT Qb8 QeJ QaK QaWi QaE Qgx QbQ Qaj Qbr Qte QQ QbZ QbS Qbp Qab QaCq Qai QJ Qac Qamy Qbl4 Qbl5 Qbl6 QbeZ QaW9 Qxi QadX Qbbe QUe QeX Qaa QaG QN QdY QG Qjh Qaw.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Import QcOR Qb0a QaT5 QbK4 QcC QbKb QcaC Q5W QKJ Qcc BBCopy QyJ QpV QbKd QaE Qbu QaMl.
Lemma Yj4z input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
YaK a ev rec tail ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
eval a Yan=Some(ValWord(n2w op)) ->YdU a ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->
YdWc op h ev /\
(forall z,evaluate(before_mark Yqw(Yh(Yaz op)),h)=(None,z) ->
YD z ev /\Yj z ev 32=Yj h ev 32) /\
(forall pre rr,evaluate(Yey op,h)=(rr,pre) ->YaU rr ->
rjbL h ev rec pre /\record_words a pre rec /\
(rr=None ->Yj pre ev 88=Yj a ev 88) /\
(rr=None ->forall final res,evaluate(Yh(Yaz op),h)=(res,final) ->Yaf res ->Yau pre))) ->
YEd a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached Yz a(Yh(Yaz op))e ->
Yl e=Yl a ->forall final res,evaluate(Yh(Yaz op),e)=(res,final) ->Yaf res ->QaCq.paid_ready e(Yaz op)).
{ intros e Rl Fe final res RunEnd FlowEnd pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YD e ev)by(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Prefixes e Rl Fe)as(_ & _ & Pre).
destruct(Pre pre None Prefix Logic.I)as(_ & _ & _ & LinksPre).
destruct(YeY7 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix(LinksPre eq_refl final res RunEnd FlowEnd))as(Tables & Journal & Key).
exact(YWw e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
refine(Ye4i op a u ev rec lower _ Fetch M Fr Gap _ Body Low).
- destruct Op as[->| ->];cbn[List.In];tauto.
- refine(Yj4w input ctxt s0 k lower a op ev rec tail root stack D U P Site Op M Pb Arena Copy Chain Nest
(YM9 a ev rec(proj1(proj1(proj2 X))))Ready _ _).
+ intros h t rv R H Run v tgt Path.
destruct(Prefixes h R H)as(Sender & Watch & _).
pose proof(path_mapped _ _ _ _ M R)as Mh.
refine(YePA op h t v ev rv tgt Op Mh Fr _ _ _ _ Run Watch Path _).
* change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Ex)).
* change(Yab(Yl h)ev);rewrite H;exact Pb.
* change(Y7(Yl h));rewrite H;exact Arena.
* change(YdU(Yl h));rewrite H;exact Copy.
* intros next;exact(YeE2 op h next v ev rec tgt Op(proj1 Mh)Fr Gap Sender).
+ intros h pre r R H E Fl.
destruct(proj2(proj2(Prefixes h R H))pre r E Fl)as(I & W & K & _).
exact(conj I(conj W K)).
Qed.
End QdaZ.

Module Qda0.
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
Import Parameters.
Import SourceSemantics.

Import QN Qbp QpV QKJ QY Qag Qap QZ QbV Qbr QaF QJ QG QT QQ QjR Qao Qbv QkZ Qxl Qp1 Qer Qab Qd6 Qaqy QKD Qk5 Qbe QxX QHj Qam Qnv QcK QbA QeV Qj6 Qh1 Qkb QhS Qom Qxp QjM.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qb4C.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QyJ Qxq Qxl QY QT QZ Qap QbV Qgx QTs QFp Qbr Qp1 QatO QWa QpV QxX QQ QjR Qer Qab Q3J Qao QJ Qbv QaCR QN QG Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Import Qcwk Qb56 QaX8 QyJ Qxq QcOQ.

Import QR9 Qbu.

Lemma YkY4(stmt:prog 64) (start e y o:state 64 HostMemory.HostMemory)op ev rec r:
(op=241 \/op=242) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh(Yaz op))e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YJ site f args ->
Y4O(Yey op)e o ev rec site f args) ->
(stmt=Yey op \/stmt=before_mark sender_site(Yey op)) ->
YatB o ev rec e ->evaluate(stmt,e)=(r,y) ->YaU r ->
YatB o ev rec y.
Proof.
intros Op Cs Root M Fe Gap Writers Choice Ie Run Flow.
assert(Check:Yj7 YqI(effect_function(YdKN op)5)stmt=true).
{ destruct Choice as[->| ->];destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked|vm_compute;reflexivity|vm_compute;reflexivity]. }
assert(Lift:forall site f args x,reached stmt e site x ->YJ site f args ->
exists site',reached(Yey op)e site' x /\YJ site' f args).
{ intros site f args x At Here;destruct Choice as[->| ->];[exists site;auto|].
exact(YgN sender_site _ _ _ _ _ _ _ _(reached_root _ _)At Here). }
set(Q:=YatB o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(setup_data o x z ev rec E)).
assert(Wr:forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YJ site f args ->
YcC stmt e Q site f args).
{ intros site f args W Ne H x p ls rt r0 z At Ix Enter Body Fl.
destruct(Lift site f args x At H)as(node & Full & Here).
destruct(Writers node f args W Ne Here x p ls rt r0 z Full(proj1 Ix)Enter Body Fl)as(Post & Keep).
refine(YbPY x z o ev rec Fe Gap Ix Post _).
intros q Low _ _ _;exact(Keep q Low). }
refine(Yzp _ e Q T _(Yoq _ _ Q T(YdKN op)_ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here.
destruct(Yx1 f)eqn:Base.
2:{ pose proof Base as FalseBase.

assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/
op=241 /\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YRE f=true)in B || change(cc_bnd f=true)in B;
unfold YRE,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;
repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
+
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here).

+
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here).


+ exact(Wr site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
+ exact(Wr site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
+ intros x p ls rt r0 z At Ix Enter Body Fl.
refine(YbPY x z o ev rec Fe Gap Ix
(Ybcs _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)_).
intros addr Low _ _ Case.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
apply(YF7(set_locals ls(dec_clock x))z ev _ YabE r0(proj1 Mx)
(proj1(proj1(proj1(proj1(proj1 Ix)))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;apply(f_equal(@w2n 64))in E.
destruct Fe as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct Case as[Lo| ->];rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);cbn in I;intuition lia. }
clear B;rename Base into B.
intros x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live & Words & Log).
pose proof Live as((Sx & Ox) & Bf & Ba).
assert(Step:YcE f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|];split.
- intros i I;exact(proj2(YahD _ e ev rec(rec+n2w i)%w _ M Fe Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Test Here x p ls rt r0 z At(conj Sx(Words i I))Enter Body Fl)).
- destruct(Yayv x ev rec 88 Fe Gap Sx eq_refl)as(K & _ & _ & _ & _ & Apart & _).
exact(proj2(proj2(YBk _ e ev rec(ev+n2w 88)%w _ M Fe Gap K site f args Test Here
x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
pose proof(proj1(proj1 Sx))as Ev.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Writer].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(YbPY x z o ev rec Fe Gap Ix _ _).
2:{ intros a _ _ _[A| ->];apply Mem;left;[lia|rewrite Yq by lia;lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Wr site f args(or_introl Writer)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Lift site _ args x At Here)as(node & Full & Hr).
destruct(YgN YbU _ _ _ _ _ _ _ _ Root Full Hr)as(site' & Root' & Here').
refine(YbPY x z o ev rec Fe Gap Ix(YEE start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Live Enter Body Fl)_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root'|];destruct site';cbn[YJ]in Here';try contradiction;destruct Here' as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
intros a A B1 B2 _;exact(Hz a A B1 B2).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(setup_store x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End Qda0.

Module QdN4.
Import QaV.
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
Import HostMemory.
Import QyJ Qaw8 QeD Qkg Qcj QY QT Qb8 QeJ QaK QaWi QaE Qgx QbQ Qaj Qbr Qte QQ QbZ QbS Qbp Qab QaCq Qai QJ Qac Qamy Qbl4 Qbl5 Qbl6 QbeZ QaW9 Qxi QadX Qbbe QUe QeX Qaa QaG QN QdY QG Qjh Qaw.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Import QcOR Qb0a QaT5 QbK4 QcC QbKb QcaC Q5W QKJ Qcc BBCopy QyJ QpV QbKd QaE Qbu QaMl.
Import QR9 Qkg Qci QZ QdaZ Q9Z Qda0 Qb56.
Lemma Yj4v input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
YaK a ev rec tail ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
eval a Yan=Some(ValWord(n2w op)) ->YdU a ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->
(forall z,evaluate(before_mark Yqw(Yh(Yaz op)),h)=(None,z) ->
YD z ev /\Yj z ev 32=Yj h ev 32) /\
(forall pre,evaluate(Yey op,h)=(None,pre) ->forall final res,evaluate(Yh(Yaz op),h)=(res,final) ->Yaf res ->Yau pre)) ->
YEd a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
refine(Yj4z input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l
D U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy _).
intros h Hit Eq;destruct(Prefixes h Hit Eq)as(Watch & Reg).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Inv:forall q pre r,(q=Yey op \/q=before_mark sender_site(Yey op)) ->
evaluate(q,h)=(r,pre) ->YaU r ->YatB h ev rec pre).
{ intros q pre r Choice Run Flow.
refine(YkY4 q start h pre h op ev rec r Op(proj1 M0) (Yn _ _ _ _ _ _ Site Hit)Mh Fr Gap _ Choice _ Run Flow).
2:{ change(YatB(Yl h)ev rec(Yl h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))(conj(fun i _=>eq_refl)eq_refl)). }
intros site f args W Ne Here.
exact(YagZ h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne Here). }
refine(conj _(conj Watch _)).
- intros site x args p ls rt val z Path Mark Here Enter Body'.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfW _ _ _ _ _ Path)as(y & Exec & EqY).
pose proof(proj1(Inv _ y None(or_intror eq_refl)Exec Logic.I))as Iy.
pose proof(rjbL_data h y x ev rec(eq_sym EqY)Iy)as Ix.
destruct(YagZ h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "get_account")args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ(or_intror(or_introl eq_refl))
ltac:(discriminate)Here x p ls rt _ z At Ix Enter Body' Logic.I)as(_ & K).
unfold Yj;apply K;destruct Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros pre r Run Flow.
destruct(Inv _ pre r(or_introl eq_refl)Run Flow)as(L & Words & Slot);refine(conj L(conj _(conj _ _))).
+ intros i I;rewrite(Words i I);exact(f_equal(fun x=>Yj x rec i)Eq).
+ intros _;rewrite Slot;exact(f_equal(fun x=>Yj x ev 88)Eq).
+ intros ->;exact(Reg pre Run).
Qed.
End QdN4.

Module QdN5.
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
Import Parameters.
Import SourceSemantics.

Import QN Qbp QpV QKJ QY Qag Qap QZ QbV Qbr QaF QJ QG QT QQ QjR Qao Qbv QkZ Qxl Qp1 Qer Qab Qd6 Qaqy QKD Qk5 Qbe QxX QHj Qam Qnv QcK QbA QeV Qj6 Qh1 Qkb QhS Qom Qxp QjM.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qb4C.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QyJ Qxq Qxl QY QT QZ Qap QbV Qgx QTs QFp Qbr Qp1 QatO QWa QpV QxX QQ QjR Qer Qab Q3J Qao QJ Qbv QaCR QN QG Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Import Qcwk Qb56 QaX8 QyJ Qxq QcOQ.

Import QR9 Qbu.

Import QcOM QaMl.

Definition Yf2C op f:=YdKN op f && negb(bool_decide(f=strlit "extend_memory")).
Theorem Yjsh(start e y o:S)op ev rec r:
(op=241 \/op=242) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh(Yaz op))e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(Yey op)e(Yaww o ev rec)site f args) ->
Yaww o ev rec e ->evaluate(before_mark Yqw(Yey op),e)=(r,y) ->YaU r ->
Yaww o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=Yaww o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(YghT o x z ev rec E)).
assert(Check:Yj7 YqI(effect_function(Yf2C op)5)(before_mark Yqw(Yey op))=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(Yzp _ e Q T _(Yoq _ _ Q T(Yf2C op)_ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live & Log).
pose proof Live as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcE f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(K:Yls ev rec(ev+n2w 32)%w).
{ split;[right;rewrite Off by lia;lia|].
intros i I Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Apart:Ytw x ev(ev+n2w 32)%w).
{ pose proof Sx as((_ & _ & _ & base & sp & cap & fp & top & Lb & _ & Lc & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite Lb in Hb;injection Hb as <-;rewrite Lc in Hc;injection Hc as <-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YBk _ e ev rec(ev+n2w 32)%w _ M Fe Gap K site f args Test Here
x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
apply Bool.andb_true_iff in B as(B & Ne);apply Bool.negb_true_iff in Ne.
assert(Diff:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
destruct(Yx1 f)eqn:Base.
2:{ assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/
op=241 /\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ clear -Kind B Base;destruct Kind as[->| ->];change(YRE f=true)in B || change(cc_bnd f=true)in B;
unfold YRE,cc_bnd in B;rewrite Base in B;repeat rewrite Bool.orb_true_iff in B;
repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
- exact(reader_invocation _ e Q(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
- exact(reader_invocation _ e Q(strlit "u256_lt")ltac:(vm_compute;reflexivity)T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
- destruct(YgN Yqw _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' & R & H).
exact(Writers site' _ args(or_intror(or_introl eq_refl))Diff H x p ls rt r0 z R Ix Enter Body Fl).
- destruct(YgN Yqw _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' & R & H).
exact(Writers site' _ args(or_intror(or_intror(conj Op1 eq_refl)))Diff H x p ls rt r0 z R Ix Enter Body Fl).
- split;[exact(Ybcs _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Live Enter Body Fl)|].
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
transitivity(Yj x ev 32);[|exact Log].
unfold Yj.
apply(YF7(set_locals ls(dec_clock x))z ev _ YabE r0(proj1 Mx)
Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;apply(f_equal(@w2n 64))in E.
destruct Fe as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);cbn in I;intuition lia. }
clear B;rename Base into B.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
split.
2:{ transitivity(Yj x ev 32);[apply Mem;left;rewrite Yq by lia;lia|exact Log]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(YgN Yqw _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' & R & H).
exact(Writers site' f args(or_introl Wr)Diff H x p ls rt r0 z R Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YghU x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End QdN5.

Module QdN6.
Import QaV.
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
Import HostMemory.
Import QyJ Qaw8 QeD Qkg Qcj QY QT Qb8 QeJ QaK QaWi QaE Qgx QbQ Qaj Qbr Qte QQ QbZ QbS Qbp Qab QaCq Qai QJ Qac Qamy Qbl4 Qbl5 Qbl6 QbeZ QaW9 Qxi QadX Qbbe QUe QeX Qaa QaG QN QdY QG Qjh Qaw.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Import QcOR Qb0a QaT5 QbK4 QcC QbKb QcaC Q5W QKJ Qcc BBCopy QyJ QpV QbKd QaE Qbu QaMl.
Import QR9 Qkg Qci QZ QdaZ Q9Z Qda0 Qb56.
Import QdN4 QdN5 QcOM QcHw.
Lemma Yj4y input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
YaK a ev rec tail ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
eval a Yan=Some(ValWord(n2w op)) ->YdU a ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->
(forall pre,evaluate(Yey op,h)=(None,pre) ->forall final res,evaluate(Yh(Yaz op),h)=(res,final) ->Yaf res ->Yau pre)) ->
YEd a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
refine(Yj4v input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l
D U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy _).
intros h Hit Eq;split;[|exact(Prefixes h Hit Eq)].
intros z Run.
assert(Cut:before_mark Yqw(Yey op)=before_mark Yqw(Yh(Yaz op)))
by(apply YePy;destruct Op as[->| ->];vm_compute;reflexivity).
rewrite <-Cut in Run.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Inv:Yaww h ev rec z).
{ refine(Yjsh start h z h op ev rec None Op(proj1 M0) (Yn _ _ _ _ _ _ Site Hit)Mh Fr Gap _ _ Run Logic.I).
2:{ change(Yaww(Yl h)ev rec(Yl h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))eq_refl). }
intros site f args W Ne Here x p ls rt rv y At(I & Len)Enter Eval Good.
destruct(YagZ h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne Here
x p ls rt rv y At I Enter Eval Good)as(Post & Keep).
split;[exact Post|];transitivity(Yj x ev 32);[|exact Len].
unfold Yj;apply Keep;destruct Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Inv as(((St & _) & _) & Len);exact(conj(proj1(proj1 St))Len).
Qed.
End QdN6.

Module Qda1.
Import Qcw1 Qcw2.
Import Qgx.
Import Qcmd Ql0 QaEM Qet QvZ QwI Qbp QcO.
Import QccR Qb9 Qh5 Qmk.
Import QjY QeD QGm Qas Qcj QlJ Qfq QeJ QaK Qcc QbQ Qaj QaD Qk4 Qte QQ QbS Qab Qai QJ QgK QoQ QbUf QbZp QbKW Qmz QGU Qi0 QB7 Qiv Qw4 QeX QaR QN Qaq QdY QG Qad.
Import Qb5b.
Import Qau.
Import QbUh QaSB.
Import QaRR QaKL QaKG Qcf.
Import Qb5c Qu5 QdZ.
Import Qcn.
Import QaV Qan5 Qj9.
Import Qb5d Qb5e Qb5f QaCS QmO QnF QcU QaA QdI QbC QfR QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA QiD Qkh QJf QGw Qf3 QvN Q84 QeD Qb9 QfR QaBG QCE QahW Quw Qiw Qas QY QT QlJ QRi Qfq QeJ Qan QoU QaK Qap QaE QbQ Qaj QuH QGB QaD QhE Qsb QdN QQ QbZ Qab QlB Qai Qao QJ QeR Qac Qag QaMo QgK QbDU QP7 Qao3 QaEK QaBJ Qi0 QB7 Qiv QbAs Qw4 QbuM QbDV QbDW Qbxy Qbxz Qapf QeX Qaa QaG QaR QN Qa3 QG Qaz Qby QaO QcC.
Import Q2T QbDX.
Import Q9H QbD2 QaQL QbHN QbD3 QbHO QoQ Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbPT QoC QyJ.
Import QdN2 QdN6 QaT5 BBCopy Qaw.
Theorem Yj4m op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yab s ev ->Ycx bs tx msg fence first s ev ->(op=241 \/op=242) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->
YrE s msg ->Yrv s bs tx msg fence first ->
Ybt s log ->Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
(forall p len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
YbH bs tx log bo arr floor ->
Yf9 chosen s ->YeO dir(w2n arr+128)(w2n tx)chosen s ->
w2n YF<=w2n bs ->
Ygo start Yz s ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
G s ->YdU s ->YEd s t ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal Lay
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl Reg Copy.
destruct(proj2 L)as((fl & Rows) & Child).
destruct(YC2 s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yy5 start s lower M(Qau.Yad _ _ _ D)U Pair Site ltac:(lia))as Arena.
refine(Yj4y input ctxt s0 k lower s t op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l
D U Pair Site Run Time Kind Nest X Arena Lay Child W1 W2 Buf(proj1 L)Target Chain(proj1 Journal)Fetch Copy _).
intros h At E pre Exec z r Body Flow.
exact(YkDA op input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet stop owns chosen
D Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal Lay
Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow
(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s h E Reg)pre Exec).
Qed.
End Qda1.

Module QdN7.
Import Qcw8 QaEk.
Import Qk4 QaIX QqV QpW.
Import QccS.
Import QbZw.
Import QccT Qgx.
Import QccU QV4 Qkv Quj.
Import QccV.
Import Qi0 Qb5g QoQ.
Import QvG QccW Qot QeD Qdp.
Import QccZ QbQ.
Import Qht Qa6.
Import QaV.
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
Import HostMemory.
Import QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB QcO Qsl Qcf QJ Qac Qag QaOO Qgp Qajx QnF QjU QiS Qmz QcU Qic QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import QwJ Qcc0 Qu5 QjY QdZ Qan Qeg.
Import QmO.
Import QwG QbUi QcL Qau Qai.
Import QbC Qaa.
Import QaLx Qmk Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QlJ QuH QGB QbPU QwE QaLx QEK QA1 QG Qap Qaz QaD Qac Qc5.
Import SourceSemantics.

Import Qcw7 QiD Qfq Qb9 Qcc Qb8 QrF Qaa7 QaBb QayE QbnY QaJm QaJo QaJn Qsq Qig Qah Qmz Q2T Qs3 QtY Qkh QuO QjA QeX QeJ Qax2 QbS QoQ QatZ QblX.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qda1 QaT5 QaKo BBCopy QcC QbZw QaCS QA1 QgD.
Theorem funds_entry input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall p len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
QbE.driver_prefix head pre ->Yal Yap pre=true ->lower+1<=clock pre ->
Yl a=Yl pre ->
(w2n op=241 \/w2n op=242) ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
forall G:S->Prop,ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->
G pre ->Ybr pre bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YdU a ->forall ev0 rec0,Yaw pre ev0 rec0 ->YEd a b ev0 rec0.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Base Room Prefix On Cut Eq Paid Fetch E Time G
(Heads & Storage & Query & sel & ReadSel & Clear & Pick)Pre Reg Copy ev0 rec0 Ex0.
pose proof Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & Order0) & (Targets & _) & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables & Sponge & Bl & End & Warm & Core & Caller & Jname & Jcap).
pose proof Warm as(e & r & aa & ak & _ & _ & _ & Links).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yir start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yk0 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1 Reg)as Rt.
assert(Target:Yl5 bs tx msg fence first pre ev).
{ destruct(classic(Ysu pre ev rec tail))as[Saved|Fresh].
- exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head pre bs tx msg fence first ev owns Query Rt
(YtT head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(Ycz pre ev rec X)as Small.
pose proof(proj2(Yir start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(Yim pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Gap:w2n(YE bs)+64<=w2n log).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & Bs & Ts & _).
exact(Yzs input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit). }
assert(Order:Yah bs tx).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & _).
split;[apply YlI|];lia. }
pose proof(proj1 Ex0)as(E0 & C0 & _).
unfold YD in E0,Ev;rewrite Ev in E0;injection E0 as <-.
rewrite Cur in C0;injection C0 as <-.
exact(Yj4m(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop owns sel D
Site Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfS bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(Ysf pre a bs tx msg fence first ev Eq Log)
(YxI pre a msg Eq Pack)(Yz0 pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
Base Pick Room Bounds
(Y9U sel pre a Eq Clear) (Ym8 _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns pre a Eq(conj Reg(Yb8 a pre(eq_sym Eq)Caller)))Copy).
Qed.
End QdN7.

Module Qda2.
Import Qaa.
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

Import QN Qai QG Qec Qps QJ QaQ Qlo QiF QbE Qa5 Qbj Qcc Qhk Qas QeD Qnh QvD QnE QcU QcC QcO Qab QQ Qaj Qmk QwE QwG QwJ QwV Qzk Qcx QiS QyM QCN QP7 Qot QkL Qlr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Import QdN7 QaT5 Qa4G Qu5 Qac QaK Qb8 BBCopy.
Theorem YjRJ input ctxt s0 k lower(s:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let c:=lower+1 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start c ->YqG start c ->
reached QG.entry_call start driver s ->c+1<=clock s ->~YpH s ->Yq7 s c ->
forall x,QbE.driver_prefix s x ->Yal Yap x=true ->c+1<=clock x ->
forall a b(op:word 8),reached driver s Yz a ->Yl a=Yl x ->
(w2n op=241 \/w2n op=242) ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
YdU a ->forall ev rec,Yaw x ev rec ->YEd a b ev rec.
Proof.
intros D start c U0 P0 Seeds Heads At Low Open Meter.
destruct(YcH _ _ _ U0 P0)as(U & P).
destruct(Heads s At Low Open)as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first & packet & stop & owns & Facts).
cbv zeta in Facts.
destruct Facts as(H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & Nib & Under & SubR & Init & (sel & Cover & ClearSel & Incl & Sizes)).
assert(Balance:YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns s(c)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YPE input ctxt s0 k(c)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
driver s a u op D U P H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(YXL s(c)
(fun s:state 64 HostMemory.HostMemory=>(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau s) /\Yce s)Meter)as Fuel.
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YKp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)).
{ refine(YGv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)Mapped0
(YGx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D
(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9
(YGw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)D
(conj Code(YQ _ _ _ D))At U P
(YGu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D
Under U P Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(Ybvm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns sel input ctxt s0 k s(c)
D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)
Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior & Dispatch & Inputs & Restore).
destruct(YcH _ _ _ U P)as(Uz & Pz).
assert(Keep:forall x,QbE.driver_prefix s x ->Yal Yap x=true ->c+1<=clock x ->
live_history(fun x:state 64 HostMemory.HostMemory=>(Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau x) /\Yce x)s x /\(fun x:state 64 HostMemory.HostMemory=>(Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau x) /\Yce x)x).
{ intros x0 Px Ox Tx.
refine(Yawc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns input ctxt s0 k s(c+1)
D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)
_ _ Nib Under SubR Init _ _ x0 Px Ox Tx).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(YlB _ _ _ _ O)
Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(YlB _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr & St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(YlB _ _ _ _ O)La ep Epi ltac:(lia)). }
intros x Pre On Time a b op Here Eq Kind Fetch E LowB Copy ev rec Ex.
destruct(Keep x Pre On Time)as(Hist & Live).
destruct(Prior x Hist On ltac:(lia))as((Bank & Pack & Target & Journal) & Store & _ & Read).
destruct Under as(out & InitOut & In).
refine(funds_entry input ctxt s0 k lower s x a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
D(conj Code(YQ _ _ _ D)) (Yn _ _ _ _ _ _ At Here)U0 P0
(ex_intro _ out(conj InitOut(Yn _ _ _ _ _ _ In Here)))Nib H2 H3 H8 SubR H17 Pre On ltac:(lia)
Eq Kind Fetch E LowB(fun _=>True)_ Logic.I(proj1(proj1 Live))Copy ev rec Ex).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr Live))))(conj Store(conj H11 Read))).
Qed.
End Qda2.

Module QdN8.
Import Qaa Qac Qab.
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

Import QN QJ QG QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak QaK Qac QaqF Qjf QaRo Qaw BBCopy QaE QmK QaUR QaH Qay Qdi QiT QcO Qy9 Qcc QbS Qb8 QbQ Qj9 QuX QaT5 Qai QeJ QvZ QiD QuH QlB QcOP Q5W Qkv.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate Yi guestAst.

Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Import QdaY Qda2 Qec Qps Qqb Qcy Qor QaN Qcx QCN Qc6 Qaj QQ.
Definition YkYN(start:St)cut:=forall head x y,
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->cut+1<=clock y ->YUh x ->~YpH head ->
YbL start x ->YaoE start head(cut+1+1) ->
forall pc u(b:word 8),let site:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz site ->
eval site Yan=Some(ValWord(w2w b)) ->
evaluate(Yz,site)=(None,u) ->Yl y=Yl u ->
YaaI(w2n b)=false ->Ypr(w2n b)=false ->
~YadP b ->w2n b<>64 ->Y7 site ->YdU site ->
(forall ev,YD site ev ->YJA(memory site)ev=true) ->List.In(w2n b)Yao1 ->~(160<=w2n b<=164) ->w2n b<>93 ->w2n b<>71 ->cut+1<=clock u ->~(w2n b=49 \/w2n b=63 \/w2n b=59) ->w2n b<>60 ->w2n b<>84 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer site b ->YqC(dec_clock x)y j ->List.In(w2n b)[240;245] ->
forall ev rec tail root stack,
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yaw x ev rec ->Yab x ev ->
(qbb site ev rec u \/YS7 start site site u ev rec tail cut) ->
YEd site u ev rec.

Theorem Ykj5 input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
YkYN start cut ->YatA start cut.
Proof.
intros D start U P Seeds Heads Meter Rest.
apply(Ykj6 input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result.
destruct(classic(w2n b=241 \/w2n b=242))as[Paid|OtherOp].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _ ev rec tail root stack Chain Nest Ex Bf Result).
cbn[List.In]in Kind|-*;intuition. }
pose proof(Qc6.Ycf head x Pre)as At.
pose proof(YaH _ _ _ _ At)as Bs;change(clock x<=clock head)in Bs.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H At))as Mx.
destruct(YeF x On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
pose proof(YlC _ _(dec_clock x)y j pc(proj1 Mx)Iter Run Work Go Pc)as LocalSite.
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(YaaT input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
exact(YjRJ input ctxt s0 k cut head D U P Seeds Heads H ltac:(lia)Open Past x Pre On ltac:(lia)
site u b LocalSite eq_refl Paid Fetch Call ltac:(lia)Copy ev rec Ex).
Qed.
End QdN8.

Module Qda3.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qi7 QbL QZi QUL QhC Q2R QbzG QaE6 QeD Qb9 Qkg QY QT QU Qke QaY6 Q7d QQC Qcwf Qa5R Qbp0 Qbcr QAZ QaiJ QbPy QacO QmD Qiu Qan QcK QaK QZ Qap QTN QFC QaE Qaj Qvz Qhk Qj9 QvG QsK QQ QbZ Qa6 Qab QFb Q3P QXQ Q8P Qai Qbq QJ Qac Qag Qald QaqW QbA Qaa QN QdY QG Qad Qbo Qv7 Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qbry Qap5.
Definition YbEe(s:S)ev:=YD s ev /\
(exists ptr,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord ptr) /\w2n ptr<=w2n ev) /\
Yj s ev 216=panSem.Word(n2w 0).

Theorem Yk7a input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped h ->YIz a h ev bs tx msg fence first ->reached Yby h Ygs w ->
YbEe w ev.
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & J)Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfh x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
split.
{ unfold YD;rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Ysn c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YD x ev);unfold YD;rewrite(proj1 Clear);exact Ev. }
split.
{ exists sp;split;[|exact Le].
rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YJO c z sp rv(path_mapped _ _ _ _ M Child)Spx Body). }
unfold Yj;rewrite(f_equal memory Frame:memory w=memory z).
change(Yj z ev 216=panSem.Word(n2w 0)).
destruct Clear as(G & _ & _ & Keep).
transitivity(Yj x ev 216).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 216)%w=w2n ev+216)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YHS input ctxt s0 k c z rv(ev+n2w 216)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- exact(YaUv h x ev(proj1 M)Ev Emp Path).
Qed.

Import QbDN Qae.
Lemma YlKG msg(a s t:S)ev:mapped s ->YakW msg a s ev ->
evaluate(Ys4,s)=(None,t) ->YbEe s ev ->YbEe t ev.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & Fields & J)Run.
destruct(Y5h s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & Move).
destruct(Y92 s t ev(Y8(memory s)ev 168)ca M K Ev
(conj(Yca s ev 168 M Fr ltac:(lia)eq_refl)(Ybo s ev 168))Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
intros(_ & (q & H & Bound) & Z).
rewrite Sp in H;injection H as <-.
split.
- unfold YD;rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- split.
+ exists sp;split;[|exact Bound]. rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
+ rewrite <-Z;unfold Yj;apply(proj2(creation_warm_packet(fun _ _=>True)s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)).
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qda3.

Module QdN9.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qa8H QbL Qkh QaKI QPY QUL QhC QzY QRK QeD Qb9 QeH QT QU QbnS Qke Qbr5 Qa9W QbDL QbY5 QbAf Qarq Qan QaK QZ Qap QaE Qvz Qhk QvG QQ QbZ Qa6 Qbp Qab QFb Q8P Qai QJ Qald Qaa QN QdY QG Qad Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Local Opaque evaluate Yi dispatcher guestAst.

Import extra.

Import ListNotations.

Import Qda3 QatQ QbKP QaqW QZ QY.
Lemma YkYu msg input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YaUK msg d s ->
QJ.entry_call s(strlit "is_account_alive")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
forall parent,YbEe s parent ->YbEe z parent.
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YbEK input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & Scratch).
intros parent(E & (ptr & KeyPtr & Limit) & Zero).
unfold YD in E,Ev;rewrite Ev in E;injection E as <-.
rewrite Sp in KeyPtr;injection KeyPtr as <-.
split.
{ unfold YD;rewrite(Y3F en z _(proj1 M)Run _(or_introl eq_refl));exact Ev. }
split;[exists sp;exact(conj(Scratch sp Sp)Limit)|].
destruct(YcMQ(fun _ _=>True)input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca sp
D At U P Time Floor(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)Addr
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Sp Low Run)as(_ & High).
rewrite <-Zero;unfold Yj;apply High.
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YkYR msg input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YaUK msg d s ->
QJ.entry_call s(strlit "account_deployable")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
forall parent,YbEe s parent ->Yj z parent 216=panSem.Word(n2w 0).
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
intros parent(E & (ptr & KeyPtr & Limit) & Zero).
unfold YD in E,Ev;rewrite Ev in E;injection E as <-.
rewrite Sp in KeyPtr;injection KeyPtr as <-.
destruct(YenK(fun _ _=>True)input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb2 s en bs tx msg fence first ca Enter Created)
(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(_ & High).
rewrite <-Zero;unfold Yj;apply High.
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YkZj msg parent input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcN) ->
(forall w s,reached Yby en Ygs w ->evaluate(Ys4,w)=(None,s) ->YaUK msg a s) ->
(forall w s,reached Yby en Ygs w ->evaluate(Ys4,w)=(None,s) ->YbEe s parent) ->
Yj t parent 216=panSem.Word(n2w 0).
Proof.
intros D start U P Site Rd Run Low M At Arms Ready Keep.
destruct(Yb4o en t branch(proj1 M)At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Y9y,Yae2 in E,Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YP _ _ _ _ Warm Mw)as Ms.
destruct(Yan5 _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YdP1 msg input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YP _ _ _ _ Body Ms).
assert(Clear:YbEe q parent)by exact(YkYu msg input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia)parent(Keep _ _ Enter Warm)).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & (_ & Roof & _) & Active & _).
destruct(Yctm ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(YdP7 msg a q x ev Post Active Gas Names)as X.
unfold YFg in PathX,Reach.
destruct(Yan5 _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qarq.YTA _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
refine(YkYR msg input ctxt s0 k lower a x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)parent _).
destruct Clear as(EP & (ptr & Key & Bound) & Z).
unfold YD in EP,Active;rewrite Active in EP;injection EP as <-.
destruct Gas as(G & _ & _ & Words).
split;[unfold YD;rewrite G;exact Active|].
split;[exists ptr;rewrite G;auto|].
rewrite <-Z;unfold Yj;apply Words;intros i H Eq;apply(f_equal(@w2n 64))in Eq.
change(w2n ev+280<=2965299200)in Roof.
destruct H as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdN9.

Module Qda4.
Import Qke QLy.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Q0F QoH QY QU QWA QaK Qap QCD QaV QQu Qbr Qsb QpV QQ Qbp Qab Qai QJ Qac QzO Qaj0 QVO QN QG Qk5 Qv7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Import QaT5 Qcm6 Qb0a Qa5S Qaqy Qb8 QaE QKJ.

Definition YelF d(e:S)ev rec:=
forall en mid result,reached(Ye1 d)e Yby en ->
evaluate(Yby,en)=(result,mid) ->Yaf result ->
retained e mid rec /\
(result=Some(panSem.Return(ValWord(n2w 1))) ->YEd e mid ev rec).

Theorem YiiI input ctxt s0 k lower(a u e t:S)d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YHD d e ev rec ->
evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
(forall pre rr,evaluate(creation_prefix d,e)=(rr,pre) ->YaU rr ->record_words e pre rec) ->
YelF d e ev rec ->
YEd e t ev rec /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yb96 e t ev rec).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow Prefix Step.
assert(Local:retained e t rec ->(forall v,r=Some(panSem.Return v) ->YD t ev) ->
YEd e t ev rec /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yb96 e t ev rec)).
{ intros Words Live.
destruct(YaNh input ctxt s0 k lower a u e t d ev rec r D U P Site Handler Body Low Me Fe Gap Ctx Run Flow)
as[(((( (Act & Cur & Empty & _) & _) & _) & _) & _)|((val & Eq) & _)].
- split;[split;[exact Words|intros Bad;exfalso;exact(Bad Act)]|].
intros;exact(conj Act(conj Cur(conj Empty Words))).
- split;[split;[exact Words|intros Bad;exfalso;exact(Bad(Live val Eq))]|].
intros ex H;congruence. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YO0 e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
{ apply Local.
- intros i I;apply(Prefix t _ Early eq_refl);lia.
- intros v _;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as(((St & _) & _) & _);exact(proj1(proj1 St)). }
set(en:=set_locals ls(dec_clock caller))in *.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- apply Local;[|intros v H;discriminate H].
intros i I;unfold Yj;rewrite(f_equal memory Back:memory t=memory mid).
exact(proj1(Step en mid _ At Throw eq_refl)i I).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:Yl post=Yl mid)by exact(QWA.frame_set_var mid _ val _).
destruct(Step en mid _ At Call Logic.I)as(Words & Pub).
destruct(YfK1 input ctxt s0 k lower a u e en mid d ev rec _ D U P Site Handler At Body Low Me Fe Gap Ctx Call Logic.I)
as[(B & _)|(Eq & _)].
+ pose proof(YgC e mid post ev rec F B)as(Bp & Pp).
assert(Mp:mapped post)by exact(YP _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
apply Local.
* intros i I;assert(Small:i<=96)by lia.
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(Yb98 _ post w ev rec 1 _ started_tail_checked Mp Fe Gap(proj1 Bp)Tail Go
(rec+n2w i)%w(or_introl(ex_intro _ i(conj Small eq_refl)))).
rewrite(f_equal memory F:memory post=memory mid);exact(Words i I).
* intros v _;change(YD(Yl t)ev);rewrite Back.
exact(proj1(proj1(proj1(YLp post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)))).
+ injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r post w _ Hs Tail)as(ret & ->).
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QCD.started_skip post w ret Hs Tail);exact F. }
split;[change(YEd e(Yl t)ev rec);rewrite Final;exact(Pub eq_refl)|].
intros ex H;discriminate H.
Qed.
End Qda4.

Module QdOa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QadX QLy Q0F QK8 QeD QKJ QT Qke Qb8 QeJ QaK Qgx QbQ Qaj Qhk QaV QUu Qte QaM QQ QbS Qab Qai QJ Qac Qag Qap6 Qa5S QzO Qamy QeX Qaa QN QG Qv7 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qda4 Qb0a QaT5 QbZ Qaj QQ QG.
Lemma YiiF root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
(op=240 \/op=245) ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(Ye1 d)e ->
Yl e=Yl a ->YHD d e ev rec) ->
(forall d e t r,op=(if d:bool then 245 else 240) ->reached Yz a(Ye1 d)e ->
Yl e=Yl a ->YHD d e ev rec ->
evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
YelF d e ev rec) ->
eval a Yan=Some(ValWord(n2w op)) ->YEd a u ev rec.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After Fetch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
refine(Ye4i op a u ev rec lower _ Fetch M Fr Gap _ Body Low).
{ destruct Op as[->| ->];cbn[List.In];tauto. }
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Ye1 d)by(rewrite Kind;destruct d;reflexivity).
unfold YdUA;rewrite Decl.
assert(Exit:forall e t r,reached Yz a(Ye1 d)e ->
Yl e=Yl a ->evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
YEd a t ev rec /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yb96 a t ev rec)).
{ intros e t r At Eq Run Flow.
pose proof(Ready d e Kind At Eq)as ContextE.
pose proof(YaUq root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain)as Prefix.
pose proof(YiiI input ctxt s0 k lower a u e t d ev rec r D U P Site At Body Low
(path_mapped _ _ _ _ M At)Fr Gap ContextE Run Flow
(fun pre rr E Fl=>proj1(proj2(proj2(Prefix pre rr E Fl))))(After d e t r Kind At Eq ContextE Run Flow))as Result.
change(YEd(Yl a)t ev rec /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yb96(Yl a)t ev rec)).
rewrite <-Eq;exact Result. }
split.
- intros h y v At Eq Run _;exact(proj1(Exit h y _ At Eq Run Logic.I)).
- intros h y ex At Eq Run _;exact(proj2(Exit h y _ At Eq Run eq_refl)ex eq_refl).
Qed.
End QdOa.

Module QdOb.
Import Parameters SourceSemantics SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9 QeH QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ QbZ Qab QFb Qai QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qald QQC QZ.
Theorem YjCK(s w a stop:S)ev rec ca sender v:
mapped s ->reached YcN s Yhr w ->reached YcN s(nonce_tail false)a ->
evaluate(nonce_tail false,a)=(v,stop) ->Yp7 v ->
YG ev ->Yaw s ev rec ->YXl s a ->
Yj a ev 216=Yj s ev 216 ->
Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->
Yj w ev 216=Yj s ev 216 /\
(forall ptr,Ya w(strlit "child_mark")ptr ->w2n ptr<=w2n rec).
Proof.
intros M Sc Path Run Flow Fr Stack Keys Old Ca Sender.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold YD in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Ybdk a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ybdl x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Ydaz s w site(proj1 M)Sc Site)as ->.

destruct(YeK s ev rec Stack)as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
split.
- rewrite <-Old;unfold Yj;apply Outside;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros ptr H;unfold Ya in H,Ms;rewrite Ms in H;injection H as <-;exact Cap.
Qed.

Theorem YjCl msg input ctxt s0 k lower(d u s w last:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YcN s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
YG1 s ev msg ->Yaw s ev rec ->
reached YcN s Yhr w ->evaluate(YcN,s)=(v,last) ->Yp7 v ->
w2n rec+104<=w2n ev ->Yj w ev 216=Yj s ev 216 /\
(forall ptr,Ya w(strlit "child_mark")ptr ->w2n ptr<=w2n rec).
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.

destruct(YcL9 s last ev _ M(proj1(proj1 Stack))Flow Run)as(x & y & Path & Gas & Names & Body).
destruct(Yau1 s x ev msg I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YawX x y false sender _ Mx Addr Flow Body)as(en & fin & rv & after & Site & Init & Arg & Nonce & Out & Loc & Next & Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ync x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb2 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
intro Gap.
destruct(YeK s ev rec Stack)as(sp & Sp & _ & Cap).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
pose proof(proj2(YbsP input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Root Visit U P Me Te Arg Read Je Spe Floor Nonce ltac:(lia)))as High.
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(YjCK s w after _ ev rec ca sender v M Sc Pa Tail Flow Fr Stack _ _ _ _).
- intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(YaPF en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- destruct Fr as(FloorE & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 216)%w=w2n ev+216)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
unfold Yj;rewrite(f_equal memory Out:memory after=memory fin),High by lia.
rewrite(f_equal memory Init:memory en=memory x).
apply(proj2(proj2(proj2 Gas)));intros i H Eq;apply(f_equal(@w2n 64))in Eq.
destruct H as[<-|[<-|[<-|[]]]];rewrite Off,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
Qed.
Import QhC QEr QU Qke Q7d QAZ Qb8 QmD QaK QaE QQ Qab Qai QJ Qald QaqW QIz Qap5 Qaa QN QG.
Theorem YkYF input ctxt s0 k lower(a u en h w t:S)ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
reached Yby en YcN h ->Yaw h ev rec ->
reached YcN h Yhr w ->evaluate(YcN,h)=(r,t) ->Yp7 r ->
Yj w ev 216=Yj h ev 216 /\
(forall ptr,Ya w(strlit "child_mark")ptr ->w2n ptr<=w2n rec).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached Yby en Ygs w ->YakW msg a w ev).
{ intros w0 At;exact(proj2(YaYN input ctxt s0 k lower a u en w0 ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcN) ->
exists child,YG1 h child msg).
{ intros branch h0 At Kind;refine(Ya70 msg input ctxt s0 k lower a u en h0 branch
D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(YaxQ msg a w0 s ev(path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH(or_intror eq_refl))as(child & Packet).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Named & _).
pose proof(proj1(proj1 Stack))as Active.
unfold YD in Named,Active;rewrite Active in Named;injection Named as <-.
exact(YjCl msg input ctxt s0 k lower a u h w t ev rec r D U P Site
(Yn _ _ _ _ _ _ R AtH)Body Low Packet Stack Sc Run Flow Gap).
Qed.
End QdOb.

Module QdOc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaHA Qks Qgg QT QU QMa QaL0 QAZ Qb8 QbPF QKj QxT QBe QJ Qac Qag Qbs Qaa QN QQG.
Import QbeY QeD QhC Qb9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YkZC(s t:S)ev rec:
code s=Yi ->YarK s ->Yaw s ev rec ->evaluate(Yhr,s)=(None,t) ->
exists msg en z caller last rv,
Ya caller(strlit "out_start")(n2w 0) /\Ya caller(strlit "out_size")(n2w 0) /\(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\
YarK en /\Ya en(strlit "kind")(n2w 2) /\
(forall key,key=strlit "cm" \/List.In key Yfw ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\
reached Yhr s YfX en /\Yl en=Yl s /\
evaluate(YfX,en)=(None,z) /\caller=z /\
reached Yhr s YfJ caller /\YVe caller ev rec msg(n2w 2) /\
evaluate(YfJ,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\YiE caller(strlit "csnap"::Yfw).
Proof.
intros C(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & m & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & From & Read & Ms & Fs & Room & Sp & Fp) ((Ev & Rec & _) & _)Run.
destruct(YcW s t None _ _ Run)as(p & ls & rt & rv & fin & Entry & Body & Exit & _).
assert(At:reached Yhr s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs & A & L & _).
pose proof(YaEr s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)QaHA.create_args=Some vs)in A.
cbn[QaHA.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Bind:YVe entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(YgsS entry fin rv ev rec m Bind Body)as(caller & last & z & Hit & B & RunO & End & Pre & RunP & Data & Snap & Names).
assert(Keys:YiE caller(strlit "csnap"::Yfw)).
{ intros key[<-|In];[exact Snap|].
destruct(Sc key In)as(w & H);exists w;unfold Ya;rewrite Names by auto;exact H. }
exists m,(YjA entry),z,caller,last,rv.
split;[unfold Ya;rewrite Names by(right;cbn;tauto);reflexivity|].
split;[unfold Ya;rewrite Names by(right;cbn;tauto);reflexivity|].
split.
{ intros key[-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(Ync s(YjA entry)bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts & Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(Yb2 s(YjA entry)_ _ _ _ _ _(Ya1 s(YjA entry)bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(Yn _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data
(conj(Yn _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
Qed.
End QdOc.

Module QdOd.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QzY QSu QSv QE0 Qax5 QakG QeD QAs Qb9 QeH QY Qgg QU QMa Qan QaK QZ QbF Qap Qbg Qaj QQ QbZ Qab Qai QBe QJ Qac QTf Q8V QbHy QWM QIz Qaa QN Qaq QkW QG QQG Qad Qbl Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbA Qa09 QaT5 QZ QbgB.
Lemma Yihv input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log builder msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached Yz a YfJ z ->
YVe z ev rec m(n2w 2) ->YiE z(strlit "csnap"::Yfw) ->
Y7 z ->YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
Yu0 z msg ->evaluate(YfJ,z)=(Some(panSem.Return v),last) ->
Yj z ev 216=panSem.Word(n2w 0) ->
Ya z(strlit "out_start")(n2w 0) ->Ya z(strlit "out_size")(n2w 0) ->
(forall ptr,Ya z(strlit "child_mark")ptr ->w2n ptr<=w2n rec) ->
YEd e last ev rec.
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach(_ & Ez & Cz & Cm & Kind)Sc Arena(Bank & _ & Words & Ix & _)Launch Eval Clear Off Size Limit.
destruct(Sc(strlit "contract_address")ltac:(cbn[Yfw List.map List.In];auto 9))as(addr & Addr).
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Reach))as Mz.
destruct(YTq z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl & Floor & cm & ca & sender & sp & fp & Cm0 & Target & K & From & Sender & Mark & _ & Room & Ptr & _).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as <-.
destruct(YeK z ev rec(proj1(proj1 Bank)))as(top & H & Bound0 & Cap).
rewrite Ptr in H;injection H as <-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz a z last m addr ev rec sp v Mz Cm Kind Sc Mark Off Size Addr Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & Saved & _ & Zero & _ & Other & Call & End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ync z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender
(YeA z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(Yn _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ At DRun Call)).
assert(Mode:YxK entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YaJL input ctxt s0 k lower entry final child cr m out
D U P TimeE Entry Act C Fc Bottom Gap Link Mode Call)as(_ & Cur & Keep & Extra & _).
assert(High:forall q,w2n rec<=w2n q ->memory last q=memory z q).
{ intros q Hi;rewrite(f_equal fst End:memory last=memory final),Keep;[apply Upper;lia|].
split;[right;lia|intro Eq;rewrite Eq,Yq in Hi by lia;lia]. }
assert(Watch:forall i,i<64 ->i<>32 ->Yj last cr i=Yj entry cr i).
{ intros i Small Diff;unfold Yj;rewrite(f_equal fst End:memory last=memory final);apply Keep.
split;[left;exists i;auto|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia. }
split.
- intros i I;unfold Yj;rewrite High;[apply Words;lia|].
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros _ fresh Lookup.
rewrite(f_equal snd End:globals last=globals final),Cur in Lookup;injection Lookup as <-.
pose proof(Limit sp Mark)as Le.
rewrite <-(Watch 48 ltac:(lia)ltac:(lia))in Saved.
unfold Yj in Saved.
split.
+ split.
* rewrite High;[exact Clear|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* split.
-- unfold Y8;rewrite Saved;change(w2n sp<=w2n ev);lia.
-- left;rewrite <-(Extra 80(or_intror eq_refl))in Zero.
unfold Y8;unfold Yj in Zero;rewrite(f_equal fst End:memory last=memory final),Zero;reflexivity.
+ right;destruct Record as(_ & Prev & _).
rewrite <-(Watch 8 ltac:(lia)ltac:(lia))in Prev.
unfold Y8;unfold Yj in Prev;rewrite Saved,Prev;exact Le.
Qed.
End QdOd.

Module QdOe.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QzY QaDC QK8 QeD QeH QY Qgg QU Qap4 QMa QAZ QeJ QmD QaK QZ Qap QbQ Qaj Qsb QvG Qte QQ QbS QaVw Qab Qai QBe QJ Qac QTf QbgN QauM QaSJ Q8V Qbxt QzO QaTX Qamy QIz QeX Qaa QN QkW QG QQG Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QdOc QdOd QaT5 Qcm6.
Lemma YiiH input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yu0 w msg ->evaluate(Yhr,w)=(None,mid) ->
Yj w ev 216=panSem.Word(n2w 0) ->
(forall ptr,Ya w(strlit "child_mark")ptr ->w2n ptr<=w2n rec) ->
YEd e mid ev rec.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal(Bank & Quiet & Words & Ix & Pack)Launch Run Clear MarkCap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YkZC w mid ev rec(proj1 Mw)(proj2(YbtL w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child & s & z & caller & last & rv & Offset & Size & Same & Seed & Kind & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
subst caller.
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
pose proof(Yn _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YaDw w s msg Frame Seed Launch)as Start.
destruct(YTq s bs pl rows n bo arr tx log builder msg fence first Start
(Yfh w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yasx s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(YbsQ input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgC e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YbE3 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(YeK s ev rec(proj1(proj1(YgC e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(Yamy a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q & W).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
change(YEd e(Yl mid)ev rec).
rewrite Exit;change(YEd e last ev rec).
refine(Yihv input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log builder msg fence first child rv
D U P Root Body Cut Fr Gap Journal Visit Bind Keys
(YVL input ctxt s0 k lower _ a z D U P Root Visit Time)_ _ RunO _ Offset Size _).
2:{
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a YfJ z _ D Root Visit(proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yb2 s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
}
2:{ unfold Yj;rewrite High;[exact Clear|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
2:{ intros ptr H;apply MarkCap;unfold Ya in *;rewrite Same in H by auto;exact H. }
{ pose proof(proj1(YUr input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
refine(conj Iz(conj Q(conj W(conj(Yarz z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(YhT a w z _ _ _ _ _ _ Pack
(YhT w s z _ _ _ _ _ _(YnN w s _ _ _ _ _ _ Frame)Step)). }
Qed.
End QdOe.

Module QdOf.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QzY QK8 QeD QAs QeH QY QU QMa QaL0 QAZ QeJ QmD QaK QbQ Qaj Qte QQ QbS Qab Qai QJ Qac QTf QbgN QaSJ Q8V QcLA QzO Qamy QIz QeX Qaa QN QkW QG Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QZ Qap Qcm6.
Lemma Yijz input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yu0 w msg ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
w2n rec+104<=w2n ev ->retained e last rec.
Proof.
intros D start U P Root Rd Body Cut Journal(Bank & Quiet & Words & Ix & Pack)Launch Run Fr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YTq w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:YaHQ w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Ya48 msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(Ync w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as(_ & _ & _ & _ & _ & High).
destruct(YeK w ev rec(proj1(proj1 Bank)))as(q & Q & Low & Cap).
rewrite Sp in Q;injection Q as <-.
assert(Above:forall p,w2n rec<=w2n p ->memory last p=memory w p).
{ intros p H;rewrite(f_equal fst Data:memory last=memory z),High by lia.
now rewrite(f_equal memory Frame:memory s=memory w). }
intros i H;unfold Yj;rewrite Above;[apply Words;lia|].
rewrite Yq by(pose proof(w2n_lt ev);lia).
lia.
Qed.
End QdOf.

Module QdOg.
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
Import HostMemory.
Import extra.
Import QhC QEr QU Qke Qamg Q7d QAZ QmD QaK Qsb QQ Qab Qai QJ Qao4 Qbj4 QbgN Q8V QzO Qamy QIz Qaa QN QG Qv7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qac Qag QLy QK8 QKJ QY QhE Qbr QvG QadX Qhk Qda4 QaT5 Qcm6 Qap6.
Import QdOb QdOe QdOf Qap.
Lemma YiiG input ctxt s0 k lower(a u e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YG ev ->
w2n rec+104<=w2n ev ->YHD d e ev rec ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152) ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
YXR a pre ev rec tail /\YMA a pre ev /\record_words e pre rec /\
YdG pre bs pl rows n bo arr tx log builder msg fence first /\
Ykz a pre bs tx msg fence first(fun _ _=>True)) ->
(forall en h,reached(Ye1 d)e Yby en ->
reached Yby en YcN h ->YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first h ->
Yj h ev 216=panSem.Word(n2w 0)) ->
YelF d e ev rec.
Proof.
intros D start U P Site Handler Body Low Me Frame Gap(_ & _ & Setup)Journal Sender Prefix Clear
en t r At Run Flow.
destruct(YVX d e en(proj1 Me)At)as(pre & Exec & Eq).
destruct(Prefix pre None Exec Logic.I)as(Fields & Cells & Words & Ix & Pass).
assert(C:YMA a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfh pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YhT a pre en _ _ _ _ _ _ Pass(YnN pre en _ _ _ _ _ _ Eq))as Pn.
destruct(Setup pre None Exec Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YgC e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr G Cl Hand _;exact(C c q Fr G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(YdpB input ctxt s0 k lower a u en e e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link Journal Init Run Flow)
as[(Q & _ & Kept & _)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ assert(K:retained e t rec)by(intros i H;apply Kept;lia).
split;[exact K|intros _;split;[exact K|]].
intros Bad;exfalso;exact(Bad(proj1(proj1(proj1(proj1 Q))))). }
assert(F:Yp7 r).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(YaYM input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1 Live)))Call Rest F)as Launch.
assert(Vcase:v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)).
{ destruct Cases as[(-> & _)|(-> & Err)];auto. }
assert(Hit:reached Yz a Yhr w)by exact(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call)).
assert(Pair:retained e last rec /\(v=None ->YEd e last ev rec)).
{ destruct Vcase as[->|(ex & ->)].
- destruct(YkYF input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1 Live)))Call Rest F)as(Old & Limit).
pose proof(YiiH input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Frame Gap Journal Iw Launch Test(eq_trans Old(Clear en h At V Live))Limit)as Pub.
exact(conj(proj1 Pub)(fun _=>Pub)).
- split;[|discriminate].
exact(Yijz input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first ex
D U P Site Hit Body Low Journal Iw Launch Test Gap). }
destruct Pair as(K & Pub).
change(retained e(Yl t)rec /\(r=Some(panSem.Return(ValWord(n2w 1))) ->YEd e(Yl t)ev rec)).
rewrite Exit;split;[exact K|].
intros E;apply Pub;destruct Cases as[(H & _)|(_ & err & H)];congruence.
Qed.
End QdOg.

Module QdOh.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeD QY QAZ QeJ QmD QaK QbQ Qaj Qte QQ QbS Qab Qai QJ Qac QbT4 QbKN QbgN Q8V QzO QaNA Qamy QIz QeX Qaa QN QG Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qda3 QdN9 QdOa QdOg Qap6 QaT5 Qap5 QaqW QZ QbZ.
Import Qhk.
Import QFc QdM.
Import QeD Qas QY QT QeJ QmD Qan QaK Qgx QbQ Qaj QaD Qte QQ QbS Qab Qai QJ Qcn Qac QbHG QcMn Qa5S Qbn1 QzO QaNA Qof Qiv QeX Qaa QN QkW QG Qaz Qv7 Qeu Qng QaT Qaw.
Import QoC Ql0 Qar.
Import Qc7K Qcj QgW QcK QnA QaR QcC QcO Qb8 Qap QaV QAZ Qke Q7d QhC QU Qbr Qag.
Lemma YiiJ owns fl aa ak root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
(op=240 \/op=245) ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
YZ a bs tx msg fence first owns ->Yau a ->
YeH a fl ev aa ak ->Ybf a ev msg ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
eval a Yan=Some(ValWord(n2w op)) ->YEd a u ev rec.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain R Tables Rows Child Journal Fetch.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1(proj2(proj2 Layout)))as Ix.
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Tables bs tx Bs Ts)as(Fields & TxRows & _).
assert(Link:Yj a ev 168=Yj a msg 152).
{ rewrite !Ybo;exact(f_equal panSem.Word(proj1 Child)). }
assert(Init:Yjr a msg 152).
{ intros h0 P0.
destruct(Yxf a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite A,(proj1 Child);apply Ybo|exact Ra]. }

refine(YiiF root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain _ _ Fetch).
{ intros d e _ At Eq.
exact(YgQN input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq). }
intros d e t r Kind At Eq Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site At))as Me.
pose proof(proj2(Yad1 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields TxRows d e At Eq))as Sender.
pose proof(YaUq root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain)as Prefix.
refine(YiiG input ctxt s0 k lower a u e d ev rec tail bs pl rows n bo arr tx log msg fence first builder
D U P Site At Body Low Me Fr Gap Ctx Journal Sender Prefix _).
intros en h Entry Reach Live.
destruct(Sender en Entry)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(Yn _ _ _ _ _ _ At Entry)as Gc.
assert(ReadyW:forall w,reached Yby en Ygs w ->YakW msg a w ev).
{ intros w Hit;exact(proj2(YaYN input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site Gc Body Low Men Seed Hit)ca Arg Key Slot). }
refine(YkZj msg ev input ctxt s0 k lower a u en h YcN
D U P Site Gc Body Low Men Reach(or_intror eq_refl)_ _).
- intros w s Hit Call;exact(YaxQ msg a w s ev(path_mapped _ _ _ _ Men Hit)(ReadyW w Hit)Call).
- intros w s Hit Call;exact(YlKG msg a w s ev(path_mapped _ _ _ _ Men Hit)(ReadyW w Hit)Call
(Yk7a input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site Gc Body Low Men Seed Hit)).
Qed.
End QdOh.

Module QdOi.
Import Qcw8 QaEk.
Import Qk4 QaIX QqV QpW.
Import QccS.
Import QbZw.
Import QccT Qgx.
Import QccU QV4 Qkv Quj.
Import QccV.
Import Qi0 Qb5g QoQ.
Import QvG QccW Qot QeD Qdp.
Import QccZ QbQ.
Import Qht Qa6.
Import QaV.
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
Import HostMemory.
Import QgD Qho QjJ Qas QU QdI QdJ Qb8 QeJ QaK Qa1 Qbj Qcc QaE Qqr Qa5 QaQ QbS QlB QcO Qsl Qcf QJ Qac Qag QaOO Qgp Qajx QnF QjU QiS Qmz QcU Qic QN Qaq Qar QG Qbh Qad QcC Qae.
Import QuH Qaz.
Import Qp8 BBCopy QbQ.
Import Qbsg QoQ Qi0.
Import Qbsh Qsq QeD Qot QkL Qlr QaA QaR QaD QP7 QA1 Qaj.
Import Qbp9 Qep Qh8 QiR Qab QQ.
Import Qap QAa Qgd.
Import QwJ Qcc0 Qu5 QjY QdZ Qan Qeg.
Import QmO.
Import QwG QbUi QcL Qau Qai.
Import QbC Qaa.
Import QaLx Qmk Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QlJ QuH QGB QbPU QwE QaLx QEK QA1 QG Qap Qaz QaD Qac Qc5.
Import SourceSemantics.

Import Qcw7 QiD Qfq Qb9 Qcc Qb8 QrF Qaa7 QaBb QayE QbnY QaJm QaJo QaJn Qsq Qig Qah Qmz Q2T Qs3 QtY Qkh QuO QjA QeX QeJ Qax2 QbS QoQ QatZ QblX.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qda1 QaT5 QaKo BBCopy QcC QbZw QaCS QA1 QgD.
Import QdOh Qau QwI.
Theorem Yifk input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ygo start Yz a ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
(forall p len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
QbE.driver_prefix head pre ->Yal Yap pre=true ->lower+1<=clock pre ->
Yl a=Yl pre ->
(w2n op=240 \/w2n op=245) ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
forall G:S->Prop,ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->
G pre ->Ybr pre bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YdU a ->forall ev0 rec0,Yaw pre ev0 rec0 ->YEd a b ev0 rec0.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Base Room Prefix On Cut Eq Paid Fetch E Time G
(Heads & Storage & Query & sel & ReadSel & Clear & Pick)Pre Reg Copy ev0 rec0 Ex0.
pose proof Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & Order0) & (Targets & _) & Journal).
destruct(YaJ _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables & Sponge & Bl & End & Warm & Core & Caller & Jname & Jcap).
pose proof Warm as(e & r & aa & ak & _ & _ & _ & Links).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold YD in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(Yhz pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yir start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yk0 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1 Reg)as Rt.
assert(Target:Yl5 bs tx msg fence first pre ev).
{ destruct(classic(Ysu pre ev rec tail))as[Saved|Fresh].
- exact(YtE pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head pre bs tx msg fence first ev owns Query Rt
(YtT head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Eq).
pose proof(Ycz pre ev rec X)as Small.
pose proof(proj2(Yir start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(Yim pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Gap:w2n(YE bs)+64<=w2n log).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & Bs & Ts & _).
exact(Yzs input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit). }
assert(Order:Yah bs tx).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & _).
split;[apply YlI|];lia. }
pose proof(proj1 Ex0)as(E0 & C0 & _).
unfold YD in E0,Ev;rewrite Ev in E0;injection E0 as <-.
rewrite Cur in C0;injection C0 as <-.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(Yy5 start a lower M(Qau.Yad _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns pre a Eq
(conj Reg(Yb8 a pre(eq_sym Eq)Caller)))as Gs.
exact(YiiJ owns fl aa ak root stack tail l input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log msg fence first
(BuilderKeyBuffer buf)(w2n op)D U P Site Paid E Time Nest Xa Arena BufA(conj Sponge(conj Order Handles))
(YfS bs tx msg fence first pre a ev Eq Target)Res
(proj1(proj1 Gs))Caller Rows Child Jname Fetch).
Qed.
End QdOi.

Module QdOj.
Import Qaa.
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

Import QN Qai QG Qec Qps QJ QaQ Qlo QiF QbE Qa5 Qbj Qcc Qhk Qas QeD Qnh QvD QnE QcU QcC QcO Qab QQ Qaj Qmk QwE QwG QwJ QwV Qzk Qcx QiS QyM QCN QP7 Qot QkL Qlr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Import QdOi QaT5 Qa4G Qu5 Qac QaK Qb8 BBCopy.
Theorem YjRI input ctxt s0 k lower(s:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let c:=lower+1 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yb3 start c ->YqG start c ->
reached QG.entry_call start driver s ->c+1<=clock s ->~YpH s ->Yq7 s c ->
forall x,QbE.driver_prefix s x ->Yal Yap x=true ->c+1<=clock x ->
forall a b(op:word 8),reached driver s Yz a ->Yl a=Yl x ->
(w2n op=240 \/w2n op=245) ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->
YdU a ->forall ev rec,Yaw x ev rec ->YEd a b ev rec.
Proof.
intros D start c U0 P0 Seeds Heads At Low Open Meter.
destruct(YcH _ _ _ U0 P0)as(U & P).
destruct(Heads s At Low Open)as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first & packet & stop & owns & Facts).
cbv zeta in Facts.
destruct Facts as(H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & Nib & Under & SubR & Init & (sel & Cover & ClearSel & Incl & Sizes)).
assert(Balance:YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns s(c)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YPE input ctxt s0 k(c)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
driver s a u op D U P H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(YXL s(c)
(fun s:state 64 HostMemory.HostMemory=>(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau s) /\Yce s)Meter)as Fuel.
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YKp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)).
{ refine(YGv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)Mapped0
(YGx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D
(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9
(YGw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)D
(conj Code(YQ _ _ _ D))At U P
(YGu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D
Under U P Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(Ybvm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns sel input ctxt s0 k s(c)
D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)
Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior & Dispatch & Inputs & Restore).
destruct(YcH _ _ _ U P)as(Uz & Pz).
assert(Keep:forall x,QbE.driver_prefix s x ->Yal Yap x=true ->c+1<=clock x ->
live_history(fun x:state 64 HostMemory.HostMemory=>(Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau x) /\Yce x)s x /\(fun x:state 64 HostMemory.HostMemory=>(Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau x) /\Yce x)x).
{ intros x0 Px Ox Tx.
refine(Yawc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns input ctxt s0 k s(c+1)
D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)
_ _ Nib Under SubR Init _ _ x0 Px Ox Tx).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(YlB _ _ _ _ O)
Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(YlB _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr & St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(YlB _ _ _ _ O)La ep Epi ltac:(lia)). }
intros x Pre On Time a b op Here Eq Kind Fetch E LowB Copy ev rec Ex.
destruct(Keep x Pre On Time)as(Hist & Live).
destruct(Prior x Hist On ltac:(lia))as((Bank & Pack & Target & Journal) & Store & _ & Read).
destruct Under as(out & InitOut & In).
refine(Yifk input ctxt s0 k lower s x a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
D(conj Code(YQ _ _ _ D)) (Yn _ _ _ _ _ _ At Here)U0 P0
(ex_intro _ out(conj InitOut(Yn _ _ _ _ _ _ In Here)))Nib H2 H3 H8 SubR H17 Pre On ltac:(lia)
Eq Kind Fetch E LowB(fun _=>True)_ Logic.I(proj1(proj1 Live))Copy ev rec Ex).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr Live))))(conj Store(conj H11 Read))).
Qed.
End QdOj.

Module Qcm7.
Import Qaa Qac Qab.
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

Import QN QJ QG QaQ QbE Qa5 Qbj Qa1 QaIy Qlo QdA QAl Qca Qak QaK Qac QaqF Qjf QaRo Qaw BBCopy QaE QmK QaUR QaH Qay Qdi QiT QcO Qy9 Qcc QbS Qb8 QbQ Qj9 QuX QaT5 Qai QeJ QvZ QiD QuH QlB QcOP Q5W Qkv.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate Yi guestAst.

Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Import QdaY Qda2 Qec Qps Qqb Qcy Qor QaN Qcx QCN Qc6 Qaj QQ.
Import QdN8 QdOj.
Theorem YcwF input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
Yb3 start(cut+1) ->YqG start(cut+1) ->Ypu start(cut+1) ->
YatA start cut.
Proof.
intros D start U P Seeds Heads Meter.
apply(Ykj5 input ctxt s0 k cut D U P Seeds Heads Meter).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result.
assert(Create:w2n b=240 \/w2n b=245)by(cbn[List.In]in Kind;intuition).
pose proof(Qc6.Ycf head x Pre)as At.
pose proof(YaH _ _ _ _ At)as Bs;change(clock x<=clock head)in Bs.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H At))as Mx.
destruct(YeF x On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
pose proof(YlC _ _(dec_clock x)y j pc(proj1 Mx)Iter Run Work Go Pc)as LocalSite.
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(YaaT input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
exact(YjRI input ctxt s0 k cut head D U P Seeds Heads H ltac:(lia)Open Past x Pre On ltac:(lia)
site u b LocalSite eq_refl Create Fetch Call ltac:(lia)Copy ev rec Ex).
Qed.
End Qcm7.

Module QbdU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QiD QapH Qkm QbrF Qcj QY QbaW QmD QcK Qbj QaE QaN Q6W Qc6 Qaam QbE Qa5 QaQ Qab QJ Qaa QaG QN Qxj QG Qayz Qbb9.
Open Scope N_scope.
Import Qlr QcY Qcy QbnX.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).

 
Definition YaSD(start:St)lower:Prop:=
forall head bs pl rows n bo arr tx log builder msg fence first,
reached QG.entry_call start driver head ->
Yak head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,YD head child ->Ybf head child msg) ->
(YmQ(YcY head) ->Yob head bs msg(YcY head)) ->
forall pre,QbE.driver_prefix head pre ->Yal Yap pre=true ->lower<=clock pre ->
Yak pre bs pl rows n bo arr tx log builder msg fence first ->
YlD bs pl rows n bo arr tx log builder msg fence first pre.
End QbdU.

Module Qcm8.
Import QaXb QbDS.
Import QmW QaY9 Qa7i QbgP QaMs Qa8U Qbct.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.



Import Qbqb QaW6 QSL Qar Qas.
Import QY.
Import ffi.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import QaUG Qeo Qe6 Qfm Qfg.
Import Qa0j QaVu.

Import HostMemory.
Import Parameters SourceSemantics.
Import QaOP Qkm QaBo Qa0k QaW7 QaSF QaTU Qa1g Qa12 Qa13 QaB0 QaUH QaY3 QaR2 QaUG QaCP QaP7 QaP8 QaFW QaMt Qayz.

Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import QaR3 QaVu Q3w Qnb Qsm QAd.


Import QAr Q2O.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qbkm QaFW.


Import QbdU QaN Qc6.

 
Theorem Ycaz input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->
Ymi start(cut+1) ->
YRS[60;59]start(cut+1) ->YbyN start(cut+1) ->
YAs start(cut+1).
Proof.
intros D start U P Warm Core Rows.
exact(Yk5C input ctxt s0 k(cut+1)D U P Warm Core Rows).
Qed.

 
Lemma YlKs(start:state 64 HostMemory.HostMemory)lower:clock start<lower ->YaSD start lower.
Proof.
intros Out head bs pl rows n bo arr tx log builder msg fence first At _ _ _ pre Past _ Time _;exfalso.
pose proof(YaH _ _ _ _ At);pose proof(YaH _ _ _ _(Ycf head pre Past));lia.
Qed.

 
End Qcm8.

Module Qcm9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QapH Qkm BBCopy QeD QdA Qxq Qcj QT Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak Qbu Qgx QbQ Qaj QaN QNK Qc6 QbE Qa5 QQ QaQ QiT Qab QblV Qb4F QlB Qai QaH QJ QfY Qac Qaa QaG QN Qk8 Qy9 QG Qay Qsc Qju QpW Qv4 Qeu Qng QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Import ListNotations.

Import QFr.

 
Theorem Yk69 input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
Ymi start(cut+1+1) ->YRS[60;59]start(cut+1) ->
YbyN start(cut+1) ->YAs start(cut+1).
Proof.
set(lower:=cut+1).
intros D start U P AWH Lookup GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap.
pose proof(YaWT _ _(YanS[60;59]_ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;unfold lower in *;lia).
assert(Th:lower+1<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
destruct(YaRz a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj RM(conj Links(conj Targ _))).
intros Pb Arena h pre AtH En Prefix Time.
destruct(Carry Pb Arena h pre AtH En Prefix Time)as(Log & Order & Linked).
destruct(YdKV input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site AtH Body Low Lop(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))En Fr Gap Ex Arena Lay Links W1 W2
Pb RM(YfS bs tx msg fence first x a ev eq_refl Targ)Log Prefix)
as(Pass & (R & _ & Reads) & J).
exact(conj(YGF x a pre ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl)Pass)
(conj(conj R(conj Reads(conj Order Linked)))J)).
Qed.

 
Lemma YhHg(start:state 64 HostMemory.HostMemory)lower:clock start<lower ->Ymi start lower.
Proof. intros Out head At Time;exfalso;pose proof(YaH _ _ _ _ At);lia. Qed.
Lemma YhHh(start:state 64 HostMemory.HostMemory)lower:
(lower<=clock start ->Ymi start lower) ->Ymi start lower.
Proof.
intro In;destruct(N.le_gt_cases lower(clock start))as[Le|Gt];[exact(In Le)|exact(YhHg start lower Gt)].
Qed.
End Qcm9.
