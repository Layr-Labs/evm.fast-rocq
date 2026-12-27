From Candidate Require Import ProofBatch0088 ProofBatch0087 ProofBatch0086 ProofBatch0043 ProofBatch0054 ProofBatch0055 ProofBatch0057 ProofBatch0000 ProofBatch0014 ProofBatch0059 ProofBatch0063 ProofBatch0047 ProofBatch0024 ProofBatch0064 ProofBatch0004 ProofBatch0022 ProofBatch0009 ProofBatch0056 ProofBatch0071 ProofBatch0051 ProofBatch0013 ProofBatch0075 ProofBatch0073 ProofBatch0015 ProofBatch0053 ProofBatch0074 ProofBatch0036 ProofBatch0044 ProofBatch0018 ProofBatch0005 ProofBatch0058 ProofBatch0042 ProofBatch0049 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0046 ProofBatch0006 ProofBatch0037 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0041 ProofBatch0080 ProofBatch0072 ProofBatch0007 ProofBatch0030 ProofBatch0019 ProofBatch0027 ProofBatch0003 ProofBatch0011 ProofBatch0012 ProofBatch0045 ProofBatch0010 ProofBatch0033 ProofBatch0068 ProofBatch0025 ProofBatch0031 ProofBatch0028 ProofBatch0069 ProofBatch0070 ProofBatch0061 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0066 ProofBatch0065 ProofBatch0060 ProofBatch0020 ProofBatch0067 ProofBatch0076 ProofBatch0077 ProofBatch0078 ProofBatch0079 ProofBatch0084 ProofBatch0062 ProofBatch0082 ProofBatch0081 ProofBatch0083 ProofBatch0085 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module QabV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qbvt QbGW Qbvu Q4w QDZ QbVQ QbGZ QX5 Qn2 QbdJ Qawr QbQb Qaw QfB Qas QaQ QG Qaf QJ Qa9 Qdb QT QN QU Qdv Qaz Qan.
Open Scope N_scope.

Import QdO Qae QaS QY QbVR QahH QiI QbK QbfB Qai1 Qaw Qar Qjd Qbl Qa2 QaD Qbe Qhv Qam Qad Qbj QtS Qxj QdI QaH QaK QaJ Qan Qaa QQ Qcq.

Lemma catalog_warm_row {F}(e:state 64 F)bs tx msg fence first owns child:
runtime_tables_owning e bs tx msg fence first owns ->message_warm_handle e child msg ->
exists hp row,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\active_child e child /\gas_cell e child 168=Word(table_address row) /\
reusable_instance_ready e hp row /\apart_from owns row.
Proof.
intros Cat(tab & Ev & Slot & Cell).
pose proof Cat as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre & item & post & Eq & ((Dom & Field) & _)).
change(gas_cell e msg 152=Word(table_address item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:runtime_catalog_slot e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(catalog_slot_row e bs tx msg fence first owns tab Cat Member)as(hp & row & H & Max & <- & Ready & Apart).
exists hp,row;auto 8.
Qed.
End QabV.

Module QHF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import Qaz QbZ QdY Qap.
Import QbI Qas Qd7 QgA QjV Qho QiB QdC QbT Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaa Qaf.
Import Qby QhU Qdf QjX Qds.
Import QT Qb2 QaE Qfw QQ Qab Qg6 Qac Qhq QN.

Import Qio.
Import QuW QF9 QfF Qtb.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj Qcw QaJ Qbw QaR Qa2 Qbe Qad QaG Qam QaD Qdt QY QU Qae QtV Qk8 Qwh.
Import QV0 Qn6 QdH QiP Qdu Qbd QxQ Qdh.
Import QHK Qdl.
Import Qaj QZ Qbj.
Import Qep QaaV.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qan Qa9 QFg Qqk Qa4 QaW QmU Qi2 QkS Qbo QbH Qagh QG Qah ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf QJ QaX Qat QaaA.
Import QNf QBJ.
Import Qb8 Qa3 QbK Qbi QJM.

Import Qcq Qar.
Import Qef QaH Qcn.
Import Qabe Q58 Q0l QTw QaQ Qaw QDZ Qb0 Qhy Qkw QbW.
Import Q4w QabV QiI.
Open Scope N_scope.

Lemma warm_heap_unique {F}(s:state 64 F)(a b:word 64):heap_ptr_at s a ->heap_ptr_at s b ->a=b.
Proof. unfold heap_ptr_at;intros A B;rewrite A in B;injection B as E;exact E. Qed.





 
End QHF.

Module QanH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import Qaz QbZ QdY Qap.
Import QbI Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaf.
Import Qby QhU QjX Qds.
Import Qaw Qb2 QaE Qfw Qab Qg6 Qhq.

Import Qio.
Import QuW QF9.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj QaH QaQ QaR Qa2 Qbe Qef Qdt Qwh.
Import QV0 Qn6 QdH QiP Qdu Qbd QxQ Qdh.
Import QHK Qdl.
Import Qbj.
Import Qhy.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qan Qa9 QFg Qqk Qa4 QaW QmU Qi2 QkS Qbo QbH Qagh QG ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf QaX.
Import Q58 QNf.
Import Qb8 Qa3 QbK QJM.

Import Qcq Qar.
Import QN QT QU QaT QaI Qi3 Qa6 Qhz.
Import Qoq QDd Qat QQ Qad Qae Qa8 QlC Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QJ Qbx Qac.
Import Qgc QaJ Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QMk.

Import Q4U QqN.
Import Qi7 QNI Qaa.
Import QtV QJb QIR Qam.
Import Qva QQC.
Import Qlk QTi Q1o.
Import Qk8.
Import Qaa9 QTE.

Import Q8z QZm.
Import Qads Q8R Qadt.
Import Qafp QaeT Qaep Qafq.
Import QafC QafT QafU QafV Qtj Qd4 Qah.
Import Qafr Qadr Qafb Qqa QabS.
Import QiB Qapo.
Import Qaqw Qaqf QcP Qag.
Import Qre Qcw QfF Qtb.
Import Qall QBJ Qep QaaV.
Import Qabe Qdf QaaA QbW Qbi.
Open Scope N_scope.

 
Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=
lo<=w2n b /\w2n b+n<=w2n hp /\(X b n \/(n=8 /\exists p k,X p k /\contained_word p k b)).

Lemma band_region_wide X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_ & _ & [Xb|(-> & _)])W;[exact Xb|lia]. Qed.

 
Lemma read_covered_scan_project {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(band_region_wide X lo hp b len(DirCover b len P)).
exact(proj1(proj2(directory_piece_bounds t h0 dir parts records zones Dir b len P))).
Qed.

 
Lemma covers_lookup_project {F}(t:state 64 F)bs tx msg owns X lo hp:
covers_runtime_lookup t bs tx msg owns(band_region X lo hp) ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b & len & (_ & _ & [Xb|(-> & p & k & Xp & Cp)]) & Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold contained_word in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.

 
Lemma index_cover_project {F}(t:state 64 F)top X lo hp:
named_builder_index_covered t top(band_region X lo hp) ->named_builder_index_covered t top X.
Proof.
intros C ix N R b len S;apply(band_region_wide X lo hp b len(C ix N R b len S)).
destruct(fresh_instance_is_reusable t top ix R)as(Bi & Wi & Si & Ri).
exact(proj1(proj2(reusable_table_contents_segments t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End QanH.

Module QHz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QalN QdI QMS QPr QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qla QbF Qaz QLr QyI QdK Qdg QtI Qh2 Qaj Qa7 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q1y Qas Qaw QaH Qbi QajV Qcr Qe9 QaqP Qkq Qam Qar QaR Qa2 Qbj QbK Qad QY QaX QZ QaJ QU Qbl QiX Qbe Qbw QaG.
Import lemmas.
Import QazV QZ5 Qnz Qqt QTb QEm.
Import QL4 Qaxt QfB Qbd QbT QbH QbI Qas QZ Qdq.
Import alignment.
Import Qkq Qjd Qg2 Qej Qo0 QZ5.
Import SourceSemantics Parameters.
Import QaD Qae QcS Qah Qtj.
Import QasZ Qakn Qauk Qaw7 QatN Qhy Quj QlH QnG Ql2 Qdu.
Import QaDh.
Import QbE Qasm Qby Qd4 QcQ.
Lemma reusable_segment_above_address {F}(s:state 64 F)hp r b n:
reusable_instance_ready s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & z & live & slots & Lay & _) Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem code_lookup_preserves_slab_storage_index {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
(forall b n,instance_segments ix b n ->w2n dir<=w2n b /\ w2n b+n<=w2n buf) ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->
w2n buf<=w2n(load_table(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address ix)) /\ instance_ready t top ix /\
forall b n a,instance_segments ix b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros owns M Sk (Runtime & h & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Rest) P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr as <-.
set(spec:=Build_record_table 40 52 56 8).
destruct(row_binding_member s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart(block_key_address bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply QfB.active_key_region) S);unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx _ q rv M P A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as((top & Hp & Al & Grow) & _ & Keep).
assert(Addr:load_table(memory s)tx 40=table_address q).
{ unfold load_table;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(table_address q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,instance_segments ix b n ->contained_word b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b n S)as(Lo & Size & End).
destruct(Span b n S)as(Left & Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(reusable_segment_above_address s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(body,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- destruct Ready as(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes ix)_ Live (proj1 Grow) Width eq_refl (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Words).
Qed.
End QHz.

Module QanS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import Qaz QbZ QdY Qap.
Import QbI Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaf.
Import Qby QhU QjX.
Import Qaw Qb2 QaE Qfw Qab Qg6 Qhq.

Import Qio.
Import QuW QF9.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj QaH QaQ QaR Qa2 Qbe Qef Qdt Qwh.
Import QV0 Qn6 QdH QiP Qdu Qbd QxQ Qdh.
Import QHK Qdl.
Import Qbj.
Import Qhy.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qan Qa9 QFg Qqk Qa4 QaW QmU Qi2 QkS Qbo QbH Qagh QG ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf QaX.
Import Q58 QNf.
Import Qb8 Qa3 QJM.

Import Qcq Qar.
Import QN QT QU QaT QaI Qi3 Qa6 Qhz.
Import Qoq QDd Qat QQ Qad Qae Qa8 QlC Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QJ Qbx Qac.
Import Qgc QaJ Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QMk.

Import Q4U QqN.
Import Qi7 QNI Qaa.
Import QtV QJb QIR Qam.
Import Qva QQC.
Import Qlk QTi Q1o.
Import Qk8.
Import Qaa9 QTE.

Import Q8z QZm.
Import Qads Q8R Qadt.
Import Qafp QaeT Qaep Qafq.
Import QafC QafT QafU QafV Qtj Qd4 Qah.
Import Qafr Qadr Qafb Qqa QabS.
Import QiB Qapo.
Import Qaqw Qaqf QcP Qag.
Import Qre Qcw QfF Qtb.
Import Qall QBJ Qep QaaV.
Import Qdf QaaA QbW Qbi.
Import QanH Qabe QHF Qds QHz QbK.
Open Scope N_scope.

 
Theorem registered_scan_band_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
index_message_separation s msg ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->named_builder_index_covered s hp X ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->
lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\index_message_separation t msg /\
covers_runtime_lookup t bs tx msg owns X /\named_builder_index_covered t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->lo<=w2n b).
{ pose proof RC as(_ & h0 & parts & records & zones & old & fresh & index & H0 & _ & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _).
pose proof(warm_heap_unique s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(reusable_address_unique s hp hp index ix(fresh_instance_is_reusable s hp index Ready)(fresh_instance_is_reusable s hp ix R)Ea)as Ei;subst ix.
pose proof(reusable_segment_above_address s hp index b len(fresh_instance_is_reusable s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & Bl & Tl & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
pose proof(warm_heap_unique s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(catalog_read_piece_floor s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(directory_piece_bounds s hp dir parts records zones Dir b len P))). }
assert(CovY:covers_runtime_lookup s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(warm_heap_unique s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b & len & Xb & Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La & Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold contained_word;lia. }
assert(IxY:named_builder_index_covered s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(fresh_instance_is_reusable s hp ix R)as(Bi & Wi & Si & Ri).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a(Lb & Hb & _)Ca;unfold contained_word in Ca;apply Band;lia. }
destruct(registered_scan_index_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y
M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt & Ixt & Covt & IxCt).
split;[exact(read_covered_scan_project t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(covers_lookup_project t bs tx msg owns X lo hp Covt).
- exact(index_cover_project t top X lo hp IxCt).
Qed.
End QanS.

Module QY0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import QbZ QdY Qap.
Import QbI Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaf.
Import Qby QhU QjX.
Import Qb2 QaE Qfw Qab Qg6 Qhq.

Import Qio.
Import QuW QF9.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj Qef Qdt Qwh.
Import QV0 Qn6 QdH QiP Qdu Qbd QxQ.
Import QHK Qdl.
Import Qbj.
Import Qhy.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qan Qa9 QFg Qqk Qa4 QaW QmU Qi2 QkS Qbo QbH Qagh QG ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf.
Import Q58 QNf.
Import QbK QJM.


Import QN QT QU QaT QaI Qi3 Qa6 Qhz.
Import Qoq QDd Qat QQ QlC Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QJ Qbx Qac.
Import Qgc Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QMk.

Import Q4U QqN.
Import Qi7 QNI Qaa.
Import QtV QJb QIR.
Import Qva QQC.
Import Qlk QTi Q1o.
Import Qk8.
Import Qaa9 QTE.

Import Q8z QZm.
Import Qads Q8R Qadt.
Import Qafp QaeT Qaep Qafq.
Import QafC QafT QafU QafV Qtj Qd4 Qah.
Import Qafr Qadr Qafb Qqa QabS.
Import QiB Qapo.
Import Qaqw Qaqf QcP Qag.
Import Qre Qcw QfF Qtb.
Import Qall QBJ Qep QaaV.
Import Qdf QaaA QbW.
Import QanH Qabe Qds.
Import QfB Qaz Qa8 Qi9.
Import Qaw Qa3 Qb8 Qa2 Qam Qar QaH QaJ Qad QaX Qcq Qbe QaR Qae.
Import QanS Qni Qdh Qbi QHF QaQ.
Open Scope N_scope.

 
Lemma lookup_cells_above_block {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h & os & fs & ws & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & _).
pose proof(warm_heap_unique s h hp Ptr H)as E;subst h.
unfold lookup_layout_cell in At;destruct At as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1 G r I)as(R & Ap).
pose proof(table_segment_above_prefix s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi & Wi & Si & Ri).
destruct(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len Seg)as(_ & _ & Hb).
lia.
Qed.
End QY0.

Module Qadg.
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
Import QT QN Qaa QJ QQz Qjg.
Import Qm1 Qp8 Q2t.
Import QpH.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Qan Quw Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qjg.

Import QlG QeE QdD.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc.
Import QBh QAe Qvo Qjk Qbh QBI Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp QgW.
Import QFF QBc QFa Qa9 QzG QCh QB5 QCq QAN.
Import QxG.


Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb QuF QFb QaA Qws.
Import QE7.
Import Qs3 QzD QsA.
Import QFX QyG.
Import QGA.
Import Qh3.
Import Qyh.
Import QC3 QzR.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QGL.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qh4.
Import QH8 QHo QHb QG7 QoG.
Import Qdl Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qrh Qtc QnM QiL QaE.

Import Qcn.

Import Qbk.

Import Qht Qc6 QbE Qaq.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import Qaz QbZ QdY Qap.
Import QdH QbI Qas Qd7 QgA QbW QbK Qar Qbj QjV Qho Qdu QiB QdC QbT Qlg QiM Qd3.
Import QrN.
Import QaJ Qh4 Quo QiX QET Qaa Qaf QaD QaG Qbw.
Import Qby QhU Qdf Qcw QjX Qds.
Import Qaw QY QT QU Qb2 QZ QaE Qfw QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.
Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QxQ.

Import QBJ Qhy.
Import Qpy Qp8 Qm1 Qa4.
Open Scope N_scope.

Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(function_body guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma warm_avoids_error {F}:@avoids_evm_error F(function_body guestFn_warm_address).
Proof. exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 11)_ warm_cannot_raise_evm). Qed.
 
Lemma warm_finish_returns {F}(s t:state 64 F)o:code s=guest_table ->
evaluate(function_body guestFn_warm_address,s)=(o,t) ->finish_or_error o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with
|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity
|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(warm_avoids_error s t x C E)
end.
Qed.
End Qadg.

Module Qaul.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import Qaz QbZ QdY Qap.
Import Qas Qd7 QgA QjV Qho QiB QdC Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaa Qaf.
Import Qby QhU Qdf QjX Qds.
Import Qb2 QaE Qfw Qab Qg6 Qac Qhq.

Import Qio.
Import QuW QF9 QfF Qtb.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj Qcw QaJ Qbw QaR Qa2 Qad QaG QaD Qdt Qae QtV Qk8 Qwh.
Import QV0 Qn6 QdH QiP Qdu QxQ Qdh.
Import QHK Qdl.
Import Qbj.
Import Qep QaaV.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qa9 QFg Qqk QaW QmU Qi2 QkS Qbo Qagh QG Qah ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf QJ QaaA.
Import QNf QBJ.
Import Qa3 QbK Qbi QJM.

Import Qcq Qar.
Import Qef Qcn.
Import Qabe Q0l QaQ QDZ Qb0 Qhy Qkw QbW.

Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.
Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QgP Qax QgO QgR QaM QfG.
Import QsF Qsv.
Import Qadg QTw QMz QZ Q4w QabV QiI Qa4.
Import QGl Qaw.
Import QaX Qey Qgx QbH.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qcb Qb6 Qia.
Import Qfy.
Import Qx5 Qou Qhw.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import Qf7 Qaq.
Import QHF Q58 QaH Qc6 Qpb QbE.
Open Scope N_scope.

Lemma warm_msg_first_row_bytes {F}(s:state 64 F)(msg:word 64) wl:
List.Forall2(represents_block_row s msg)Qaw.message_access_rows wl ->
exists w1,List.In w1 wl /\gas_cell s msg 152=Word(table_address w1) /\table_bytes w1=20.
Proof.
intros W;unfold Qaw.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.

 
Lemma warm_slot_word {F}(s t:state 64 F)(child:word 64)ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,gas_cell s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & _ & Etab & _).
exists tab;exact(load_glob_w s _ child 168 tab Ev Etab).
Qed.

 
Lemma warm_row_at_call {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->
exists r,gas_cell s msg 152=Word(table_address r) /\gas_cell s child 168=Word(table_address r) /\table_bytes r<=24 /\
forall hp,heap_ptr_at s hp ->truncate_row s hp r.
Proof.
intros M Ev Run(RM & (L168 & _) & W152 & _).
destruct(warm_slot_word s t child ret M Ev Run)as(tab & Wt).
destruct W152 as(h1 & r & G152 & Tr1).
assert(Et:tab=table_address r).
{ unfold load_table in L168;unfold gas_cell in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0 & old & fresh & warm & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & G & _ & _).
destruct(warm_msg_first_row_bytes s msg warm Wl)as(w1 & Iw & Ew1 & Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:table_address w1=table_address r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(reusable_address_unique s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(warm_heap_unique s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End Qaul.

Module QavD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import Qaz QbZ QdY Qap.
Import Qas Qd7 QgA QjV Qho QiB QdC Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaa Qaf.
Import Qby QhU Qdf QjX Qds.
Import Qb2 QaE Qfw Qab Qg6 Qac Qhq.

Import Qio.
Import QuW QF9 QfF Qtb.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj Qcw QaJ Qbw QaR Qa2 Qad QaG QaD Qdt Qae QtV Qk8 Qwh.
Import QV0 Qn6 QdH QiP Qdu QxQ Qdh.
Import QHK Qdl.
Import Qbj.
Import Qep QaaV.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qa9 QFg Qqk QaW QmU Qi2 QkS Qbo Qagh QG Qah ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf QJ QaaA.
Import QNf QBJ.
Import Qa3 QbK Qbi QJM.

Import Qcq Qar.
Import Qef Qcn.
Import Qabe Q0l QaQ QDZ Qb0 Qhy Qkw QbW.

Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.
Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QgP Qax QgO QgR QaM QfG.
Import QsF Qsv.
Import QTw QMz QZ Q4w QabV QiI Qa4.
Import QGl Qaw.
Import QaX Qey Qgx QbH.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qcb Qb6 Qia.
Import Qfy.
Import Qx5 Qou Qhw.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import Qf7 Qaq.
Import QHF Q58 QaH Qc6 Qpb QbE.
Import Qaul Qadg.
Open Scope N_scope.

 
Lemma warm_key_word {F}(s t:state 64 F)ret:
mapped s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,has_word s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & _).
exists kw;cbn[eval lookup_kvar]in Ek;unfold has_word;exact Ek.
Qed.

 
End QavD.

Module Qaks.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q97 QahG QLv QaaY QaiN Qn2 Qbw Qae1 QUy Qxj Qbp Qad Qae Qlp Qdv QG Qaa Qaf QJ Qan Qa9 Q7C QdR QU Qay Qbc Qdb QxA QzM QP7 QQ QN QT Qab Qav Qak.
Import extra.
Import Qau Qagk QanF QtS QX5.
Import Qcj Qag1 QalP Qhv Qbj Qar Qam Qg5 QaX.
Import QaoU Qamx Qaea QXF QaeL Qcc Qjx QeX Qmf Qag Qac QbC Qbg QbP.
Import Qbo Qanl QmH Qnh Qvn Qah Qcm QcO QZ Qb5 QPf Qvk.
Import QanG QxW Qb0 QGu QY Qcq.
Import QYm QalQ Q8T QalD QahH.
Import QcT Qaxy Qaw9 Qam3 Qawo Qawp Qawq QawN QawO Qa4 QFL Qap Qie QgV Qjr QmK QcK Qgh QaN Qr8 QQw.
Import Qaer.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatu.
Import alignment.
Import QadW Qa0 Qaoi.
Import Qarh QKL Qx6 Qbm QbX QaV Qtu Qcp.
Import Qyg Qaue Qaqx.
Import Qauz Qyk.
Import QavB QavY Qjv.
Import QavZ Qawk.
Import Qawj QavA.
Import Qaxz QaxA QawL QyR Qyw Qaw6 QcT QhN Qdg QavX Qvb Qr8 QjT Qpy Qjw Qp8.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdb QU QY.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.
Import Qiu QmK QG QcH Qap Qak Qie QbU Qjr QgV.
Import QeX Qmf Qvk Qag Qa4 QbC Q5R QavC QatP Qam3 QtB Qbo.
Import Qanm Qaw9 Qawo Qawp.
Open Scope N_scope.

 
Theorem recovery_cell_frame {F}(start en:state 64 F) cell ws:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->w2n ws+640<=w2n cell ->
(forall p z,reached recovery_body en p z ->FLOOKUP(globals z)workspace_key=Some(ValWord ws)) ->
forall out t,evaluate(recovery_body,en)=(out,t) ->launch_flow out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(path_code _ _(proj1 M)_ _ Full)as C.
eapply(recovery_older_cells start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+ exact(recovery_header_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+ destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
* exact(recovery_bytes_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
* destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(recovery_nonce_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++ exact(recovery_scalar_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++ assert(Id:f=strlit "secp256k1_recover").
{ unfold recovery_pending in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(recovery_curve_older_word start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End Qaks.

Module QaoV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaH Qaw Qc6 QbE Qam QaQ Qar QaR QaJ QY QaX Qbi QbT Qbd Qbl.
Open Scope N_scope.
Theorem linked_warm_tables_above_block {F}(s:state 64 F)bs tx msg fence first owns child:
runtime_tables_owning s bs tx msg fence first owns ->owns (n2w 88)(w2n bs+80-88) ->child_message_links s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds) Low (Ac & St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with reusable_instance_group _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(table_address r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base & _) & Apart).
specialize(Apart _ _ _ _ Low (or_introl(conj eq_refl eq_refl))).
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off [->| ->];[rewrite Ac|rewrite St];unfold load_table;unfold gas_cell in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];
apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary runtime_warm_tables_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros Tables Links;apply(linked_warm_tables_above_block s bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End QaoV.

Module Q1J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQZ Qbg QZ QaK Qac Qaa Qae QGQ Qa4 QYf QmH Qjx Qbp Qag Qcc Qd2 QkW QeX Qbt QG5 QbC Qca Qaq Qff QaC QaI Qaj QY QU Qcm Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbG QcD Qc0 Qao.
Import QZo QG8 Qkw QdI Qep QaQ QgM Qfm Qam Qe0 QtR Qnh QKR Qakm QdO QeL Q5l Qhv Qby QgC QaW Qad Qbj Qa2 QBM QBN.
Import Qo8 QasI.
Import QasY Q6i QaqQ.
Import Qa8 Qhu Qbl.
Import Base.
Import words.
Import Qgb QaM.
Import QaL Qab QaaX.
Import QkP Qan Qah ProtectedGlobal Qbh Qbu Qbp Qcc QG Qae Qat QsH QcX QU Qjp Qac QQ Qak Qaf.
Import QN QT Qao QaW Qes Qaus Qbx QaA Qad QZ Qaa QJ QbP.
Import alignment.
Import QyX QQw.
Open Scope N_scope.

Example recovery_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 8)recovery_body)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma recovery_names_kept {F}(e t:state 64 F)o:
code e=guest_table ->evaluate(recovery_body,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)recovery_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 8)recovery_body Check e t o C Run).
Qed.

Import Qb8 Qa3.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT.
Import Qxb Qa2 QbI.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import panSem.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import QN QT Qae QQ Qag Qac QJ QGu QQF Qkq Qar QjT QaA Qf3 QY QU QtD.
Import Qht Qd1.
Import Qbd.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 QbE Qaq Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp QZ Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qht Qab QAN.
Import QxG Qac.
Import Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt Qbe.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM QaH.
Import Qr0 Q7y QG4 Qam Qar Qad Qdh Qbi Qrh Qtc QnM QiL QaE.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import QbZ QdY Qap.
Import QbI Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaf.
Import Qby QhU QjX.
Import Qb2 QaE Qfw Qab Qg6 Qhq.

Import Qio.
Import QuW QF9.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj Qdt Qwh.
Import QV0 Qn6 QdH QiP Qdu Qbd QxQ.
Import Qdl.
Import Qbj.
Import Qhy.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qan Qa9 QFg Qqk Qa4 QaW QmU Qi2 QkS Qbo QbH Qagh QG ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf.
Import Q58 QNf.
Import QJM.


Import QN QT QU QaT QaI Qi3 Qa6 Qhz.
Import Qoq QDd Qat QQ QlC Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QJ Qbx Qac.
Import Qgc Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QMk.

Import Q4U QqN.
Import Qi7 QNI Qaa.
Import QtV QJb QIR.
Import Qva QQC.
Import Qlk QTi Q1o.
Import Qk8.
Import Qaa9 QTE.

Import Q8z QZm.
Import Qads Q8R Qadt.
Import Qafp QaeT Qaep Qafq.
Import QafC QafT QafU QafV Qtj Qd4 Qah.
Import Qafr Qadr Qafb Qqa QabS.
Import QiB Qapo.
Import Qaqw Qaqf QcP Qag.
Import Qre Qcw QfF Qtb.
Import Qall QBJ Qep QaaV.
Import Qdf QaaA QbW.
Import QanH Qabe Qds.
Import QfB Qaz Qa8 Qi9.
Import Qaw Qa3 Qb8 Qa2 Qam Qar QaH Qad QaX Qcq Qbe QaR Qae.
Import QanS Qdh Qbi QaQ.
Import QbK QaJ Qef.
Import QMz QY0 QHK Qni Qpb Qb0 QHF.

 
Lemma runtime_message_band {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(hp stop:word 64):
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros RM H Ht A Sp Gb Gt D B Band.
change(runtime_tables_owning s bs tx msg fence first(message_table_regions bs pl rows n bo arr tx log builder fence first))in RM.
change(runtime_tables_owning t bs tx msg fence first(message_table_regions bs pl rows n bo arr tx log builder fence first)).
destruct(runtime_group_snapshot s bs tx msg fence first hp _ RM H)as(old & fresh & warm & Bl & Tl & Wl & G & Fr).
apply(Fr t stop Ht A Sp Gb Gt D B).
intros a C;destruct(lookup_cells_above_block s bs tx msg fence first hp _ old fresh warm RM
(message_prefix_region bs pl rows n bo arr tx log builder fence first)H G a C)as(Lo & Hi).
exact(Band a Lo Hi).
Qed.

 
Lemma warm_links_band_x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
warm_link_at t msg 152 /\warm_link_at t msg 160.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & W & G & Unique & Bounds)Ptr L1 L2 Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp)as HL.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,gas_cell s msg off=Word(table_address r) ->(off=152 \/off=160) ->
warm_link_at s msg off ->warm_link_at t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready & Ap).
pose proof(conj Ready(warm_link_instance s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold gas_cell in *;rewrite Keep;[exact Sr| |];rewrite frame_slot_offset by(destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(truncate_row_segments s t hp r T Dom Byte).
intros b0 len cell Seg(C1 & C2);pose proof(row_segments_below s hp r b0 len T Seg)as Hb.
pose proof(table_segment_above_prefix s hp r bs b0 len Ready Seg
(Ap _ _ b0 len(message_prefix_region bs pl rows n bo arr tx log builder fence first)Seg))as Lb.
apply Keep;lia. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
End Q1J.

Module QaaZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGu QQF Qkq Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Import Qht Qh3 Qd1.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import words.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import QbZ QdY.
Import QbI Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaf.
Import Qby QhU QjX.
Import Qb2 QaE Qfw Qab Qg6 Qhq.

Import Qio.
Import QuW QF9.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj Qef Qdt Qwh.
Import QV0 Qn6 QdH QiP Qdu Qbd QxQ.
Import QHK Qdl.

Import Qhy.
Import Q8C Qag2 QadM QUQ QPl QabL Q5r Qxj Qan Qa9 QFg Qa4 QaW QkS Qbo Qagh ProtectedGlobal Qbh Qao Qg4 Qhv QQS.
Import Q58 QNf.
Import QbK QJM.


Import QaT QaI Qi3 Qa6 Qhz.
Import Qoq QDd QlC Qau QaB.
Import QHv.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP Qaj.
Import Qqq.
Import Qgc Qfi.
Import QLe QcL.
Import QKH QMk.

Import Q4U QqN.
Import QNI Qaa.
Import QtV QJb QIR.
Import Qva QQC.
Import Qlk QTi Q1o.
Import Qk8.
Import Qaa9 QTE.

Import Q8z QZm.
Import Qads Q8R Qadt.
Import Qafp QaeT Qaep Qafq.
Import QafC QafT QafU QafV Qtj Qd4.
Import Qafr Qadr Qafb Qqa QabS.
Import QiB Qapo.
Import Qaqw Qaqf QcP Qag.
Import Qre Qcw QfF Qtb.
Import Qall QBJ Qep QaaV.
Import Qdf QaaA QbW.
Import QanH Qabe Qds.
Import QfB Qaz Qa8.
Import Qaw Qa3 Qb8 Qa2 QaH Qbe.
Import Qni Qdh Qbi QHF QaQ.
Import QN QT QJ QG QQ Qdq Qbw Qeb Qad Qae Qac QU QZ QY.
Import QcF Qe7 Qfp Qgf QhE Qt1 QcO.
Import Qe9 Qcr QaC QmU QmE QeN.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import Qah Qqk.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy.
Import QRR QWz.
Import Q2W Qg5 Qi7.
Import QcS Qcf Qej QcE QaD.
Import QaX.
Import Qgx.
Import Qi9 QaJ Qb9.
Import Qar.
Import QY0 QanS QDZ Qcq Qbj QtS.
Open Scope N_scope.

 
Theorem authorization_layout_band_frame {F}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s(fun _ _=>False) ->
index_message_separation s msg ->mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t(fun _ _=>False) /\
index_message_separation t msg.
Proof.
intros(h & a0 & b0 & X & H0 & A0 & Cap0 & Gr & Bound & Prefix & Cover & Dir & Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(warm_heap_unique s h hp H0 H)as E;subst h.
destruct(registered_scan_band_frame s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo
M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt & Ixt & Covt & IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(group_data_frame s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(instance_span s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb & Hb).
assert(Ra:w2n written<=w2n(table_address r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold contained_word in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L & Sz & En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QaaZ.

Module Qay5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbF Qah Qay QaV Qce Qbb Qbr QQ Qaf QJ Qaa QG Qbv Qch QdV Qad.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qaer Q97 QLv QDZ Q4w QatQ QtS Qxj QX5 Qhv Q8T Qn2 Q6j QfB QaQ QaE QfL Qaz QbX Qcd Qzt Qa9 Qa7 Qaw Qam Qar Qas.
Import Qaxa Qdv.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qau Qao Qa1 Qag QQ.
Import Qaa QbJ Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QZ Qap Qdd.
Import QcN QsO QhN QcT QdZ Qbr QaV QdV Qbm QaA.
Import Qc2 QaU.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QtS QxW Qcq Qar Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QY QQ QJ QGu Qb0 Qbw Qa4 QpB QNM Qay QN QT.
Import extra.
Import QN QT Qae QQ QJ QGu QQF Qkq QjT Qf3 QY QU QtD.
Import Qht Qd1.
Import Qb8 Qa3.
Import Qbw.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN.
Import QxG Qac.
Import QbT Qbd.
Import QaQ QbK.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM.
Import Qr0 Q7y QG4 Qar Qad Qdh Qrh Qtc QnM QiL QaE.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import Qaz QbZ QdY Qap.
Import Qas Qd7 QgA QjV Qho QiB QdC Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaa Qaf.
Import Qby QhU Qdf QjX Qds.
Import Qb2 QaE Qfw Qab Qg6 Qac Qhq.

Import Qio.
Import QuW QF9 QfF Qtb.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj Qcw QaJ Qbw QaR Qa2 Qad QaG QaD Qdt Qae QtV Qk8 Qwh.
Import QV0 Qn6 QdH QiP Qdu QxQ Qdh.
Import QHK Qdl.
Import Qbj.
Import Qep QaaV.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qa9 QFg Qqk QaW QmU Qi2 QkS Qbo Qagh QG Qah ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf QJ QaaA.
Import QNf QBJ.
Import Qa3 QbK Qbi QJM.

Import Qcq Qar.
Import Qef Qcn.
Import Qabe Q0l QaQ QDZ Qb0 Qhy Qkw QbW.

Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.
Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QgP Qax QgO QgR QaM QfG.
Import QsF Qsv.
Import QTw QMz QZ Q4w QabV QiI Qa4.
Import QGl Qaw.
Import QaX Qey Qgx QbH.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qcb Qb6 Qia.
Import Qfy.
Import Qx5 Qou Qhw.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import Qf7 Qaq.
Import QHF Q58 QaH Qc6 Qpb QbE.
Import Qaul Qadg.

Import Qls.
Import QFg Qub Qaqk.
Import Q8f QaB QaZ QOa Qme Qn5 QbH.
Import QbN QaqD QCb Qath.
Import QdO.
Import Qgb.
Import QaL QaaX.
Import QkP ProtectedGlobal Qbh Qbu QsH Qjp.
Import QaW Qaus Qbx QaA.
Import QavD Qaul Qar5 QNf QJM.
Import Q97 QahG QLv QaaY QaiN Qn2 Qbw Qae1 QUy Qxj Qbp Qlp QP7 Qav.
Import Qagk QanF QtS QX5.
Import Qag1 QalP Qhv Qbj Qg5.
Import QaoU Qamx Qaea QXF QaeL Qcc Qjx Qac Qbg.
Import Qanl QmH Qnh Qvn Qah Qcm QcO Qb5 QPf.
Import QanG QxW Qb0 QGu Qcq.
Import QYm QalQ Q8T QalD QahH.
Import Qaxy Qawq QawN QawO Qgh.
Import Qaer.
Import Qau QcX Qes QbP Qa1 Qbq Qatu.
Import QadW Qa0 Qaoi.
Import Qarh QKL Qx6 Qbm QbX QaV Qtu Qcp.
Import Qyg Qaue Qaqx.
Import Qauz Qyk.
Import QavB QavY Qjv.
Import QavZ Qawk.
Import Qawj QavA.
Import Qaxz QaxA QawL QyR Qyw Qaw6 QhN Qdg QavX Qvb Qr8 QjT Qpy Qjw Qp8.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ QU.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.
Import Qiu QmK QG QcH Qap Qak Qie QbU Qjr QgV.
Import QeX Qmf Qvk Qag Qa4 QbC Q5R QavC QatP Qam3 QtB Qbo.
Import Qanm Qaw9 Qawo Qawp.
Import QaH Qaw Qam QaQ Qar QaR QaJ QY QaX QbT Qbd Qbl.
Import Qaks QaoV Qc6 QbE Qc2 QcN Qdd QcT Qbr Qzt QPl Qdb Qbi QHF.
Local Opaque before_cut.
Open Scope N_scope.

Example deleg_after_initialization:
before_cut tail_marker ProofBatch0086.Qzt.journal_entry_mark ProofBatch0086.Qzt.before_journal_name deleg_body=false.
Proof. Local Transparent before_cut. vm_compute;reflexivity. Qed.

 
Theorem deleg_attempt_floors input ctxt s0 k(callD:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body callD ->
exists st(bs ws:word 64),reached QG.entry_call start initialized_attempt_tail st /\reached initialized_attempt_tail st deleg_body callD /\
w2n ws+640<=w2n bs /\w2n sponge_frontier<=w2n bs /\
forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qzt.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good deleg_after_initialization Root)as(q & st & Q & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(bs & ws & B & W & Room).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & _ & _ & (bs' & tab & B' & _ & Sp & _)).
rewrite B in B';injection B' as <-.
pose proof(path_code _ _ C _ _ Visit)as Cs.
exists st,bs,ws;split;[exact Visit|split;[exact From|split;[exact Room|split;[exact Sp|]]]].
intros p u R;split.
- rewrite(proj2(reached_keeps_key _ _(proj1 Qdd.block_pointer_after_init)_ st _ u Cs(proj2 Qdd.block_pointer_after_init)R));exact B.
- rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st _ u Cs eq_refl R));exact W.
Qed.

 
Theorem capture_warm_header_keep {F}(start st s z:state 64 F)(bs ws:word 64) body1 ls1 rt1 rv
bsR pl rows n bo arr tx log builder msg fence first child:
mapped start ->base_addr start=n2w sourceBase ->
w2n ws+640<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)workspace_key=Some(ValWord ws)) ->
reached initialized_attempt_tail st capture_authority s ->reached QG.entry_call start capture_authority s ->
prep_links s bsR pl rows n bo arr tx log builder msg fence first child ->
QJ.entry_call s(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->
forall hp r0,heap_ptr_at s hp ->truncate_row s hp r0 ->gas_cell s msg 152=Word(table_address r0) ->unchanged_index_header s z(table_address r0).
Proof.
intros M Base Room Sp Keys Rs Rstart PL Enr Er hp r0 H Tr S0 c Cc.
pose proof(path_code _ _(proj1 M)_ _ Rstart)as Cs.
pose proof(entry_body _ _ _ _ _ _ Cs Enr)as Id;change(body1=recovery_body)in Id;subst body1.
assert(Rec:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(split;reflexivity).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rstart Rec Enr)as Re1.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rs Rec Enr)as Re1st.
destruct PL as(RM & Links & _).
pose proof RM as(h0 & _ & _ & _ & H0 & _ & Lim & _ & _ & _ & _ & _ & Gbs & _).
assert(Eb:bsR=bs).
{ pose proof(proj1(Keys _ _ Rs))as Kb;rewrite Gbs in Kb;injection Kb as E;exact E. }
subst bsR.
pose proof(runtime_warm_tables_above_block s bs pl rows n bo arr tx log builder msg fence first child RM Links 168(or_introl eq_refl))as Above.
assert(La:load_table(memory s)child 168=table_address r0).
{ rewrite(proj1 Links);unfold load_table;unfold gas_cell in S0;rewrite S0;reflexivity. }
rewrite La in Above.
pose proof(warm_heap_unique s hp h0 H H0)as E0;subst h0.
destruct(proj1 Tr)as(Bi & Wi & Si & Ri).
destruct(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si(table_address r0)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
destruct Cc as(Lo & Hi).
change(memory z c=memory(set_locals ls1(dec_clock s))c).
assert(Cl:w2n c+8<=w2n hp)by lia.
assert(Cs1:w2n sponge_frontier<=w2n c)by lia.
assert(Cw:w2n ws+640<=w2n c)by lia.
exact(recovery_cell_frame start(set_locals ls1(dec_clock s))c ws M Base Re1
(ex_intro _ hp(conj H(conj Cl Lim)))Cs1 Cw
(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Re1st R)))_ z Er I).
Qed.
End Qay5.

Module QaGP.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qan QgG Qbb Qoa Qpf Qp9 Qhe Qcb QZ Qc8 Qa8 QaG Qf0.
Import Qwr QIZ QvU Qi4 QhY Qah ProtectedGlobal Qea Qao.
Import Qajy QaE4 Qaer Qarq QpB QNM Qau QdK QafS QeT Qa4.
Import QaCd Qam3 Qanm Qa1 Qap Qie QaaY QLv QQw Qa9 Qn2 QX5.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh Qs1 QrF Qoi Qat Qad Qae QU Qce QbN Qbr QbA.
Import QvO Qch Qcl QcK Qdx.
Import alignment.
Import Qan Qp9 Qp2 Qw2 Qa1 QsM QdD QeE QbU Qap QZ QgG QaG Qf0.
Import Qwd QapG Qi4 Qie Qah Qc8.
Import QkI QCB QAd QaqM Qajy Qawh.
Import QaAn QaCd.
Import Qs1.
Import words alignment.
Import SourceSemantics Parameters.
Import QQZ Qbg QZ QaK Qac Qaa Qae QGQ Qa4 QYf QmH Qjx Qbp Qag Qcc Qd2 QkW QeX Qbt QG5 QbC Qca Qaq Qff QaC QaI Qaj QY QU Qcm Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbG QcD Qc0 Qao.
Import QZo QG8 Qkw QdI Qep QaQ QgM Qfm Qam Qe0 QtR Qnh QKR Qakm QdO QeL Q5l Qhv Qby QgC QaW Qad Qbj Qa2 QBM QBN.
Import Qo8 QasI.
Import QasY Q6i QaqQ.
Import Qa8 Qhu Qbl.
Import Base.
Import Qgb QaM.
Import Qab QaaX.
Import QkP Qbu Qbp Qcc Qat QsH QcX Qjp Qac Qak.
Import QaW Qes Qaus Qbx QaA QbP.
Import QyX QQw.
Import Qb8 Qa3.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT.
Import Qxb Qa2 QbI.

Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Qbi Qbe QaD Qbl Qaw QY QZ.
Import Qpb Qd1 Qb0 Qht Qc6 QbE Qaq.
Import panSem.
Import QtS Qcq Qbj QaX Qhv Qxj Qbw Qa4 QpB QNM Qay.
Import QN QT Qae QQ Qag Qac QJ QGu QQF Qkq Qar QjT QaA Qf3 QY QU QtD.
Import Qht Qd1.
Import Qbd.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import asm.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 QbE Qaq Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp QZ Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qht Qab QAN.
Import QxG Qac.
Import Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt Qbe.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM QaH.
Import Qr0 Q7y QG4 Qam Qar Qad Qdh Qbi Qrh Qtc QnM QiL QaE.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import QbZ QdY Qap.
Import QbI Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET Qaf.
Import Qby QhU QjX.
Import Qb2 QaE Qfw Qab Qg6 Qhq.

Import Qio.
Import QuW QF9.
Import Qjd.
Import Qbl.



Import QkL.
Import QacS Q0x Q4H QdI Quj Qdt Qwh.
Import QV0 Qn6 QdH QiP Qdu Qbd QxQ.
Import Qdl.
Import Qbj.
Import Qhy.
Import Q8C Qag2 QadM QUQ QPl QabL QtS Q5r Qxj Qan Qa9 QFg Qqk Qa4 QaW QmU Qi2 QkS Qbo QbH Qagh QG ProtectedGlobal Qbh Qao Qg4 Qhv QQS Qcf.
Import Q58 QNf.
Import QJM.


Import QN QT QU QaT QaI Qi3 Qa6 Qhz.
Import Qoq QDd Qat QQ QlC Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QJ Qbx Qac.
Import Qgc Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QMk.

Import Q4U QqN.
Import Qi7 QNI Qaa.
Import QtV QJb QIR.
Import Qva QQC.
Import Qlk QTi Q1o.
Import Qk8.
Import Qaa9 QTE.

Import Q8z QZm.
Import Qads Q8R Qadt.
Import Qafp QaeT Qaep Qafq.
Import QafC QafT QafU QafV Qtj Qd4 Qah.
Import Qafr Qadr Qafb Qqa QabS.
Import QiB Qapo.
Import Qaqw Qaqf QcP Qag.
Import Qre Qcw QfF Qtb.
Import Qall QBJ Qep QaaV.
Import Qdf QaaA QbW.
Import QanH Qabe Qds.
Import QfB Qaz Qa8 Qi9.
Import Qaw Qa3 Qb8 Qa2 Qam Qar QaH Qad QaX Qcq Qbe QaR Qae.
Import QanS Qdh Qbi QaQ.
Import QbK QaJ Qef.
Import QMz QY0 QHK Qni Qpb Qb0 QHF.
Import QaE5 Q1J QyX QaAn.
Open Scope N_scope.

Example witness_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 14)witness_optional)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma witness_names_kept {F}(e t:state 64 F)o:
code e=guest_table ->evaluate(witness_optional,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)witness_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 14)witness_optional Check e t o C Run).
Qed.
End QaGP.

Module QaGQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Import QlO Qmm QhJ.
Import QmI.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.

Import QhL.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import Qah QcB.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import QmK Qp2 QgG.
Import Qs1 QadT QsM QdD QeE QaG Qa1 Qjw Qm1 Qp8 Qa4.
Import list.
Import extra.
Import QaaT QvO Qh1 Qbh Qao QY QG5 Qbt.
Import panSem panProps.
Import QT QN QJ Qaf Qan QgG Qbb Qoa Qay QbX Qpf Qp9 Qhe Qcb QG Qaa QQ Qc8 Qbh QU Qa8 QaG Qf0.
Import Qae Qwb QbS QrF Qai QbN Qse QpG QfE Qp2.
Import QhF Qwf QIy Qbt QG5 Qh1 QaS Qak QasT Qe0 Qax QZ Qad Qav.
Import SourceSemantics.
Import QsR QIy QG5 Qbt Qah Qco QY Qa4 Qnh Q4Q Qjw Qab.
Import Qb6 QaBB Qdy QfE.
Import QT QN Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh QrF Qoi Qat Qad QU Qce QbN Qbr QbA.
Import QvO Qch Qcl QcK Qdx.
Import Qarq QaqM Qwf Qwb QbS QdK QaG QTM QKG Qa5 QafS.
Import QaAn Qax QpG Qab5 Qse QwV Qan Qae Qs1 Qb7 Qp2.
Import QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import QZo Qrq QkW Qs6 QmH QGQ QdO Qcm QB7 QJx Qpj Qca Qbz Qqn Qkw QdI Qep QuV QgX QdB Qhh QaQ QBn Q8D QgM Qas QfU Qfm Qeq Qc7 QiI QPI QAh QgC Qajx QfC Qco Qd2 QaS QeA Qbg Qbs QdE QaW.
Import QtP Q6i QakO QzF.
Import Qxv.
Import QajH Qakq Qe9 QrW Q1T QdJ Qik QwS QJL QaK QapM Qalh QJR QyX Qnh QtR QBM QBN.
Import Q57 QOH Qaps Qaaz Qapa Qapb Qam4 Qaeo QG5 Qbt QEu Qaf0 Qakr Qaj2 QD4 Qo8 Qaeq.
Import QFg QUy QLv Qn2 Qh0 QbC Qc0.
Import QHP Q8g QXF.
Import Qvn Qbo.
Import QDZ.


Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import Qaf QaL Qdx Qce Qea Qeo Qch QcL QbA Qc8 QcK Qcl ProtectedGlobal Qbv QbY.
Import Qbb Qfa QbN QeG Qa1.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 QbR.
Import Qak QcH QdF Qa3 Qdl QaJ QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg.
Import Qgn Qgl Qgm Qfs.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN.
Import Qaz QeI.
Import Qet Qcd Qd3 QdC Qe2 QaE.
Import QaR QcO.
Import QzK.
Import Qxb.

Import Qcn.
Import Qjd.
Import Qbk.
Import QaD Qbl.

Import QGl.
Import Qey Qgx QbH.
Import QbT QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcb Qb6 Qia.
Import Qfy.
Import Qx5 Qou Qhw.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0.

Import QtS Qcq Qbj QaX Qhv Qxj Qbw Qa4 QpB QNM.
Import QN QT Qae QQ Qag Qac QJ QGu QQF Qkq Qar QjT QaA Qf3 QY QU QtD.
Import Qht Qd1.
Import Qbd.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qh3 QOi Qu9 Qbi Qam.
Import Qf7 Qaq.
Import Q8e QbK Qc6 Qeg Qkr.
Import QafF QxW Qpb.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import finite_map alist.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 QbE Qaq Qjk Qay Qbh QBI QN Qa7 Qbv.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp QZ Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qht Qab QAN.
Import QxG Qac.
Import Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX QyG.
Import QGA.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt Qbe.

Import QG3 QDT QBU.
Import QAC QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QCM Qn8.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import QGO QvM QaH.
Import Qr0 Q7y QG4 Qam Qar Qad Qdh Qbi Qrh Qtc QnM QiL QaE.
Import ffi.
Import QbP Qci Qdj QlU QtY QbZ Qba Qb9 Qay Qaax Q9P Q61 QZ7 QP7 Qap Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR1 Qdx QaB Qrs Qml QaZ QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn0 Qagg QAp QhX Q6g.
Import Qhv Qau Qg5 Qcf Qafo Qpb.
Import Q0l Q85 QMz QagG Qdh Qd1.
Import QxW Qup.
Import Qas.
Import QuM Qbj QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QcM Qnn.
Import QgA Qd7 QiM Qby.
Import QYL QBA QdH.

Import QOr QdI QYM Qn6.
Import Qdu QXY QF9 Qep Q8A Qadf QgX.
Import Qafu QafG QafH.
Import QacQ QeM QhU Qdf QiP Qcw Qnz QNQ QfF Qk8 Qva Qxy Qah Qaf Qab.
Import QQk QNq.
Import Q0H Qtj.
Import QaeI.
Import Qar Qjd QaX Qad6 Qgx Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import Qxz QlK Qkq QAy QzL QCW Qej QcO Qef Qj3.
Import QabT.
Import Qabv.

Import QqG QaQ QaH Qaw QuW QQD QbW Qbl.
Import Qve QUw QbH QcQ.
Import QHX QkL.
Import QafI Qad0 Qb0 Qjq Qlw.
Import Qaf1 Qacx.
Import QBJ Qhy Qio.
Import QTw Q5A QQF QbK.
Import Qkw QXr.
Import pan_commonProps.
Import QbZ QdY.
Import QbI Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd3.
Import QrN.
Import Qh4 Quo QiX QET.
Import QhU QjX.
Import Qb2 QaE Qfw Qg6 Qhq.

Import Qio.
Import QuW QF9.
Import Qjd.




Import QkL.
Import QacS Q0x Q4H Quj Qdt Qwh.
Import QV0 Qn6 QdH QiP Qdu Qbd QxQ.
Import Qdl.


Import Q8C Qag2 QadM QUQ QPl QabL Q5r QFg QkS Qagh Qg4 QQS.
Import QNf.
Import QJM.


Import Qcn.
Import Q58 Q0l QTw Qhy.
Import Q4w QabV QiI.
Import Qc6 QbE.
Import QQZ QaK QGQ QYf Qd2 QkW Qbt QG5 Qca Qff QcD Qc0.
Import QZo QG8 Qkw QdI QgM Qfm Qe0 QtR QKR Qakm QdO QeL Q5l Qby QgC QBM QBN.
Import Qo8 QasI.
Import QasY Q6i QaqQ.
Import Qhu Qbl.
Import Qgb.
Import QaL QaaX.
Import QkP ProtectedGlobal Qbh Qbu QsH Qjp.
Import QaW Qaus.
Import QyX.
Import QaT Qi3 Qa6 Qhz.
Import Qoq QDd QlC QaB.
Import QHv.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP Qaj.
Import Qqq.
Import Qgc Qfi.
Import QLe QcL.
Import QKH QMk.

Import Q4U QqN.
Import QNI.
Import QtV QJb QIR.
Import Qva QQC.
Import Qlk QTi Q1o.
Import Qk8.
Import Qaa9 QTE.

Import Q8z QZm.
Import Qads Q8R Qadt.
Import Qafp QaeT Qaep Qafq.
Import QafC QafT QafU QafV Qtj Qd4.
Import Qafr Qadr Qafb Qqa QabS.
Import QiB Qapo.
Import Qaqw Qaqf QcP.
Import Qre Qcw QfF Qtb.
Import Qall QBJ Qep QaaV.
Import Qdf QaaA QbW.
Import QanH Qabe Qds.
Import QfB Qaz Qa8.
Import Qaw Qa3 Qb8 Qa2 QaH Qbe.
Import Qdh Qbi QaQ.
Import QbK Qef.
Import QMz QHK Qni Qpb QHF.
Import Qdq Qeb.
Import QcF Qe7 Qfp Qgf QhE Qt1.
Import Qe9 Qcr QaC QmU QmE QeN.
Import Qbx QaA QeZ Qp4 Qi2.
Import Qqk.
Import Qfe Qhk Qb6 Qs2 QcU QaR.
Import QdP.
Import QdA QjZ Qe4 Qjq.
Import QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy.
Import QRR QWz.
Import Q2W Qi7.
Import QcS Qcf Qej QcE QaD.

Import Qgx.
Import Qi9 QaJ Qb9.

Import QY0 QanS QDZ.
Import Q97 QahG QLv QaaY QaiN Qn2 Qbw Qae1 QUy Qxj Qbp Qlp QP7 Qav.
Import Qagk QanF QtS QX5.
Import Qag1 QalP Qhv Qbj Qar Qam Qg5 QaX.
Import QaoU Qamx Qaea QXF QaeL Qcc Qjx Qac Qbg.
Import Qanl QmH Qnh Qvn Qah Qcm QcO Qb5 QPf.
Import QanG QxW Qb0 QGu Qcq.
Import QYm QalQ Q8T QalD QahH.
Import Qaxy Qawq QawN QawO Qgh.
Import Qaer.
Import Qau QcX Qes QbP Qa1 Qbq Qatu.
Import QadW Qa0 Qaoi.
Import Qarh QKL Qx6 Qbm QbX QaV Qtu Qcp.
Import Qyg Qaue Qaqx.
Import Qauz Qyk.
Import QavB QavY Qjv.
Import QavZ Qawk.
Import Qawj QavA.
Import Qaxz QaxA QawL QyR Qyw Qaw6 QcT QhN Qdg QavX Qvb Qr8 QjT Qpy Qjw Qp8.
Import QFL QN QT QJ Qaf Qan Qaa Qae QbG Qab QpS Q7C Q8t Qa9 Qpl Qao Qarl QPM Qasr Qad QZ Qdb QU QY.
Import QxA QzM Qf3 QdR Qj5 Quv QQ QlQ Qaq Qyd QaeX Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q15 Qay Qbc QQw.
Import Qiu QmK QG QcH Qap Qak Qie QbU Qjr QgV.
Import QeX Qmf Qvk Qag Qa4 QbC Q5R QavC QatP Qam3 QtB Qbo.
Import Qanm Qaw9 Qawo Qawp.

Import Qaye Qr8 QaxU Qawn Qawm QGn Qavc Qaw8 Qavb Qaxw Qat4 Qark.
Import Qcq QGu Qf3 Qb0 Qbw.
Import Qkq Qg2 QtD Qag Qjd Qef.
Import Qakn Qbe Qa2 QaD Qai1 Qm1 Qp8.
Import QcB QhL QaP QcX Qbc QgZ Qmf.
Import Qsx Qcx QbR Qgh QgV QaN.
Import QbF Qbb Qbv Qch.
Import Q97 QDZ QatQ QtS Qxj Q8T Q6j QfB QaE QfL Qav Qak Qaz Qcd Qa7 Qas.
Import Qaxa.
Import QsO QhN QdZ QdV QaA.
Import QaU.
Import Qlm Qng QBi QyT Qm3 Qmg QgB.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.
Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QgP Qax QgO QgR QaM QfG.
Import QsF Qsv.
Import QTw QMz Qaq Q4w QabV QiI.
Import Q58 Qpb.
Import Qadg.
Import Qls Q15 Qcj QdR Qdv.
Import QFg QaL Qub Qaqk Qvk.
Import Q8f QaB QaZ Qhv QOa Qme Qn5 Qab Qac QaaX QbH.
Import QaqD QCb Qath.
Import QdO QjT.
Import QavD Qaul Qar5 QxW QNf QJM.
Import QaH Qaw Qam QaQ Qar QaR QaJ QY QaX QbT Qbd Qbl.
Import QaoV Qc2 QcN Qdd QcT Qzt QPl Qbi.
Import QaaZ QY0 Qaks Q5R QYm QJ2 Qbj Qdb QHF Qc6 QbE Qhy.
Import Qwr QIZ QvU ProtectedGlobal Qea Qao.
Import QaE4 Qaer QpB QNM Qau QdK QafS QeT Qa4.
Import Qam3 Qanm Qcl QcK QaaY QLv QQw Qa9 Qn2 QX5.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh QrF Qoi Qat Qad Qae QU Qce QbN QbA.
Import Qan Qp9 Qp2 Qw2 Qa1 QsM QdD QeE QbU Qap QZ QgG QaG Qf0.
Import Qwd QapG Qi4 Qie Qah Qc8.
Import QkI QCB QAd QaqM Qajy Qawh.


Import Q1J QyX.
Import QrY Qrv QmX Qns Qnq Qew Qbr QkX.
Import QhY Qhe.
Import Qia Qay5 QJa.
Import QaE5 QaGP Qarq QaAn QaCd Qs1 Qcb.
Import QaBC QaDQ QfE QpG.
Open Scope N_scope.

 



Import QaCd Qs1 QaAn.
 
Lemma witness_layout_direct {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start witness_optional en ->
forall v,reached(function_body guestFn_ws_get_account_optional)en account_hash v ->
keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Re v P;exact(proj2(authorization_runtime_layout start v Qs1.account_hash M B eq_refl(reached_trans _ _ _ _ _ _ Re P))).
Qed.
End QaGQ.

Module QaTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QrF QiC Qbp Qarq QaJO Qa1R QaSO QT Qah Qay QaXQ QMI QuG Qap Qcl QcK QpG Qlb Qia Qpf QQ Qab Qai Qdy QgZ Qg9 Qaf QfE Qan QJ QaY Qag Q8Q Qaa QN Qa9 QG QGH Qax Qae QaGf QaGQ Qwb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=is_call_to(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(excluded_entry leaf_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry leaf_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qah.entry_ok nibble_buffer gs_allow)(functions guestAst)=true /\
Qah.keeps_key nibble_buffer gs_allow witness_optional=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem world_account_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys witness_optional s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(witness_optional,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Arena:guest_arenas s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(paired_source_arena leaf_site start s witness_optional lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp & fp & top & (H & _) & _ & L & _).
destruct(initialized_system_nibble_order input ctxt s0 k sys witness_optional s D Sys Path)as(bs & nib & G & N & Below).
assert(Nib:forall p u,reached witness_optional s p u ->FLOOKUP(globals u)nibble_buffer=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_same)_ _ _ _ C (proj2 nibble_same)A));exact N. }
assert(Fl:pointer_property(above_floor 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n sponge_frontier<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n heap_limit<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n heap_limit).
{ destruct(sys_key_address input ctxt s0 k sys D Sys)as(b0 & Bg & All).
destruct(All _ _ Path)as(G' & _);rewrite G in G';injection G' as <-.
rewrite Base in Bg;injection Bg as <-;exact BsBound. }
refine(witness_high_cell_frame s t a nib _ 0 C ltac:(lia) ltac:(lia) Top Nib Fl
(witness_layout_direct start s M B Root) _ Run Logic.I).
refine(witness_decoder_high start s a sp M B (installed_root_constants input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(reached_exit_clock _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(paired_source_arena decode_site start u decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem storage_root_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys (function_body guestFn_ws_storage_root_of)s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[function_body guestFn_ws_storage_root_of body]in Run.
destruct(lexical_binding_return _ s s t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z & last & En & Body & L & Post & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(witness_optional,One)))by(vm_compute;reflexivity).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys witness_optional(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_ =>
pose proof(read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity)
y last _ (lreach_code _ _ _ _ C L) Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(world_account_high input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Definition storage_trie_frames {F}(x:state 64 F) sp lower floor:=
forall site y args b ls rt z v,
lreach world_body x site y ->calls_here site(strlit "ws_storage_trie")args ->
QJ.entry_call y(strlit "ws_storage_trie")args b ls rt ->
scratch_value sp(globals y) ->lower<=clock z ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Theorem world_state_reads_from_trie input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys world_body x ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals x) ->lower<=clock t ->
evaluate(world_body,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
storage_trie_frames x sp lower floor ->world_state_reads x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(storage_cursor_at x y world_body sp site Mx Ptr (proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)(Qg9.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(reached_return_time _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K (N.le_trans _ _ _ Time T) Body)].
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (lreach_code _ _ _ _ (proj1 Mx)At) En Fn)as ->.
intros a A;exact(storage_root_high input ctxt s0 k sys _ z sp lower val base D M B Sys
(reached_trans _ _ _ _ _ _ Path Call) U P Base Limit K (N.le_trans _ _ _ Time T) Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QaTH.

Module QaII.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QiC Qa1R Qcke QT Qay Qlb QQ Qab Qai Qdy QgZ Qg9 QJ Qaa QN Qa9 QG QamL Qa28 Qad Qax Qdn Q8Q QaTH.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.

Definition sload_writers {F}(h:state 64 F)(rec:word 64)lower:=
forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
storage_trie_frames x sp lower (w2n rec).

Example trie_entry_excluded:
forallb(excluded_entry cache_entry_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry cache_entry_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition cache_at_sload {F}(h:state 64 F) lower:=
forall en z v,reached(function_body guestFn_op_sload)h cache_body en ->
evaluate(cache_body,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
exists hp ws item,heap_ptr_at en hp /\sourceBase<=w2n ws /\witness_storage_cache en hp ws item.

Theorem sload_writers_from_cache {F}(start h:state 64 F) rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(function_body guestFn_op_sload)h ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
cache_at_sload h lower ->sload_writers h rec lower.
Proof.
intros M Base H U P Cache x t r sp At Ptr Bound Run Time site y args b ls rt z v L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (proj1 My) En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qg9.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(Cache e z v Call Body T)as(hp & ws & item & Heap & Low & Ready).
assert(A:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:heap_ptr_at e h0)by exact(proj1 Pt).
unfold heap_ptr_at in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a High;exact(storage_trie_high e z hp fp sp ws item v (path_mapped _ _ _ _ M Path)
Pt O Low Ready Body a (N.le_trans _ _ _ Bound High)).
Qed.
End QaII.

Module Qbr2.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh.
Import Qs1 QrF Qoi Qat Qad Qae QU Qce QbN Qbr QbA.
Import QvO Qb6 Qch QuB Qcl QcK Qdx QeU QkT QaT QgP QbP.
Import QdS QbV Qhn QaB QjG Qiv Qig Qkm Qhc QkQ QgJ.
Import Qk2 QjO Qi5 Qje Qhg QaF QcG Qg7 Qau QeC Qda.
Import Qgb Qj5 QaM QbQ QiY QlD Qkn QaI QeR QdQ QkU Qaj.
Import QaC Qaq Qa8 Ql4 Qmv Qgt QaZ Qa1 Qd0 Qci Qld.
Import QjD Qag Qjh Qa6 QZ Qer QlY QlS Qk5 Qmi Qmh.
Import QmW Qmk Qmr QlO Qmm QhJ QmI Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA QkZ Qlz QmC QlV QaL QjY Qmq Qax Qnx.
Import QlE Qnl QnD QnE QnH QmL QkM Qbc Qap Qie QbU.
Import Qiu Qkt QcH Qak Qav QbR Qjl Qjs QhL Qan QaP QcB.
Import Qcx Qe8 QgZ QbG Qbo Qah Qne Ql6 QnQ Qrs QGp QhO.
Import Qgh QuT Qn0 QmK Qq4 Qe0 QrI Qp2 QgG QadT QsM QdD.
Import QeE QaG Qjw Qm1 Qp8 Qa4 QaaT Qh1 Qao QY QG5 Qbt.
Import Qbb Qoa Qpf Qp9 Qhe Qcb Qc8 Qf0 Qwb QbS Qwf Qai.
Import Qse QpG QfE QhF QIy QaS QasT QsR.
Import Qco Qnh Q4Q Qab Qdy Qdq Qbw QaJ Qb9 Qeb Qac QaD.
Import Qam Qej QcF Qe7 Qfp Qe4 Qgf QcE QhE Qt1 QcO QcS.
Import Qcf Qe9 Qcr QmU QmE Qi2 QeN Qbx QaA QeZ Qp4.
Import QjZ QbH Qqk Qfe Qa0 Qhk Qs2 QcU QaR Qjx Qcc.
Import Qbp QdP QeX Qh8 QhN Qao4 QnX Qa3 Qbn Qaw3 QaAH.
Import QtR Qbv QaoA QMp QdV Qqt QjM QI1 Qde Qdn Qlf.
Import Qcg QaN QeK QcJ Qatd QvF Qadc Qbd Q1y Qaw QaY Qfq.
Import QeB QfV QfN Qea Qeo QcL QbY Qfa QeG QbJ Qcz Qew.
Import Qfc QcI QdX Qbq Qa5 QdF Qdl Qdi QdA QdZ Qdd.
Import QcN Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QbF QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN Qaz QeI Qet.
Import Qa2 Qar Qcd Qd3 QdC Qe2 QaE Qbj Qcq QaX Qey Qgx.
Import QbT QeM Qbe QbI Qfk Qb8 Qhj Qil QcX Qe3 Qfg Qia.
Import Qfy Qcn Qbi QaH Q1R Qd1 Qb0 Qh3 Qaxs QaDd QaeF Qal7.
Import QRI Qhw QawI Qpg QaF8 QaKu QaHK QaJe QaFx QamL QaKv.
Import QafS QdK Qdg Qg4 Qkq Qjt QjC QfY QcD Qba.
Import Qbs Qjc Qgc Qj9 Qka QjE Qib Qg3 Qkb Qg2.
Import QjQ Qke QiK QjN Qkg Qkh QjS QcQ Qdt.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM Qg5.
Import QQi QPZ Qjq QCW QVx Qi7.
Import QaJI Qjb QjB QgO QaI8 QaKq QiS QaKn.
Import Qard QHg QsA Qby QiM Qef Qjd QaHd QaB9 Qcy Qfi QmB.
Import QY9 Qcs QfG QXm QkD Qo0 Q4T Qi3 Qoq Qfu QVz Qeu.
Import QUD Qdj Qali QasX QGK QaA9 Qd4 QUV Qaw5 Qrm QaJK.
Import QvI QaB7 QAg QaB8 QaBa QaHL QFW QqN QEQ QaAi QavU QlK.
Import QOi Qjr Qnq Qtq Qwn Qxa QwC QjK Qgu QOo QkS QaO.
Import Qhz QDd QlC QHv QLI QLV Qti QKc Qpd QyP Qqq QIR.
Import QLe QKH QJb QMk Qqa QLF QiU QGH QZv QpE.
Import QanA Q0W QUk Qaoe Q2T Qaqs Q3a Qagu Qaw0 QZj QSl Qqx.
Import Qnt Qawb Qfn QaC6 Qhx QGC QaIr QeT Q9I QGf Qqh QaaS.
Import QTL Q3l QN2 Q8Z Qft QCn Qmx Q0t Qai9 Qkl Q52.
Import QQA Qaj8 QU5 QWm QAl QVy Qi9 QRR QWz Q2W.
Import QbK QbW Qh5 QqM Qj2 Qgz QdG Qm5 QcP Qha Qji QgY.
Import Qi1 Qhf QjP Qpu QqK QlB Qsy QGo QCd Qpz QJo.
Import QIM QJu QJA Qtl QFh QoY QHr QJk Qra QJG QnZ QJw.
Import QKb QiX QB2 QJ4 QgW QHu QBo QCy QKB QKg QJ5.
Import QJN Qsk QuZ Qh4 QAA QMG QMH Qvj QKS QMY QNb QM2.
Import Qlw Qwo QNV QMZ QNN Q4t QIQ QOq QQS QLB.
Import Q7d Q7v Q6M Qnn Ql5 QgB QGc QoD.
Import QGD QH4 QDt QbB QuX QGW Qak3 Qah1 Q9H QaoO QFr.
Import Qao3 QamG Qapl QapD Qasl QapU QarC.
Import Qapk QasF QbE QasR Qaoz QamH QasU Q09 QasQ QauO Qavx.
Import QarE QPH QatH QarD Qatq Qawg QaDG Q1P QWw QaIu QaIv QaIw.
Import QOC QafP Qau5 Qaxp Qabr QaIx QaAG QaHJ QaKs QaI9 Qga QiQ.
Import Qih Qal4 QiC QL7 QkI QwU QCB QacN Qaqd QoI Qasm Qab7.
Import QaNe QaPI QaKw QaF9 QaFq Qt7 QpL QlA Ql7 QDz QDu.
Import QlR Qru QEr QEi Q0s Qc1 QaCF QaDb Qbg Q1F QamJ QqA.
Import Qatf Qa28 QaNQ Qa2V Qcjz QLW QbVe.
Import QJI QaeU QNY QN5 QOc QN6 Qafs Qj1 Qof QXP QAy QQN.
Import QkO QaeG Qafc Qadb QmO QwB QaeV Qad5 QRb.
Import Qht Qf3 QQE QaeW QHJ QZI QFw Q0F.
Import QadS QUu Qaas QUC QTs Qae8 QtQ Qf4 Qab4 QR0 QT0.
Import QTJ QVc QUW QW5 QW6 QYH QD6 QTK QRB QRs.
Import Q38 Qadl Qab3 QXO Qafl Qagc Qaha QsL QZk Qagw Qahb.
Import QagR QahP Qagb Qahf QahR Qacl QahS QZQ Q2F.
Import QahQ QahT Qabs Q5L QafQ Qagy Qagz QabQ Qacm.
Import Qahx Qahy QafR Q46 QrC QMF.
Import QGj QRA QUK Qahg Qaik QahC Q77 QBC QEW Q7N.
Import QIi Qah3 Qagd QahB Q1A QagW Q5k Qlk Qrb.
Import Qoc Q1S Ql2 QYI Qajs QakD QvD Qalz QNI QaiT QIX.
Import QHe Qkc QalC Qal8 QQC Qtj Qcv Q9p QnG.
Import QnC Qkk QSu QSC Qem QwI QbL QeA Qjg QlF QlH Q6N.
Import Qh2 Qid QaeH Qei QadF Q9x QafW QajD Qays Qamk QaDN.
Import QaIz QaHQ QaHe QwW QaIA Q8d QaRE QaIB.
Import QavW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cache_free_names:=Eval vm_compute in grow_preparation 18
(List.map strlit["ws_storage_root_of";"memeq";"htab_get";"decode_witness_to_mpt";"htab_set";"heap_mark";"alloc";
"keccak256";"trie_lookup";"heap_release";"rlp_decode_fully";"u256_from_be"]).
Definition cache_free_member f:=existsb(fun k=>bool_decide(f=k))cache_free_names.
Example cache_free_checked:
forallb(excluded_entry cache_entry_mark cache_free_member)(functions guestAst)=true /\cache_entry_mark cache_body=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Lemma no_cache_reach {F}p(s u:state 64 F):
code s=guest_table ->excludes_site cache_entry_mark cache_free_member p=true ->reached p s cache_body u ->False.
Proof.
intros C X R;pose proof(excluded_reach cache_entry_mark cache_free_member(proj1 cache_free_checked)p s cache_body u C X R)as Bad.
rewrite(proj2 cache_free_checked)in Bad;discriminate Bad.
Qed.

Lemma skipped_return_state {F}(s t:state 64 F)g e:evaluate(If g(panLang.Return e)Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E].
Qed.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

Local Lemma storage_get_binding:after_storage_mark=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

 
Theorem storage_cache_entries input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark before ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->
heap_ptr_at before h ->w2n h<=w2n heap_limit ->witness_storage_cache before h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->
reached after_storage_mark before cache_body cache ->
exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & e & No & _)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs & _ & Lookup & _) end.
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in * end.
assert(C1:code en1=guest_table)by exact Cb.
unfold cache_reader_body in Tail,R1;cbn[function_body guestFn_ws_get_storage body]in Tail,R1.
 
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p1 & u1 & E1 & T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T1);
first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A) end]].
match goal with
| Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in *;set(z0:=y)in *
end.
pose proof Enter1 as(vs1 & _ & Look1 & _).
assert(RootDecl:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite <-Eb in RootRun;change(evaluate(function_body guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(function_body guestFn_ws_storage_root_of)e0).
{ rewrite <-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite <-storage_get_binding in R2.
destruct(returning_account_witness_keeps_storage_cache_sr input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(witness_cache_frame_eq before e0 h ws item eq_refl WC)RootRun Clock)as(stop & Hz & Bz & Wz & _).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in * end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=guest_table)by exact(proj1(mapped_preserved _ _ _ _ RootRun Me0)).
 
destruct(reach_first _ _ _ _ T1)as[(Bad & _)|(p2 & v2 & E2 & T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A) end]].
match goal with
| Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in *;set(z2:=y)in *
end.
pose proof Enter2 as(vs2 & _ & Look2 & _).
assert(EqDecl:exists ps sh,FLOOKUP guest_table(strlit "memeq")=Some(ps,(function_body guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps & sh & EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite <-Eb2 in EqRun.
assert(EqFr:state_frame z2=state_frame e1)by exact(comparison_preserves_frame e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in * end.
assert(Cu2:code u2=guest_table).
{ change(code(state_frame u2)=guest_table);change(code(state_frame z2)=guest_table);rewrite EqFr;exact Cu1. }
 
destruct(reach_first _ _ _ _ T2)as[(Bad & _)|(p3 & v3 & E3 & T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(skipped_return_state _ _ _ _ Skip)as Same;subst w end.
 
destruct(reach_first _ _ _ _ T3)as[(Bad & _)|(p4 & v4 & E4 & T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A) end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4 & _ & Look4 & _).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate Look4].
assert(Fr:forall x,state_frame x=state_frame u2 ->state_frame x=state_frame z0).
{ intros x Ex;rewrite Ex;change(state_frame z2=state_frame z0);rewrite EqFr;reflexivity. }
destruct(reach_first _ _ _ _ T4)as[(_ & <-)|(p5 & v5 & E5 & T5)].
- lazymatch goal with|-exists _,heap_ptr_at ?c _ /\_=>
assert(F0:state_frame c=state_frame z0)by(apply Fr;reflexivity);
exists stop;split;[change(heap_ptr_at(state_frame c)stop);rewrite F0;exact Hz|exact(witness_cache_frame_eq z0 c stop ws item F0 Wz)] end.
- exfalso;unfold cache_body in E5;cbn[function_body guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(no_cache_reach _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

 
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
End Qbr2.

Module Qcko.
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
Import Qan Qao Qay QRI QamL Qa28.

Definition cache_guard (p:prog 64):=
cache_entry_mark p ||
match p with
| panLang.Call _ f _ | DecCall _ _ f _ _ =>
bool_decide(f=strlit "ws_get_storage") && negb(bool_decide(p=after_storage_mark))
| _=>false end.
Definition outside_trie f:=negb(bool_decide(f=strlit "ws_storage_trie")).
Definition before_trie:=excludes_site cache_guard outside_trie.
Definition checked_reader (d:funname*(list(varname*shape)*(prog 64*shape))):=
bool_decide(fst d=strlit "ws_get_storage")||excluded_entry cache_guard outside_trie d.
Example checked_reader_table:forallb checked_reader(functions guestAst)=true.
Proof. vm_compute;match goal with |-context[?d (?a = ?b)]=>destruct(d(a=b));[reflexivity|congruence]end. Qed.

Lemma checked_reader_lookup fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb checked_reader fs=true ->
f<>strlit "ws_get_storage" ->outside_trie f=true ->before_trie b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [v|] eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold checked_reader,excluded_entry in T;cbn [fst snd] in T;rewrite A in T;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.

Lemma reader_or_guard {F} p(s:state 64 F) f args b ls rt:
code s=guest_table ->QJ.entry_call s f args b ls rt ->calls_here p f args ->
negb(cache_guard p)=true ->outside_trie f=true ->before_trie b=true \/p=after_storage_mark.
Proof.
intros C (vs & _ & L & _) Here Good A.
destruct(decide(f=strlit "ws_get_storage"))as[->|N].
- right;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[_ Test].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
change(bool_decide(strlit "ws_get_storage"=strlit "ws_get_storage"))with true in Test;
rewrite Bool.andb_true_l in Test;apply Bool.negb_false_iff in Test;now apply bool_decide_spec in Test.
- left;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_reader_lookup _ _ _ _ _ D checked_reader_table N A).
Qed.

Lemma trie_edge {F} p (s:state 64 F) q u:code s=guest_table ->
child_run p s q u ->before_trie p=true ->before_trie q=true \/p=after_storage_mark.
Proof.
intros C Step;destruct Step;unfold before_trie;cbn [excludes_site];intros Q;
try solve[left;exact Q];apply andb_true_iff in Q as [Good Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;left. clear Good;destruct(negb _);tauto.
- apply(reader_or_guard (panLang.Call kind f args) _ _ _ _ _ _ C H (conj eq_refl eq_refl) Good).
destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(reader_or_guard (DecCall key sh f args q) _ _ _ _ _ _ C H (conj eq_refl eq_refl) Good);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Theorem sload_cache_origin {F}(h en:state 64 F):
code h=guest_table ->reached(function_body guestFn_op_sload)h cache_body en ->
exists before,reached(function_body guestFn_op_sload)h after_storage_mark before /\
reached after_storage_mark before cache_body en.
Proof.
intros C R;assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->
before_trie p=true \/exists before,reached(function_body guestFn_op_sload)h after_storage_mark before /\
reached after_storage_mark before p u).
{ intros p u Site;induction Site;[left;vm_compute;reflexivity|].
destruct IHSite as[Safe|(v & At & Within)].
- destruct(trie_edge _ _ _ _ (path_code _ _ C _ _ Site) H Safe)as[S| ->];[left;exact S|].
right;eexists;split;[exact Site|eapply reached_child;[apply reached_root|exact H]].
- right;exists v;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.

Import SourceSemantics Parameters.
Import QaII Qbr2 Qde QQ QG Qai Qab Qad Qae Qdn Qap QaY Qaa.

Definition sload_before_world {F}(start h:state 64 F):=
forall before,reached(function_body guestFn_op_sload)h after_storage_mark before ->
exists hp ws item,heap_ptr_at before hp /\w2n hp<=w2n heap_limit /\
witness_cache_after_workspaces start ws /\witness_storage_cache before hp ws item.

Theorem sload_cache_from_mark input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
sload_before_world start h -> cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(sload_cache_origin h en (path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ Sys At)) Cache)
as(x & Mark & Tail).
destruct(Before x Mark)as(hp & ws & item & Heap & Limit & Work & Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(storage_cache_entries input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))Tail)as(next & H & R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End Qcko.

Module QaRJ.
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
Import Qb5 Qan QN QT QJ Qaf Qay Q1d Qh8 Qa9 QaK.
Import QMd Q1f QZA Qaa.
Import QuG Q7C QRI Qaj1 Qdb Qlb QcA Qcko QVG Qde Qbv Qaz Qa7 QQ Qdn.

Definition world_mark:=is_call_to(strlit "ws_get_storage").
Definition read_helpers:=Eval vm_compute in grow_preparation 20(source_callees read_storage_body).
Definition read_member:=member_name read_helpers.
Definition other_sload_helpers:=Eval vm_compute in grow_preparation 20
(List.filter(fun f=>negb(bool_decide(f=strlit "get_storage")))(callees(function_body guestFn_op_sload))).
Definition other_member:=member_name other_sload_helpers.
Example storage_scope_checks:
forallb(excluded_entry world_mark read_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)read_member)(functions guestAst)=true /\
excludes_site(fun _=>false)read_member read_storage_body=true /\
forallb(excluded_entry world_mark other_member)(functions guestAst)=true /\
forallb(fun f=>bool_decide(f=strlit "get_storage")||other_member f)(callees(function_body guestFn_op_sload))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem sload_world_origin {F}(h y:state 64 F):
code h=guest_table ->reached(function_body guestFn_op_sload)h after_storage_mark y ->
exists site x args ls rt,lreach(function_body guestFn_op_sload)h site x /\
calls_here site(strlit "get_storage")args /\
QJ.entry_call x(strlit "get_storage")args read_storage_body ls rt /\
lreach read_storage_body(set_locals ls(dec_clock x))after_storage_mark y.
Proof.
intros C At.
destruct storage_scope_checks as(M & G & B & Outside & All).
destruct(first_called_scope _ _ _ _ At)as[L|(site & x & f & args & b & ls & rt & L & Here & En & Rest)].
{ exfalso;refine(ncall_reach _ _ _ _ (strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")] _ L (conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(lreach_code _ _ _ _ C L)as Cx.
pose proof(calls_callees _ _ _ _ (Qdb.lreach_sub _ _ _ _ L) Here)as In.
pose proof(proj1(forallb_forall _ _) All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(reached_mark_is_lexical _ _ _ (set_locals ls(dec_clock x)) _ _ M G B Cx Rest eq_refl).
- pose proof(excluded_body _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(excluded_reach _ _ Outside _ (set_locals ls(dec_clock x)) _ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.

Import QaII Qai Qab QG.
Import SourceSemantics Parameters.

Definition sload_get_entry {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
forall site x args ls rt,
lreach(function_body guestFn_op_sload)h site x ->
calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args read_storage_body ls rt ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) /\
exists ws item,witness_cache_after_workspaces start ws /\cache_key_apart ws item bs /\
cached_layout ws item (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.

Theorem sload_world_from_get {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped h ->storage_key_order bs tx ->
sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first ->
sload_before_world start h.
Proof.
intros M Order Get y At.
destruct(sload_world_origin h y (proj1 M) At)as(site & x & args & ls & rt & L & Call & En & Inside).
destruct(Get site x args ls rt L Call En)as(Sk & ws & item & Work & Key & Layout).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] Mx Key Layout Sk Order Inside (conj eq_refl eq_refl))
as(hp & Heap & _ & Limit & _ & Cache).
exists hp,ws,item;exact(conj Heap(conj Limit(conj Work Cache))).
Qed.

Theorem cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
storage_key_order bs tx ->sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first ->
cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Order Get.
exact(sload_cache_from_mark input ctxt s0 k sys h lower D M Sys At Time U P
(sload_world_from_get start h bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)) Order Get)).
Qed.
End QaRJ.

Module Q2y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import Qdq QHY QaA Qb6 Qas QT QU Qap Qak QKZ Qgo QjM QQ QcZ Qaav Qto Qp6 QGg Qye QSy QJn QNg Qab Qai Qhw QJ Qde Qg6 Qac Qaa Qbi QaH QaQ QFu QG QaJ Qad Qbk QsX.
Open Scope N_scope.



 
Section AccountWatch.
Variable base : word 64.
Theorem cache_tri_block_lookup_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(owning_state_frame s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns base s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(owning_state_frame s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns base s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked /\RO marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(owning_high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(owning_heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns base s0 mark marked(owning_block_read_mark_owned mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz & TzO).
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(owning_state_frame marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns base s0 marked before Next Fz2)))Read)as(Wd & WdO & WdF).
exact(conj(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(owning_state_frame done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns base s0 done_ t Exit WdF))).
Qed.

Local Definition optional_tail_t:=after_account_mark(function_body guestFn_get_account_optional).
Theorem cache_tri_optional_account_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail_t s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(owning_account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(frozen_owned owns base s0 s u(owning_transaction_read_mark_owned s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(owning_state_frame u t _ _ _ _ _ _ Same RuO)(frozen_frame owns base s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(owning_state_frame u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns base s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
destruct(owning_account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(RmarkO & _).
pose proof(frozen_owned owns base s0 mark marked(owning_transaction_read_mark_owned mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
destruct(cache_tri_block_lookup_tables root start marked last s0 key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)as(Lm & Lo & Lf).
exact(conj(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(owning_state_frame last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns base s0 last t Exit Lf))).
Qed.

Lemma cache_tracked_below {F}(u:state 64 F) bs tx msg fence first owns hp a:
runtime_tables_owning u bs tx msg fence first owns ->heap_ptr_at u hp ->tracked owns base a ->w2n a+8<=w2n hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) Hp(_ & b & len & O & C1 & C2).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_ & _ & E);lia.
Qed.

 
Lemma cache_witness_tri input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
witness_cache_after_workspaces start base ->owns base 40 ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns /\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm & Ro & Fz) Read.
destruct(witness_dual input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qaa.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(h & os & fs & ws & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,H;rewrite H in Hh;injection Hh as <-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

 


End AccountWatch.
End Q2y.

Module Qky.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw QVG QcA QkG QY QT Qah QU Qay QQ QgW QJn QaQ QN Qam Qar Qlf QaJ Qpg Qad QaX Qb0 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import alignment.



Definition cache_ownership ws item bs pl rows n bo arr tx log builder fence first b len :=
message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ cache_regions ws item b len.

Lemma cache_owns {F}(s:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
Proof.
intros((h & Ptr & _ & _ & Low & C) & _ & _ & hp & old & fresh & warm &
(H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) & Sep).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,old,fresh,warm.
refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k [Old|New] Seg;[exact(A _ _ _ _ Old Seg)|exact(Sep q I _ _ _ _ New Seg)].
- intros b len [Old|New];[exact(Bounds b len Old)|exact(cache_regions_fit s hp ws item Low C b len New)].
Qed.

Lemma cache_owned_return {F}(s:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros L A K (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH &
Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds).
refine(conj L(conj A(conj K _)));exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
+ intros q I;destruct(Items q I)as(R & Apart);split;[exact R|].
intros b len c k Old Seg;exact(Apart _ _ _ _ (or_introl Old) Seg).
+ intros b len Old;exact(Bounds b len(or_introl Old)).
- intros q I b len c k New Seg;exact(proj2(Items q I) _ _ _ _ (or_intror New) Seg).
Qed.

Local Example setter_ws:keeps_key(strlit "ws")outside_state_init (function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem cache_supported_set {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)
as(stop & target & Ptr & (Grow & Cap) & _ & _ & _ & Post & Keep).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold heap_ptr_at in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ D B _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 M) setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End Qky.

Module Qa8I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qk6 Q2y Qiq Qky QcA QkG Qas QT Qah QU Qap Q3J Qak QQ Qto Qp6 Qye QSy QJn Qab Qai QjV Qaf QJ Qde Qg6 Qaa Qbi QaH QaQ QN QG Qad Qbk QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Lemma tracked_account (base:word 64) input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
reached QG.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root scope(fun u=>RM u /\RO u /\frozen owns base s u) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(returning_account_frame_k input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(runtime_msg_state_frame u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(owning_state_frame u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C) Fr;split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(owning_heap_frame u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(cache_tracked_below base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A & B & C) Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(cache_tri_optional_account_tables base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem get_account_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(cache_witness_tri ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(get_account_heap_grows s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qa8I.

Module Q1i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qhp QdU QcA QkG Qas Qel QaW Qaq QbC Qdh QQ QbO Qd8 Qab Qcu QJ Qag QN Qam Qar QeO Qw3 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stack_ws_kept {F} stmt(s t:state 64 F)fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Kx).
Qed.

Section Cache.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma cache_prefix_data (s t:state 64 F):
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep ((h & H & A & Cap & Low & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
assert(Ptr:forall p,heap_ptr_at s p ->heap_ptr_at t p)by(intros p P;unfold heap_ptr_at;rewrite Keys;[exact P|cbn;tauto]).
split.
- exists h;refine(conj(Ptr h H)(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame s t h h ws item R (N.le_refl _) Ws D B _).
intros c len q Seg Fit;apply Keep.
pose proof(cache_regions_fit s h ws item Low R c len Seg)as(_ & _ & End).
change(w2n heap_limit)with scratchStart in Cap;unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P & Al & Max & _).
refine(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout (Ptr hp P) Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply Keep.
exact(N.le_trans _ _ _ (lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout q Cell)Max).
Qed.

Lemma cache_stack_phrase stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_prefix_data s t _ (stack_ws_kept stmt s t fuel r Check M Run Flow) D B Keep).
intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Cache.
End Q1i.

Module QQV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 QaGN Qa8I Q1i QkG QY QT Qnp Qap Qak Qmc Qja Qa4 QqJ Qeg QgU QGJ QQ Qa7 QcW QjJ Qab Qai QJ QaY Qde Qac Qaa QN Qqc Qak9 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.


Lemma cache_frame_eq {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq Live.
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ _ _ _ Live).
- intros k _;rewrite(f_equal (@globals 64 _) Eq:globals y=globals x);reflexivity.
- rewrite(f_equal (@globals 64 _) Eq:globals y=globals x);reflexivity.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- intros a _;rewrite(f_equal (@memory 64 _) Eq:memory y=memory x);reflexivity.
Qed.

Theorem selfbalance_cache input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
witness_cache_after_workspaces start ws ->
let P:=fun s=>cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\ rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_preserves body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Cc & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Cc & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Cc & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc)|].
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.
End QQV.

Module Qazx.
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
Import QEU Qas QT Qah QU Qee Qvv Qfd QpF QaU Qaq QaE Qa4 QiL QQ QcW QbO QaO Qcu QJ Qac Qag Qlj QmR QN Qar QEz QeO QaF Qad.
Import Qby.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Definition dispatch_return_frame {F}(x y:state 64 F):Prop:=
state_frame y=state_frame x \/
(mapped x /\memaddrs y=memaddrs x /\be y=be x /\
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
FLOOKUP(globals y)(builder_index_name true)=FLOOKUP(globals x)(builder_index_name true)).
Section RowsDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N)(items:list table_instance).
Local Abbreviation P := (fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma rows_dispatch_words (s t:state 64 F) stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(rows_heap_step s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Live _ Journal Before After).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem rows_dispatch_call (Q:state 64 F->Prop)
(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)
(s t:state 64 F)(op:word 64) ev rec:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->P z /\Q z /\startup_stack z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->P t /\Q t /\startup_stack t ev rec.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(L & Qz & St).
split;[|exact(conj (Keep z (set_locals(locals s)z) (or_introl eq_refl) (fun _ _=>eq_refl) Qz)(startup_stack_data z (set_locals(locals s)z) ev rec eq_refl St))].
exact(rows_frame_step z (set_locals(locals s)z) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L & Qz & Ez & Cz & Bz & Sz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Words).
split.
2:{ split.
- refine(Keep z t _ _ Qz).
+ right;destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(conj Mz(conj (eq_trans (f_equal (@memaddrs 64 _) End) D)(conj (eq_trans (f_equal (@be 64 _) End) B) _))).
rewrite(f_equal (@globals 64 _) End:globals t=globals u);split;[exact Keys|].
set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);vm_compute;reflexivity.
+ intros a LowA;rewrite (f_equal (@memory 64 _) End:memory t=memory u);apply Words;lia.
- exact(startup_stack_data u t ev rec (f_equal (@memory_globals _) End)
(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)). }
apply(rows_frame_step u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After End).
apply(rows_dispatch_words entry u exception_fn _ (rows_frame_step z entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L) Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a E;apply Words;lia.
Qed.
End RowsDispatch.

Lemma placed_rows_dispatch {F} (Q:state 64 F->Prop)
(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y) main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let P:=fun z:state 64 F=>floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
P y /\Q y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P out /\Q out /\startup_stack out ev rec.
Proof.
intros Byte Site Fetch M Fe Gap Low Before After P Body Call.
apply(rows_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Q Keep a out _ ev rec Fetch M Fe Low Gap);[|exact Call].
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->P x /\Q x /\startup_stack x ev rec ->P y /\Q y /\startup_stack y ev rec).
{ intros x y SF (I & Qx & St);split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|].
split;[refine(Keep x y (or_introl SF) _ Qx);intros;rewrite (f_equal (@memory 64 _) SF:memory y=memory x);reflexivity|].
exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St). }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.

Lemma simple_rows_dispatch {F} main(start a out:state 64 F)root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let P:=fun z:state 64 F=>floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
P y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P out.
Proof.
intros Byte Site Fetch M N Low Before After.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
intros P Body Call.
refine(proj1(placed_rows_dispatch (fun _=>True) (fun _ _ _ _ I=>I) main start a out ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte Site Fetch M Fe Gap Low Before After _ Call)).
intros h y r Hit Eq Run Good;destruct(Body h y r Hit Eq Run Good)as(R & St);exact(conj R(conj Logic.I St)).
Qed.
End Qazx.

Module QbVS.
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

Import Parameters.
Import alignment.

Import QY QT QU Qcf QcL8 QTs Qcis QM2 Qajz Qcir Qlw QOq QQ QMZ QNV QnZ QakH QPs Qef QaH QN QeN Qar Qad QaX Qb0 Qae.
Import Q8c Qaih Qof.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Lemma null_pool {F}(s:state 64 F)tab nodes next live slots:
gas_cell s tab 72=Word(n2w 0) ->free_node_pool s tab nodes next live slots ->slots=[].
Proof.
intros Zero((_ & Cell) & _ & Valid & _).
destruct slots as[|a rest];[reflexivity|].
change(gas_cell s tab 72=Word a)in Cell;rewrite Zero in Cell;injection Cell as <-.
inversion Valid as[|? ? ((Lo & _) & _) _];change(0<0)in Lo;lia.
Qed.

Lemma fresh_of_null {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->gas_cell s(table_address r)72=Word(n2w 0) ->
instance_ready s hp r.
Proof.
intros(Base & W & Wide & Min & Ak & An & Ao & End & pos & next & live & slots &
Lay & Head & Pool & Bal & Bound & Idx & Shape) Zero.
rewrite(null_pool _ _ _ _ _ _ Zero Pool)in Head,Bal.
refine(conj Base(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj End _)))))))).
destruct Shape as[(-> & Empty & _)|(Pos & root & tag & Route)].
- change(w2n next=1)in Bal.
assert(E:next=n2w 1)by(rewrite <-(n2w_w2n next);now rewrite Bal).
subst next;left;auto.
- right;exists pos,next;split.
+ split;[exact(conj Lay Head)|exists root,live,tag;auto].
+ split;[exact Bound|].
unfold pool_balance in Bal;rewrite (proj2(N.eqb_neq (w2n pos) 0)ltac:(lia))in Bal.
change(w2n next=2*w2n pos+0)in Bal;lia.
Qed.

Lemma fresh_linked_frontier {F}(s:state 64 F)hp r:
instance_ready s hp r ->linked_or_empty s r ->
root_known_empty s(table_address r) \/linked_fresh_frontier s r.
Proof.
intros(_ & _ & _ & C)[E|(pos & next & live & tag & slots & root & Pos & Row)];[now left|right].
pose proof Row as(_ & _ & Pool & _).
rewrite(null_pool _ _ _ _ _ _ (table_contents_free_head _ _ _ _ _ _ C) Pool)in Row.
exists pos,next,live,tag,root;auto.
Qed.




 
Theorem resident_read_null {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t(table_address r)72=Word(n2w 0).
Proof.
intros Fresh (Ready & Linked) Hp Al Lim Query M T K V Run.
destruct(fresh_linked_frontier s hp r Fresh Linked)as[Empty|Front].
- destruct(fresh_first_linked_set s t r hp value ret (proj2(proj2(proj2 Fresh))) Empty M T V Run)
as(_ & _ & _ & Pool & _).
exact(proj2(proj1 Pool)).
- destruct(public_set_preserves_resident_frontier s t hp r key value ret Ready Front Hp Al Lim Query M T K V Run)
as[(_ & pos & next & live & tag & root & _ & _ & _ & Pool & _)|
(nodes & order & stop & _ & _ & _ & pos & next & live & tag & root & _ & _ & _ & Pool & _)];
exact(proj2(proj1 Pool)).
Qed.

Theorem high_read_null {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n key -> w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 72=Word(n2w 0).
Proof.
intros a tab size Fresh (Ready & Shape) Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:external_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qar.table_stride r)key size).
{ split;[right;auto|apply(moved_query_regions tab (array_keys a) (array_nodes a) (array_order a) (array_capacity a) (Qar.table_stride r) key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:separated_query tab(array_order a)(array_capacity a)key size)by(left;unfold key_above_table;exact(N.le_trans _ _ _ End0 (N.le_trans _ _ _ Lim High))).
destruct(fresh_linked_frontier s hp r Fresh Shape)as[Empty|(pos & frontier & live & tag & root & Pos & Row)].
{ destruct(fresh_first_linked_set s t r hp value ret (proj2(proj2(proj2 Fresh))) Empty M T V Run)
as(_ & _ & _ & Pool & _).
exact(proj2(proj1 Pool)). }
set(cap:=array_capacity a).
destruct(classical_dec(w2n frontier=cap))as[AtCap|Spare].
- destruct Ready as(Base & Width & Wide & Min & Ak & An & Ao & End & Rep).
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as Rdy.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
destruct(external_linked_set s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)(table_lanes r)cap frontier value key ret Rdy (proj1 Nx) AtCap Room Heap Lim KBase Ak An Ao Al End eq_refl Cap Q M T V K Width Run)
as[Same|(ns & ord & New & _)].
+ exact(proj2(proj2(proj1 Same)72 _ (or_introl eq_refl))).
+ exact(proj2(proj2(proj1 New)72 _ (or_introl eq_refl))).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier [] cap).
{ intros _;unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(public_nongrowing_set s t r pos frontier live tag [] root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ exact(proj2(proj1(proj1(proj2(proj2 Old))))).
+ exact(proj2(proj1(proj1(proj2(proj2 New))))).
Qed.
End QbVS.

Module QaNf.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qcw QbH QbVS Qa1M QiP QfF QY QT QU Qdf Q0H QQ QXY QcQ QbK QaH Qam Qar Qad QaX Qb0 Qae.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Definition mark_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\read_query hp r key.
Lemma mark_key_at {F}(s:state 64 F)dst key hp r:
mark_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\read_query hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.
Lemma mark_null {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
read_query hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
gas_cell t(table_address r)72=Word(n2w 0).
Proof.
intros Fresh Row H Al Lim [(Hi & Fit)|Q] M T K V Run.
- exact(high_read_null s t hp r key (Word value) ret Fresh Row H Al Lim Hi Fit M T K V Run).
- exact(resident_read_null s t hp r key (Word value) ret Fresh Row H Al Lim Q M T K V Run).
Qed.

 
Definition mark_support {F}(s:state 64 F)hp owns r key:Prop:=
(truncate_row s hp r /\read_query hp r key) \/
(instance_ready s hp r /\owned_query (table_bytes r) owns key).

Definition supported_mark {F}(s:state 64 F)owns dst key:Prop:=
forall hp r,heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
mark_support s hp owns r key.

Lemma linked_mark_support {F}(s:state 64 F)owns dst key:
mark_key s dst key ->supported_mark s owns dst key.
Proof. intros Mk h r H T R;left;exact(mark_key_at s dst key h r Mk H T R). Qed.

Lemma widen_mark {F}(s:state 64 F)hp (small large:word 64->N->Prop) r key:
(forall b n,small b n ->large b n) ->mark_support s hp small r key ->mark_support s hp large r key.
Proof.
intros Inc [L|(Strong & Fit & Q)];[now left|right;split;[exact Strong|split;[exact Fit|]]].
intros x W;destruct(Q x W)as(b & n & O & C);exists b,n;auto.
Qed.

Theorem mark_group_insert {F}(s t:state 64 F)hp owns r rows key value ret:
mark_support s hp owns r key ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros [ (R & J) | (R & Fit & Owned) ] G Ne Bounds H A Max M T K V Run.
- destruct(read_group_insert s t hp owns r rows key value ret R G Ne Bounds J H A Max M T K V Run)
as(stop & new & P & Al & Span & Origin & _ & Gr & Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
- assert(Q:forall x,query_words key(table_bytes r)x ->exists b n,other_segments owns rows b n /\contained_word b n x).
{ intros x W;destruct(Owned x W)as(b & n & O & C);exists b,n;exact(conj(or_introl O)C). }
destruct(insert_block_row_with_reusable_peers s t hp owns r rows key value ret R G Ne Bounds Q Fit H A Max M T K V Run)
as(stop & new & P & Al & Span & Origin & _ & Gr & Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
Qed.

Theorem mark_directory_insert {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
mark_support s hp owns dst key ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_ready s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
instance_ready t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M T K V [(R & J)|(_ & Fit & Owned)] Ne Bounds Dir Al Limit Strong G Sep Run.
- destruct(read_directory_insert s t hp owns dst rows key value directory segments records zones rv M T K V J Ne Bounds Dir Al Limit R G Sep Run)
as(top & arrays & P & A & Span & _ & Final & Growth & New & Gr & Away & Words & Keep).
exists top,arrays;split;[exact P|split;[exact A|split;[exact Span|split;[exact Final|split;[exact Growth|]]]]].
split;[|exact(conj Gr(conj Away(conj Words Keep)))].
exact(fresh_of_null t top _ (proj1 New)(mark_null s t hp dst key value rv Strong R (proj1 Dir) Al Limit J M T K V Run)).
- refine(mixed_insert_preserves_directory s t hp owns dst rows key value directory segments records zones rv M T K V _ Fit Ne Bounds Dir Al Limit Strong G Sep Run).
intros x W;destruct(Owned x W)as(b & n & O & C);exists b,n;exact(conj(or_introl O)C).
Qed.
End QaNf.

Module QaXT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qa3 QY QT Qa2 Qar QaJ Qbe QaR.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

 
Definition mark_slot {F}(s:state 64 F)bs tx dst:Prop:=
gas_cell s bs 72=Word dst \/
exists spec,List.In spec tx_rows /\List.In(record_offset spec)[8;24;40;56] /\
gas_cell s tx(record_offset spec)=Word dst.

Lemma split_mark {F}(s:state 64 F)bs tx dst old fresh:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->mark_slot s bs tx dst ->
exists front item post,old++fresh=front++item::post /\table_address item=dst /\
(List.In item old \/exists i,List.In i[8;24;40;56] /\gas_cell s tx i=Word(table_address item)) /\
forall a,exists old' fresh',old'++fresh'=front++replace_arrays item a::post /\
(forall t:state 64 F,
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t tx)tx_rows fresh ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old' /\
List.Forall2(represents_block_row t tx)tx_rows fresh') /\
(forall r,List.In r old' ->r=replace_arrays item a \/List.In r old).
Proof.
intros Block Tx [D|(spec & Tin & Mut & D)].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;now left).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & rest & E & ((_ & Slot) & _)).
change(gas_cell s bs 72=Word(table_address item))in Slot.
exists pre,item,(rest++fresh);split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+ left;rewrite E;apply in_elt.
+ intro a;exists(pre++replace_arrays item a::rest),fresh;split;[rewrite <-app_assoc;reflexivity|split].
* intros t B T;split;[apply updated_row_bindings;now rewrite <-E|exact T].
* intros r J;apply in_app_or in J as[J|[<-|J]];[right;rewrite E;apply in_or_app;now left|now left|].
right;rewrite E;apply in_or_app;right;now right.
- destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & rest & E & ((_ & Slot) & _)).
exists(old++pre),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+ right;exists(record_offset spec);auto.
+ intro a;exists old,(pre++replace_arrays item a::rest);split;[rewrite <-app_assoc;reflexivity|split].
* intros t B T;split;[exact B|apply updated_row_bindings;now rewrite <-E].
* auto.
Qed.
End QaXT.

Module Qbas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QbVS Qa1M Qa3 QHX Qb8 QY QT QU QQ QqG Qa2 QbK QkL QaH QaQ Qam Qar QeM QaJ Qad Qbe QaR Qb0 Qae.
Import QaXT.
Import QaNf.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem mark_tables {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Supported ArgD Key Val Run.
destruct(split_mark s bs tx dst old fresh Block Tx Slot)as(front & target & post & Rows & Di & _ & Replace).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence) Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(mark_group_insert s t hp owns target (front++tail) key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Members & Keep).
pose proof(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members front tail (replace_arrays target arrays)r)) Members)as Final.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
destruct(Replace arrays)as(os & fs & New & Bind & _).
exists top,os,fs,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(TxB:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t B TxB)as[OldB FstB];split;[exact OldB|split;[exact FstB|]]. split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(os++fs)++warm=front++replace_arrays target arrays::tail)by(unfold tail;rewrite New,<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qbas.

Module QcPm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QbVS Qa1M QaNf Qbas QaCb Qa3 QHX Qby Qas QiP Qdu QjX QNQ Qb8 QY QT QaW QU Qbl QZ QbT QQ QqG Qa2 Qbd QbK QkL QaH Qam Qar QeM QaJ Qad QaX Qbe QaR QbW.
Import QaXT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem mark_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(mark_tables s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold heap_ptr_at in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len \/instance_segments st b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|[Ix|Ix]] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(split_mark s bs tx dst old fresh Block Tx Slot)as(front & item & post & ListEq & Di & WhichItem & Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(widen_mark s hp owns extended item key (fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence) RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(mark_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit (Strong item Item WhichItem)
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
destruct(Replace arrays)as(oldNew & freshNew & NewList & Bind & FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:instance_ready t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=oldNew)by(apply(reusable_bound_rows_agree t hp' top bs _ _ _ B' BoN);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(reusable_bound_rows_agree t hp' top tx _ _ _ T' TxN);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
- exact(SApart b len p bytes (or_introl Prefix)Part).
- exact(SApart b len p bytes (or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold segment_apart in *;tauto. }
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(catalog_reads_before_frame s t hp top directory parts more records zones (w2n fence) index Dir Reads _ IndexName (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
End QcPm.

Module QaOY.
Import Qa4j QaFF QaXP Qap.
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
Import Qdq Qaw QpX Qa1M QcPm QaNf Qbas QmN Qas QY QT QU Qbl QZ QbT QaD QQ Qkz Qp6 Qbd Qac QN Qam Qar Qtf QaJ Qfm Qad Qgy QaR Qb0.
Import QaXT QjZ Qto.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_read_set_supported {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
mark_slot s bs tx tab ->
supported_mark s (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) Slot Target T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(mark_runtime_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab key value ret owns
(fun b len O=>O) M Pair Slot Target T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.


Theorem beacon_read_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
mark_slot s bs tx tab ->
mark_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M Before Slot Mark.
exact(beacon_read_set_supported head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret M Before Slot (linked_mark_support s _ tab key Mark)).
Qed.

Lemma tx_read_target {F}phase(s:state 64 F)tx key hp:
heap_ptr_at s hp ->aligned 3 hp ->account_key_phase phase s tx key ->
exists tab,leaf_table_slot s tx 8 tab /\mark_key s tab key.
Proof.
intros Hp Al [((h & r & H & Slot & R & W) & Hi & Fit)|(h & r & H & Slot & R & W & Q)];
exists(table_address r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
exact(read_query_phase phase s hp r key R Al Q).
Qed.

Theorem beacon_account_mark {F}phase(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_key_phase phase s tx key ->has_word s(strlit name)key ->
evaluate(mark_read_call 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(tx_read_target phase s tx key hp H A Ready)as(tab & Slot & Target).
destruct(returning_mark_read s t 8 name tx tab key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 8=Word tab)by(change(gas_cell(state_frame en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_intror(ex_intro _ (Build_record_table 8 20 24 32)(conj (or_introl eq_refl)(conj (or_introl eq_refl) SlotE)))) TargetE T Key V Body).
Qed.

Lemma block_read_target {F}(s:state 64 F)bs key hp:
heap_ptr_at s hp ->aligned 3 hp ->account_block_key s bs key ->
exists tab,leaf_table_slot s bs 72 tab /\mark_key s tab key.
Proof.
intros Hp Al [((h & r & H & Slot & R & W) & Hi & Fit)|(h & r & H & Slot & R & W & Q)];
exists(table_address r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
exact(read_query_phase true s hp r key R Al Q).
Qed.

Theorem beacon_block_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bs Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_introl SlotE) TargetE T Key V Body).
Qed.
End QaOY.

Module Qdg7.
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
Import Qdq QpX Qa1M QaNf Qbas QmN QaOY QY QU Qsf QQ Qac QN Qar QaJ Qad Qb0.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_code_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->linked_code_cache s tx key ->has_word s(strlit "k")key ->
evaluate(mark_read_call 40 "k",s)=(None,t) ->G t.
Proof.
intros G M Before (h & item & P & Slot & Tr & Width & Bound) K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst h.
set(tab:=table_address item)in *.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(read_query_phase true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(returning_mark_read s t 40 "k" tx tab key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 40=Word tab)by(change(gas_cell(state_frame en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & Ptr & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_intror(ex_intro _ (Build_record_table 40 52 56 8)(conj (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj (or_intror(or_intror(or_introl eq_refl))) SlotE)))) TargetE T Key V Body).
Qed.
End Qdg7.

Module Qbr3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qdq Qaw QbhB QaOU Qas QY QT QU QnM QZ QQ Qp6 Qg6 Qac QaH QN Qam QaJ Qad QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(message_table_regions bs pl rows n bo arr tx log builder fence first).

Definition query_effect (s t:state 64 F):Prop:=
RM t /\memaddrs t=memaddrs s /\be t=be s /\
(forall off,List.In off [16;32;48;64] ->gas_cell t tx off=gas_cell s tx off) /\
forall hp,heap_ptr_at s hp ->mutable_cells s t tx hp.

Lemma query_trans (s u t:state 64 F):query_effect s u ->query_effect u t ->query_effect s t.
Proof.
intros(R & D & B & Slots & P)(T & Dt & Bt & St & Q).
refine(conj T(conj(eq_trans Dt D)(conj(eq_trans Bt B)(conj (fun i I=>eq_trans(St i I)(Slots i I)) _)))).
pose proof R as(h & _ & _ & _ & H & _).
intros hp Ptr;exact(mutable_append s u t bs pl rows n bo arr tx log builder msg fence first hp h (P hp Ptr)D B Slots R H (Q h H)).
Qed.

Lemma query_frame (s t:state 64 F):RM s ->state_frame t=state_frame s ->query_effect s t.
Proof.
intros R E.
refine(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ E R)
(conj(f_equal (@memaddrs 64 F)E)(conj(f_equal (@be 64 F)E)(conj _ _)))).
- intros i _;exact(f_equal(fun x=>gas_cell x tx i)E).
- intros hp _ off r _ _ _ b len a _ _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma query_from_words (s t:state 64 F):RM s ->RM t ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall hp,heap_ptr_at s hp ->mutable_cells s t tx hp) ->query_effect s t.
Proof.
intros(h & _ & _ & _ & _ & _ & _ & _ & F0 & F1 & F2 & F3 & _) R D B Keep Step.
refine(conj R(conj D(conj B(conj _ Step)))).
pose proof(w2n_lt h);intros i I;unfold gas_cell;apply Keep;unfold contained_word.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
Qed.

Lemma query_heap_words (s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->query_effect s t.
Proof.
intros R T H D B Keep.
apply(query_from_words s t R T D B).
- destruct R as(q & _ & _ & _ & P & _ & _ & A & C & E & G & J & _).
pose proof(heap_fold s hp q H P)as Eq;subst q.
intros a L;unfold contained_word in L;apply Keep;lia.
- intros q P;pose proof(heap_fold s hp q H P)as Eq;subst q.
exact(mutable_heap_words s t bs pl rows n bo arr tx log builder msg fence first hp R H Keep).
Qed.

Lemma query_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
query_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T & K).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[apply(query_from_words s t R T D B)|exact K].
- intro addr;exact(owning_transaction_read_mark_owned s t bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run tx 72 addr (or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(tx_mark_mutable s t bs tx msg fence first owns hp (Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run (or_introl eq_refl)).
Qed.

Lemma query_block_mark (s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
query_effect s t.
Proof.
intros R T M Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(query_from_words s t R T D B).
- intro addr;exact(owning_block_read_mark_owned s t bs tx msg fence first owns ret R M Run tx 72 addr
(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(block_mark_mutable s t bs tx msg fence first owns hp ret R M Run).
Qed.
End Effects.
End Qbr3.

Module Qati.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qdq QaA QpX Qbr3 QmN QaOY Qb6 Qas QT QU QQ Qto Qp6 QGg QSy Qab Qhw QJ Qac QaH QaQ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first.
Lemma mark_message (s:state 64 F):G s ->RM s.
Proof.
intros A;exact(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 A))).
Qed.

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.

Lemma catalog_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->G s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Entry Tables)as Start.
pose proof(beacon_block_mark head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key value
Mm Start (account_block_key_frame_k s mark bs key Entry Phase)Key Write)as W.
exact(Move done_ t Exit (Witness before done_ ret AtWitness (Move marked before Next W) Read)).
Qed.

Lemma catalog_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->G s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Phase Block Addr Run.
pose proof(mark_message s State)as Tables.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
pose proof(beacon_account_mark true head s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Ms State Phase Addr Mark)as Gu.
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Same Gu).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Entry Gu)as B.
pose proof(mark_message mark B)as Rm.
pose proof(beacon_account_mark false head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Mm B (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) AddrM MarkM)as C.
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(catalog_block marked last key value AtBlock C BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Move last t Exit D).
Qed.
End Account.
End Qati.

Module QaEs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdq QfB Qbp QaA Qdg7 QbhA QVw Qati QpX QmN QY QT QU Qba QcP QZ Qbg QFo Qsf QQ QqH Qcv Qkz Qa8 Qat Qab Qbn Qag QSP QOL QN Qaz Qgy Qao Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let kb:=block_key_address bs.

Lemma key_catalog (s t:state 64 F):
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n kb)52 ->G t.
Proof.
intros M Before PL Lo Hi L O BA Low Glo D B W.
pose proof Before as(Pair & (Warm & Fields) & Early).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp & os & fs & ws & H & A & Max & BT & TF & FM & MF & FH & _).
split.
- refine(beacon_key_buffer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 52
M Pair RM Low ltac:(lia) L ltac:(lia) ltac:(right;lia) _ Glo D B W).
exists kb,64;split;[left;apply active_key_region|lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply W;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.

Lemma catalog_operand (s t:state 64 F):mapped s ->operand_heap s t ->G s ->G t.
Proof.
intros M (Eq & D & B & W).
apply(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B);
[intros;now rewrite Eq|now rewrite Eq|exact W].
Qed.

Theorem beacon_code_getter(s t:state 64 F)ret:
G s ->linked_code_cache s tx kb ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord kb) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Prefix Cache PL Lo Hi After O BA Low M Buf Run.
pose proof(proj1(proj1 Prefix))as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Floor:w2n kb+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(catalog_operand s t M _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:G en).
{ refine(catalog_operand s en M _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal (fun m=>m c)(f_equal fst Before))))). }
assert(Ce:linked_code_cache en tx kb)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord kb))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord kb));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=kb)by(now injection Id).
destruct(storage_key_range entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(key_catalog entry z Me (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en entry eq_refl Pre) PL Lo Hi After O BA Low Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx kb)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx kb Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")kb)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx kb)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(beacon_code_mark head u mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first kb Mu
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl Ck) Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(catalog_operand mid t Mm _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal (fun m=>m c)(f_equal fst All))))).
Qed.
End Getter.
End QaEs.

Module Qdg8.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qas Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Theorem journal_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(Own:reg log journal_bytes)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log journal_bytes b len Own Seg);unfold segment_apart in Far;apply Write;lia. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);apply Write;lia. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qdg8.

Module QbLr.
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
Import Qbj QaCb Qa3 Qby Qb8 QaE Qfw Qdg8 QQ QbK Q1b Qbi QaH Qam Qar Qtf Qad QaX Qbe QaR QbW Qae.
Open Scope N_scope.

Import alignment.
Theorem beacon_journal_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->owns log journal_bytes ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M (Rt & Cat & P & h & st & H & Nx & Rst & Upper) Ptr Stop Al Span Before After IdxLo FloorLo Own BG TG Accounts Names Dom Byte Write.
split;[exact(reserved_tables_across_journal s t bs tx msg fence first hp top owns log Rt Ptr Stop Al Span Before After Own BG TG Dom Byte Write)|].
destruct Rt as(h0 & old & fresh & warm & H0 & _ & _ & _ & TxFit & FM & MF & FH & _ & _ & B & T & _ & Gr & _).
pose proof(eq_trans(eq_sym Ptr)H0)as E0;injection E0 as <-.
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as <-.
split;[exact(journal_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor (w2n fence) hp top M Cat Ptr Stop
(proj1 Span) ltac:(lia) Before After IdxLo FloorLo Accounts (Names false) Dom Byte Write)|].
assert(Ready:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
pose proof(proj1(P hp old fresh st Ptr B T Ready Nx Rst))as IxLow.
assert(RstV:instance_ready t top st).
{ destruct Rst as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live (proj1 Span) W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp st b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
split;[|exists top,st;rewrite Names;exact(conj Stop(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
pose proof(runtime_group_data_frame s t hp top owns _ Gr (proj1 Span) Dom Byte)as Frame.
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t top r).
{ assert(Keep:forall r b len a,List.In r((old++fresh)++warm) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r b len a I Seg [L U];destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log journal_bytes b len Own Seg);unfold segment_apart in Far;apply Write;lia. }
intros r I;exact(proj1(proj1(Frame Keep)r(in_or_app _ _ _(or_introl I)))). }
assert(old'=old).
{ apply(reusable_rows_unique t hp' top bs _ old' old B');[|intros r I;apply R';apply in_or_app;now left|intros r I;apply Rv;apply in_or_app;now left].
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(fresh'=fresh).
{ apply(reusable_rows_unique t hp' top tx _ fresh' fresh T');[|intros r I;apply R';apply in_or_app;now right|intros r I;apply Rv;apply in_or_app;now right].
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
subst old' fresh';exact(P hp old fresh st Ptr B T Ready Nx Rst).
Qed.
End QbLr.

Module Qdg9.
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
Import Qaw QaCb Qa3 Qby Qas QY QT QaW QU QcwI QkD Qbl QbT Qlw QQ QgW QcwH Qa2 Qbd QbK QHj QbdD Qh4 Qjd Qef QaH Quo QN Qam Qar Qtf QaJ Qad QaX Qbe QaR Qb0 QbW.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_delete_runtime {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
(exists h row,heap_ptr_at s h /\table_address row=tab /\truncate_row s h row) ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Tables & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Spec Mut Slot (hq & row & Hq & Erow & Trunc) Arg Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r).
{ intros _ hp r _ ((_ & At) & _) Ready;rewrite Slot in At.
assert(r=row)by(apply(reusable_address_unique s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).

destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(bound_reusable_rows_unique s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(row_binding_member s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:has_word s(strlit "t")(table_address r))by(congruence).
destruct(deleted_member_keeps_directory s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence) ret M Dir Reads (Sep r I) I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(linked_member_delete s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal (@memory 64 F)E:memory t=memory s). }
assert(GroupT:reusable_instance_group t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(runtime_mutated_member s t hp reg (old++pre) r post Group Unique Dom Byte (runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run)New)). }

pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(represents_list_kept s t bs _ old 80 Dom ltac:(lia) block_offsets);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(represents_list_kept s t tx _ fresh 72 Dom ltac:(lia) tx_offsets);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold heap_ptr_at in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_ & Protect & _).
assert(RstV:instance_ready t hp st).
{ destruct Rst as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run).
intros(c & k & Hit & Cont).
pose proof(Protect c k b len (or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold segment_apart,contained_word in *;lia. }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_del)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Storage:storage_index_protected t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' hp ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).

assert(Eo:old'=old).
{ refine(eq_sym(reusable_rows_unique t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(reusable_rows_unique t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }

split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+ exact(mutable_delete_keeps_fresh s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong (or_intror(conj eq_refl eq_refl)) Fit (proj1 M)ArgR Run).
+ exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
Qed.
End Qdg9.

Module Qdha.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QbLr QaCb Qas QY Qbl QDT QnM QZ QaE Qfw QiL QQ Qbd Qht Qaut QN Qam Qar Qad Qd1 Qb0 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma transient_entry {F}(s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj rn tab:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
mapped s ->G s ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
owner_hist s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->gas_cell s tx 64=Word tab ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
G en /\heap_ptr_at en top /\gas_cell en tx 64=Word tab /\exists r,table_address r=tab /\truncate_row en top r.
Proof.
intros owns G M P H Al Span Before After IdxLo FloorLo O N Slot Ge De Be Jf.
pose proof(proj1 P)as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
assert(Own:owns log journal_bytes)by(left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(beacon_journal_transfer s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top
M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be (fun a Bound=>Jf a(or_introl Bound))).
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ intros [];apply Keys;discriminate.
- split;[exact Hen|split].
+ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r & Sr & Tr & Far & _).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(truncate_row_raise_bound en hp top r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia.
Qed.
End Qdha.

Module Qckp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QaCb QcOw QP8 Qas QY QT QU Qbl QZ QbT QQ Qbd QbK Q4V QaQ Qam Qar Qaz QaJ Qad Qb0.
Open Scope N_scope.
Import alignment.

Local Abbreviation setter := (function_body guestFn_htab_set).
Lemma transient_undo_key {F}(s:state 64 F)bs tx msg fence first owns tab hp r:
runtime_tables_owning s bs tx msg fence first owns ->owns (block_key_address bs) 64 ->
gas_cell s tx 64=Word tab ->heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
undo_key s tab (block_key_address bs).
Proof.
intros (h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _ & Bounds)
Buf Slot H E Tr.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 7%nat (Build_record_table 64 52 56 8) Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(gas_cell s tx 64=Word(table_address q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(reusable_address_unique s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(table_bytes r=52)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
set(k:=block_key_address bs)in *.
assert(Al:aligned 3 k)by(unfold k;apply aligned_align).
assert(Adr:w2n(k+n2w 64)%w=w2n k+64)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
exists (k+n2w 64)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 64)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq) k 64 b len Buf Seg).
Qed.
Theorem beacon_transient_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst value ret hp r (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
heap_ptr_at s hp ->table_address r=dst ->truncate_row s hp r ->gas_cell s tx 64=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")(block_key_address bs) ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Pair Hp Addr Tr Slot T K V Run.
assert(Buf:owns (block_key_address bs) 64).
{ apply Cover;left;left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity. }
exact(undo_runtime_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop
(Build_record_table 64 52 56 8) dst (block_key_address bs) value ret owns Cover M Pair
ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate)
(transient_undo_key s bs tx msg fence first owns dst hp r (proj1 Pair) Buf Slot Hp Addr Tr) Slot T K V Run).
Qed.
End Qckp.

Module Qdhb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QbLr QaCb Qdg9 Qdha Qckp Qas QY QT QU Qbl QpF QaE QQ Qab Qbd QJ QaGh Qhq QN QG Qaz QaJ Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem transient_journal_pair {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
rowfloor kbuf address lo L tab ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
mapped start ->G s ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached QG.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->G t.
Proof.
intros owns G Ms Pair (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After IdxLo FloorLo Slot T K Cases.
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame QG.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_entry s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab
M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
destruct(beacon_transient_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab value rv next r owns
(fun _ _ W=>W)(path_mapped _ _ _ _ Ms AtE)Pen Hen A Tr Se Te Ke Ve Ev)as(Pfin & _).
exact(beacon_runtime_frame fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame QG.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Own:owns log journal_bytes)by(left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
refine(beacon_journal_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp
M Pair H _ Al (conj(N.le_refl _)Lim) Before After IdxLo FloorLo Own _ _ _ _ Dom Byte _).
* unfold heap_ptr_at;rewrite Glob;exact H.
* now rewrite Glob.
* now rewrite Glob.
* now rewrite Glob.
* intros;now rewrite Glob.
* intros a _ _;now rewrite Mem.
+ destruct(transient_entry s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab
M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
apply(beacon_runtime_frame fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft).
exact(beacon_delete_runtime en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 64 52 56 8) tab rv (path_mapped _ _ _ _ Ms AtE) Pen ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate)
Se (ex_intro _ next(ex_intro _ r(conj Hen(conj A Tr)))) Te Ev).
Qed.
End Qdhb.

Module Qb2j.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QT QU Qbl Qb2 QbT QaE Qdh QQ Qab Qbd QJ Qhq Qkq Qbi QaH QN Qam Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem jset_owned_words {F} root(start s t:state 64 F)(r:table_instance) key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall b len x,owns b len ->contained_word b len x ->
~(w2n log<=w2n x<w2n log+journal_bytes) ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell Away.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(returning_jset_writer_frame root start s t hp log(table_address r)key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
set(G:=L++(old++fresh)++warm)in *.
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,instance_segments q c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->instance_segments q c k ->contained_word c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1 & L2 & L3).
pose proof(proj2(proj1 Gr q I)log journal_bytes c k Ol Sg)as Sp.
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Gen:reusable_instance_group en next owns G).
{ apply(runtime_group_data_frame s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
pose proof(Bnd b len Reg)as Bds.
pose proof(proj1(apart_as_segments _ _)(proj2(proj1 Gr r Ir)) b len Reg)as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1 & L2 & L3).
exact(reusable_set_segment en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ apply Jf;unfold contained_word in Cell;lia. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
End Qb2j.

Module Qdhc.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam1 QoG Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qaki QQN Qb0 Qj1 QkO Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtc Qah Qrh Qjd Qj3 QOi QiX QfL Qbb QAy Qd1.
Import QaHO QzR QyG QaE QiL QaEl.
Import QB5 QaLU Qate QBc QaZ ProtectedGlobal Qha.
Import QCh QcR Qaf QaA.
Import QBU QAN Qawi Qam Qaa.

Import QCq Qw6.
Import QzX.

Import QaJ QaD.

Import QzG Qbs.

Import QayY.

Import QaQH QaZb.

Import QaTA QaVs Qa1I Qa0z QaSK.


Import Qv0 Qwp Qai1 QaQ QaR QaX.
Import Qa6S QaZa QazS Qa4e.
Import Parameters.
Import Qa5E QCg QyA Qws Qrh Qtc Qa8q QaH Qbx QiS Qah.
Import Qa5F Qar0.
Import Qbaf.
Import Qauw Qbmt QbjD QbjE QbjF QbjG QaFB Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhu Qxg Qayr QaFz.
Import QaN Q7R QL1 QE2 QaPH Qcg QG.
Import Qfw QAC Qauy Qhq QAN.
Import QbKX QaBb QcjE QcjF QOZ QsA.
Import QaGh Qh4 Qag.
Import Qb9G Qcxo QaHP Qbfr Qa5D.
Import Qbn.
Import list.

Import Qbo2 Qr0 QvM QIv QbK QaQ QaH QEg Qcwb Qv0 QHJ Qb0 QaPH QaBb Qam1 QoG Qwp Qaw Qam Qdh.
 
Lemma runtime_owns_directory_segments {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp buf outer members L:
transaction_storage_directory s tx hp log buf outer members ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
(forall r,List.In r members ->exists q,List.In q L /\table_address q=table_address r) ->
exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns tx 72 /\
(message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->owns log journal_bytes) /\
forall r,List.In r members ->forall b len,instance_segments r b len ->owns b len.
Proof.
intros D (h & old & fresh & warm & Layout) Ext Cover.
pose proof D as(_ & _ & _ & _ & Hp & _ & _ & _ & (_ & _ & Members & _) & _).
pose proof Layout as(H & Al & Max & BsEnd & TxEnd & Before & Bound & FirstEnd & Bs & Ts & Bl & Tr & W & Group & Nodup & Bounds).
destruct(Ext h old fresh warm Layout)as(G & Ne).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/
exists r,List.In r members /\instance_segments r b len).
exists owns;split.
- exists h,old,fresh,warm;refine(conj H(conj Al(conj Max(conj BsEnd(conj TxEnd(conj Before(conj Bound(conj FirstEnd(conj Bs(conj Ts(conj Bl(conj Tr(conj W(conj _(conj Nodup _))))))))))))))).
+ split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len c k [O|(r & Ir & Seg)] Piece;[exact(proj2(proj1 Group item I)b len c k O Piece)|].
destruct(Cover r Ir)as(q & Iq & Adr).
assert(Iq':List.In q(L++(old++fresh)++warm))by(apply in_or_app;now left).
pose proof(Members r Ir)as((Ready & _) & _).
assert(Eq:r=q)by(apply(reusable_address_unique s hp h);[exact Ready|exact(proj1(proj1 G q Iq'))|symmetry;exact Adr]).
subst r;exact(proj2 G item q (in_or_app _ _ _(or_intror I)) Iq' (fun E=>Ne q item Iq I (eq_sym E)) b len c k Seg Piece).
+ intros b len [B|(r & Ir & Seg)];[exact(Bounds b len B)|].
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exact(row_segment_bounds s hp r b len(proj1(Members r Ir)) Seg).
- split;[left;left;right;auto|split;[now left|]].
intros r I b len B;right;exists r;auto.
Qed.

 
Import Qa0A.
Lemma rollback_directory_with_update {F}(s t:state 64 F)
bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm (alternative:Prop):
rollback_live_w s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
(forall hp outer members owns,
runtime_tables_owning s bs tx msg fence first owns -> owns tx 72 -> owns log journal_bytes ->
(forall r,List.In r members ->forall b len,instance_segments r b len ->owns b len) ->
transaction_storage_directory s tx hp log buf outer members ->rollback_history_at s tx hp log outer members rn ->
(exists top c,w2n hp<=w2n top /\(c=rn \/w2n c=w2n rn+1) /\
transaction_storage_directory t tx top log buf outer members /\ rollback_history_at t tx top log outer members c) \/ alternative) ->
(exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=journal_capacity /\
full_journal_directory t tx floor log buf address prior(w2n c) /\
journal_targets t log(w2n c)(known_journal_table t tx address prior)) \/ alternative.
Proof.
intros (N & Cap & Dir & Targets & Layout & Hist & Ext & RegL) Log Update.
destruct(dir_normalize s tx floor log buf address prior(w2n rn)Dir)
as(hp & outer & members & Reg & Grow & Id & Ds & Ptr & Keys & Inner & Width).
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(runtime_owns_directory_segments s bs pl rows n bo arr tx log builder msg fence first hp buf outer members L Ds Tables Ext)
as(owns & Group & RegionTx & RegionLog & Coverage).
{ intros r I;apply RegL;apply(proj1(Reg _));exists r;auto. }
assert(History:rollback_history_at s tx hp log outer members rn).
{ refine(conj N(conj Cap(conj _(conj Ptr(conj Keys Inner))))).
intros i I;destruct(Targets i I)as(tab & key & prev & W0 & W8 & W24 & K).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold known_journal_table in *;rewrite Id;destruct K as[Off|[A|R]];
[now left|right;now left|right;right;exact(proj2(Reg _)R)]. }
destruct(Update hp outer members owns Group RegionTx (RegionLog Log) Coverage Ds History)
as[(top & c & After & C & Dt & Past)|Other];[left|now right].
destruct Past as(Nt & Ct & T & P & K & I).
exists c;split;[exact C|split;[exact Nt|split;[exact Ct|split]]].
- exists top,outer,members;refine(conj Reg(conj _(conj Id(conj Dt(conj P(conj K I))))));lia.
- intros i Below;destruct(T i Below)as(tab & key & prev & W0 & W8 & W24 & Kn).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold known_journal_table in *;rewrite <-Id;destruct Kn as[Off|[A|R]];
[now left|right;now left|right;right;exact(proj1(Reg _)R)].
Qed.




Import QDT.
End Qdhc.

Module QbVT.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU QY Qay QbX QaV QcU QJ Qaf Qac QbA QcM QgG Qan.
Import Qf0 QaG QhE Qbw Qb9 Qe4 QTi.

Open Scope N_scope.
Local Opaque evaluate.

 


Definition delete_head(p:prog 64):bool:=match p with
|Dec k _ _ (Dec s _ _ (DecCall l _ f _ (Seq _ _)))=>
bool_decide(k=strlit "klen" /\s=strlit "stride" /\l=strlit "leaf" /\f=strlit "htab_find_leaf")
|_=>false end.
Definition delete_name f:=bool_decide(f=strlit "htab_del").
Definition exact_delete(p:prog 64):bool:=match p with
|Call(Some(None,None))f[Var Local a;Var Local b]=>bool_decide(f=strlit "htab_del" /\a=strlit "t" /\b=strlit "slot")
|_=>false end.
Definition wrong_delete p:=QcU.invokes_name(strlit "htab_del")p && negb(exact_delete p).
Definition incorporation_functions:=Eval vm_compute in call_closure 5000 [](QcM.callees system_incorporate_call).
Definition incorporation_callee f:=existsb(fun g=>bool_decide(g=f))incorporation_functions.
Example incorporation_delete_checked:
forallb(declaration_origin delete_head delete_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent delete_head(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry wrong_delete incorporation_callee)(functions guestAst)=true /\
excludes_site wrong_delete incorporation_callee system_incorporate_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Local Opaque guest_table.




 
End QbVT.

Module Qbr4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qaf QT QN Qay QbX QMd Qh8 QaK Qa9 Qan Qb5 Qg4 QbVT QuG Q1d.

Definition journal_body (del:bool):=function_body(if del then guestFn_jdel else guestFn_jset).
Definition update_body (del:bool):=function_body(if del then guestFn_htab_del else guestFn_htab_set).
Definition update_name (del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition update_head (del:bool):=if del then delete_head else setter_header.
Definition journal_helpers:=Eval vm_compute in grow_preparation 16
(source_callees(journal_body true)++source_callees(journal_body false)).
Definition journal_member:=member_name journal_helpers.
Local Lemma journal_scope del writer:
let mark:=is_call_to(update_name writer) in
forallb(excluded_entry mark journal_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)journal_member)(functions guestAst)=true /\
excludes_site(fun _=>false)journal_member(journal_body del)=true.
Proof. destruct del,writer;vm_compute;repeat split;reflexivity. Qed.

Theorem journal_update_origin {F} del writer (s en:state 64 F):
code s=guest_table ->reached(journal_body del)s(update_body writer)en ->
del=writer /\ exists site caller args ls rt,
lreach(journal_body del)s site caller /\calls_here site(update_name writer)args /\
QJ.entry_call caller(update_name writer)args(update_body writer)ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros C At.
assert(Origins:forallb(declaration_origin(update_head writer)(fun f=>bool_decide(f=update_name writer)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent(update_head writer)(fun _=>false))(fun _=>true))(functions guestAst)=true).
{ destruct writer;[exact(conj(proj1 incorporation_delete_checked)(proj1(proj2 incorporation_delete_checked)))|exact setter_incoming_checked]. }
destruct(reached_incoming (update_head writer)(fun _=>false)(fun f=>bool_decide(f=update_name writer))
(proj1 Origins)(proj2 Origins)(journal_body del)s en(update_body writer) C
ltac:(destruct writer,del;reflexivity) ltac:(destruct writer,del;reflexivity) At ltac:(destruct writer;reflexivity))
as(site & caller & Path & _ & [No|(f & args & ls & rt & Name & Call & Enter & Eq)]);[discriminate No|].
apply bool_decide_spec in Name;subst f.
destruct(journal_scope del writer)as(Marks & Calls & Root).
assert(M:is_call_to(update_name writer)site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity. }
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Marks Calls Root C Path M)as L.
split;[|exists site,caller,args,ls,rt;auto].
destruct del,writer;try reflexivity;exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Call);vm_compute;reflexivity.
Qed.
End Qbr4.

Module QcPn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbr4 QuG QBI QDT QJ Qaf QT QN Qb0 Qd1 QaX Qam QHJ Qar QaH QaHP QaR Q4V QaRB Qai1 QgW QbK QiL Qfw QaG Qa2 QaD QpS Qg4 QHL Qbs Qdh Qaj QZ Qae QbB2 QazS Quw Qos Qa9 Qad QaE Qan QQ QY QU QAC QfL Q1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem owner_ordered_journal_updates {F} del (s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp rn off tab:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
owner_hist s tx log ->heap_ptr_at s hp ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In off [16;48;64] ->leaf_table_slot s tx off tab ->has_word s(strlit "t")tab ->
w2n log+journal_bytes<=w2n tab ->ordered_journal_updates(Qbr4.journal_body del)s log.
Proof.
intros M R Hist H N J Cap Before After Ix Slot T Floor.
destruct(Hist hp rn H N off Ix)as(r & Cell & Tr & Apart & _).
rewrite (proj2 Slot) in Cell;injection Cell as Adr.
assert(Layout:forall writer en,reached(Qbr4.journal_body del)s(update_body writer)en ->
if writer then journal_delete_layout en log else journal_set_layout en log).
{ intros writer en At.
destruct(journal_update_origin del writer s en(proj1 M)At)as(<- & site & y & args & ls & rt & L & Call & Enter & ->).
assert(Prefix:runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
has_word y(strlit "t")tab /\journal_older_frame s y hp log /\mapped y).
{ destruct del;[eapply jdel_prefix|eapply jset_prefix];eassumption. }
destruct Prefix as(Ry & Ty & Frame & My).
destruct(targ (Qbr4.journal_body del)s site y (update_name del) args
ltac:(destruct del;[exact(proj2 journal_targs)|exact(proj1 journal_targs)]) L Call)as(rest & ->).
pose proof(hfam_t_value y (update_name del)(strlit "t")rest _ ls rt ltac:(destruct del;cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r)).
{ unfold has_word in *;rewrite Tc,<-Adr;exact Ty. }
destruct Ry as(top & old & fresh & warm & Lay).
pose proof Lay as(Hp & _ & Max & _ & BoundTx & BoundFence & BoundMsg & BoundFirst & _ & _ & _ & TxRows & _ & Gr & _).
destruct(transaction_journal_index off Ix)as(i & spec & AtSpec & Off & _).
destruct(bound_row_nth _ _ _ i spec TxRows AtSpec)as(q & AtQ & SlotQ & _).
assert(Same:gas_cell y tx off=gas_cell s tx off).
{ rewrite <-Off;exact(owner_cell_kept s y bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After
(List.nth_error_In _ _ AtSpec) Frame). }
destruct SlotQ as(_ & CQ);rewrite Off,Same,(proj2 Slot)in CQ;injection CQ as AQ.
assert(TrY:truncate_row y hp r).
{ eapply(truncate_row_segments s y hp r Tr (reached_domain _ _ _ _ (lreach_reached _ _ _ _ L))
(QHL.reached_byte_order _ _ _ _ (lreach_reached _ _ _ _ L))).
intros b len a Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
pose proof(Apart log journal_bytes b len(conj eq_refl eq_refl)Seg)as Gap.
unfold segment_apart in Gap;unfold contained_word in W;apply Frame;lia. }
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
pose proof(proj1(proj1 Gr q Member))as Ready.
assert(Eq:r=q)by(apply(reusable_address_unique y hp top r q (proj1 TrY) Ready);congruence).
subst q.
assert(TrE:truncate_row(set_locals ls(dec_clock y))top r)by(exact(truncate_row_data y (set_locals ls(dec_clock y)) top r eq_refl eq_refl eq_refl (conj Ready(proj2 TrY)))).
destruct del.
- exists top,r;split;[exact TrE|split;[exact Te|congruence]].
- destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 My)in Lookup.
destruct(setter_lookup_words vs ls rt Lookup)as(_ & key & value & _ & _ & K & V).
exists top,r,key,value;split;[exact TrE|split;[exact Hp|split;[exact Max|split;[exact Te|]]]].
split;[exact K|split;[exact V|split;[congruence|lia]]]. }
split;[exact(Layout false)|exact(Layout true)].
Qed.
End QcPn.

Module Qcxt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdhc QcPn Qbr4 Qa0A Qr0 QDT QvM QaH Qaw QaQ Qdh Qrh Qbo2 QJ QQ QG QN QT QaHP Qb9G Qcxo QiL Qwp Qad QaD QoG QB5 QaE Qac QU QY Qar Qab Qw6 Qv0 QazS QaX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem rollback_owner_directory {F} (del:bool) (start s t:state 64 F)
bs pl rows n bo arr tx floor log buf address builder msg fence first ret rn prior L h old fresh warm off tab:
let body:=if del then function_body guestFn_jdel else function_body guestFn_jset in
mapped start ->reached QG.entry_call start body s ->
rollback_live_w s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In off [16;48;64] ->leaf_table_slot s tx off tab ->has_word s(strlit "t")tab ->w2n log+journal_bytes<=w2n tab ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=journal_capacity /\
full_journal_directory t tx floor log buf address prior(w2n c) /\
journal_targets t log(w2n c)(known_journal_table t tx address prior).
Proof.
intros body M At Live Before End Ix Slot T Floor Run.
assert(Region:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;auto).
match goal with |- ?Goal => enough (Choice:Goal \/False) by tauto end.
refine(rollback_directory_with_update s t bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm False Live Region _).
intros hp outer members owns Group Tx Log Coverage D History.
pose proof(transaction_journal_external s bs tx hp log buf outer members msg fence first owns off tab Group Tx Log Coverage D T Ix Slot)as Target.
assert(Good:known_journal_table s tx(table_address outer)members tab hp)by(left;exists off;auto).
pose proof D as(_ & _ & _ & _ & Hp & _ & J & Cap & _).
pose proof Live as(N & _ & _ & _ & Layout & OH & _).
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(owner_ordered_journal_updates del s bs pl rows n bo arr tx log builder msg fence first hp rn off tab
Ms Tables OH Hp N J Cap Before End Ix Slot T Floor)as Updates.
destruct(reached_journal_argument_words del start s(proj1 M)At)as(tab0 & key & _ & K & V).
pose proof Group as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(Bounds tx 72 Tx)as(Low & _ & Bound);destruct(Bounds log journal_bytes Log)as(LogLow & _).
left;destruct del.
- exact(external_jdel_directory s t tx hp log buf outer members rn tab key ret Ms Bound Low LogLow End D History T K Good Target Updates Run).
- destruct(V eq_refl)as(value & Value).
destruct(external_jset_directory s t tx hp log buf outer members rn tab key value ret Ms Bound Low LogLow End D History T K Value Good Target Updates Run)
as(stop & c & Grow & Inc & Dir & Last).
exists stop,c;exact(conj Grow(conj(or_intror Inc)(conj Dir Last))).
Qed.
End Qcxt.

Module QcPo.
Import Qb2j Qaw.
Import Qam.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QJ QQ Qad Qae Qab QG QaH Qam QaD QaE QaX Qd1 Qb0 Qht QbK Qjq QDT Qyh QFe QGM QHl QGu Qaut QbKY Qr0 Q85 Qcxt Qa0A QaHP QbdA Q5k QgW QaJ QnM Qr9 QiL Qaj QBI Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbi QH8 Qb2 Qbd Qaw Qbl QbT QiX Qlw Qh4 QAC Qaut Qfw Q4V Qah Qbve Qha Qag Qv0 QiL Qb0.
Import QZ QpF QagC.
Theorem owner_jdel_rows {F}(start s t:state 64 F) off tab key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached QG.entry_call start(function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
List.In off[16;48;64] ->leaf_table_slot s tx off tab ->P s ->
w2n log+journal_bytes<=w2n tab ->
P t /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K Ioff Slot Live Floor.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pfloor).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
assert(W:rollback_live_w s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)
by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(rollback_owner_directory true start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c & _ & Nt & Capt & Dt & Tgt).
destruct D as(h0 & outerMap & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & _ & _ & _ & H0 & _ & Jl & Jc & _).
pose proof(heap_fold s hp h0 H H0)as ->.

assert(Fit1:w2n rn+1<dimword 64)by(change journal_capacity with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r & Sr & Trw & Apl & _).
assert(Ar:table_address r=tab)by(destruct Slot as(_ & Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(G:=L++(old++fresh)++warm)in *.
assert(IoG:List.In r G)by(apply in_or_app;right;exact Ir).
set(Region:=fun b len=>(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q G /\table_address q<>table_address r /\instance_segments q b len).
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,instance_segments q c0 k ->88<=w2n c0 /\24<=k /\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->contained_word b len x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_ & _ & B3);unfold contained_word in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity))as(_ & _ & B3).
unfold contained_word in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_ & _ & B3).
pose proof(proj2(proj1 Gr q I)log journal_bytes b len Ol Sg)as Sp.
unfold contained_word,segment_apart in *;split;lia. }
assert(OutO:forall b len x,Region b len ->contained_word b len x ->~instance_cell r x).
{ intros b len x Rg Cx(b' & n' & Sg & C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sq)]]].
- pose proof(proj2(proj1 Gr r IoG)bs 80 b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr r IoG)tx 72 b' n' Otx Sg)as Sp;unfold contained_word,segment_apart in *;lia.
- pose proof(proj2(proj1 Gr r IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity)Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- pose proof(proj2 Gr r q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold contained_word,segment_apart in *;lia. }
set(Q:=fun u:state 64 F=>owner_hist u tx log /\(forall b len x,Region b len \/(owns b len /\~(w2n log<=w2n x<w2n log+journal_bytes)) ->contained_word b len x ->memory u x=memory s x) /\
exists stop,heap_ptr_at u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\truncate_row u stop r).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox & Kx & stop & Px & Ax & Sx & Trx);split;[exact(hist_eqs x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold heap_ptr_at;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(truncate_row_data x y stop r Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)Trw)))]]).
destruct(jdel_hist_actual_gen2 Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)
as(Ot & Kt & stop & Pt & At' & Span & Trt).
{ intros en u v Ncap OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:truncate_row en top0 r).
{ apply(truncate_row_raise_bound en hp top0 r);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(Apl log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Tn':has_word en(strlit "t")(table_address r))by(rewrite Ar;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+journal_bytes<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=journal_capacity).
{ rewrite w2n_add_small by exact Fit1;lia. }
assert(TxCell:forall j,j+8<=72 ->gas_cell en tx j=gas_cell s tx j).
{ intros j Lo;unfold gas_cell.
assert(Wa:w2n(tx+n2w j)%w=w2n tx+j)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(SlotEn:gas_cell en tx off=Word tab).
{ rewrite TxCell;[exact(proj2 Slot)|cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
split;[|split].
- exact(proj2(owner_del_fwd en u bs pl rows n bo arr tx log builder msg fence first (rn+n2w 1)%w v off
Ren OHen After Cc Cen Ioff ltac:(rewrite SlotEn;exact Tn) Men Run2 Cu)).
- pose proof(runtime_delete_writes en u r top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x [Rg|(Owned & Away)] Cx.
+ rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1 & B2);exact(OldEn x B1 B2).
+ rewrite(Wd x).
* apply OldEn;[pose proof(Bnd b len Owned);unfold contained_word in Cx;lia|exact Away].
* intros(b' & n' & Sg & C').
pose proof(proj2(proj1 Gr r IoG)b len b' n' Owned Sg)as Sp.
unfold contained_word,segment_apart in *;lia.
- destruct(linked_member_delete en u top0 r v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct & Lt).
exists top0;split;[unfold heap_ptr_at in *;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq & Wq & Wide & _);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qah.run_keeps_key _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(destruct Dt as(_ & _ & _ & _ & _ & _ & (Ts2 & _) & _);rewrite Ts,Ts2;reflexivity).
destruct(rt_member_replace3 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r stop Lay Gr Ne Ir Pt At' Span Gbs Gts Dom Byt (fun b len a Reg=>Kt b len a (or_introl Reg))
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt & Et).
split.
2:{ intros b len a Owned Cell Away;exact(Kt b len a (or_intror(conj Owned Away)) Cell). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QcPo.

Module Qckq.
Import Qb2j Qaw.
Import Qam.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QJ QQ Qad Qae Qab QG QaH Qam QaD QaE QaX Qd1 Qb0 Qht QbK Qjq QDT Qyh QFe QGM QHl QGu Qaut QbKY Qr0 Q85 Qcxt Qa0A QaHP QbdA Q5k QgW QaJ QnM Qr9 QiL Qaj QBI Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZ QpF QagC.
Theorem owner_jset_rows {F}(start s t:state 64 F) off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached QG.entry_call start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.In off[16;48;64] ->leaf_table_slot s tx off tab ->P s ->
w2n log+journal_bytes<=w2n tab ->
(forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->
resident_table_query tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r)) ->P t /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pfloor).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
assert(W:rollback_live_w s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)
by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(rollback_owner_directory false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c & _ & Nt & Capt & Dt & Tgt).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & _ & _ & _ & H0 & _ & Jl & Jc & _).
pose proof(heap_fold s hp h0 H H0)as ->.

assert(Fit1:w2n rn+1<dimword 64)by(change journal_capacity with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r & Sr & Trw & Apl & _).
assert(Ar:table_address r=tab)by(destruct Slot as(_ & Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query;rewrite <-Ar in Query.
destruct(jset_records_with_arguments QG.entry_call start s t hp log rn tab ret M H Lim ltac:(lia) Jl Jc N T Al At Run)
as(_ & _ & _ & _ & _ & _ & Room & _).
set(Q:=fun u:state 64 F=>(runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\owner_hist u tx log) /\
exists stop r',heap_ptr_at u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row u stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx & Ox) & stop & r1 & Px & Ax & Sx & E1 & E2 & E3 & Tx1 & Apx).
split;[split;[exact(rt_same x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(hist_eqs x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(truncate_row_data x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold heap_ptr_at;rewrite Gg;exact Px. }
destruct(jset_hist_actual_gen Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)
as((Rt & Ot) & stop & r' & Pt & At' & Span & Ea & Eb & Es & Rd0 & ApT).
{ intros en u v OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.

assert(Tre:truncate_row en top0 r).
{ apply(truncate_row_raise_bound en hp top0 r);[|exact(proj1 S0e)].
apply(truncate_row_segments s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(row_segments_below s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold contained_word in C;lia|].
pose proof(Apl log journal_bytes b len(conj eq_refl eq_refl)Sg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Tn':has_word en(strlit "t")(table_address r))by(rewrite Ar;exact Tn).
assert(QueryEn:resident_table_query(table_address r)top0(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r))by(eapply resident_raise;[exact Query|exact(proj1 S0e)]).
assert(SlotEn:gas_cell en tx off=Word(table_address r)).
{ destruct(transaction_journal_index off Ioff)as(i & spec & S & Off & _).
pose proof(owner_cell_kept s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After
(List.nth_error_In _ _ S)OldEn)as Keep.
change(gas_cell en tx(record_offset spec)=gas_cell s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=journal_capacity)by(rewrite w2n_add_small by exact Fit1;lia).
apply(owner_set_fwd en u bs pl rows n bo arr tx log builder msg fence first (rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(heap_fold en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(reusable_address_unique en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(owner_reloc en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)
as(stop & r1 & P1 & A1 & S1 & E1 & E2 & E3 & T1 & Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n heap_limit)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
pose proof Rt as(h2 & o2 & f2 & w2 & Lay2).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & Gb2 & Gt2 & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Gb1 & Gt1 & _).
assert(Tr:has_word s(strlit "t")(table_address r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(jset_group_frame QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(rt_member_replace3 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span
ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt
Kt
Ea Eb Es Rd ApT)as(_ & Et).
split.
2:{ exact(jset_owned_words QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L
Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End Qckq.

Module QcPp.
Import Qb2j Qaw.
Import Qam.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qckq Qr0 QnM QbPX QN QT QJ QQ QG QY QU Qad Qaz QaE Qdh Qaj Qar QaD Q4V QaR QaJ Qa2 QbK QaH Qb0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QpF.
Theorem transient_journal_set_rows {F}(start s t:state 64 F) tab value ret
bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
reached QG.entry_call start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->has_word s(strlit "value")value ->
leaf_table_slot s tx 64 tab ->w2n log+journal_bytes<=w2n tab ->P s ->P t /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a).
Proof.
intros P M Before Low After At Run T K V Slot Floor Live.
refine(owner_jset_rows start s t 64 tab (block_key_address bs) value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia) Low Before After At Run T K V ltac:(cbn;tauto) Slot Live Floor _).
intros hp r Hp Adr Tr.
destruct Live as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
pose proof(heap_fold s hp top Hp H)as Eq;subst top.
destruct(bound_row_nth _ _ _ 7%nat (Build_record_table 64 52 56 8) Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(gas_cell s tx 64=Word(table_address q))in Val;rewrite(proj2 Slot)in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(reusable_address_unique s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;rewrite <-Adr.
apply(rollback_sk_buffer_resident_query s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Iq).
change(table_bytes r=52)in Width;lia.
Qed.
End QcPp.

Module Qbvw.
Import Qb2j Qaw.
Import Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QEU QY QT QU QBI QsP QpF Qlb QaE QaD QQ QcPo Qg9 Qaf Qan Qbo2 QJ Q4V QN QG Qaz QaJ QcPp Qau Q6g.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Lemma transient_key_entry {F}(u:state 64 F) f arg rest b ls rt key:
code u=guest_table ->f=strlit "jset" \/f=strlit "jdel" ->
has_word u(strlit "k")key ->
QJ.entry_call u f(arg::Var Local(strlit "k")::rest)b ls rt ->
has_word(set_locals ls(dec_clock u))(strlit "key")key.
Proof.
intros C Kind K (vs & A & L & _).
cbn[extra.OPT_MMAP]in A.
destruct(eval u arg)as[v|];[|discriminate].
unfold has_word in K;cbn[eval]in A;rewrite K in A.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in A;[|discriminate];injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(S:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_jdel,One)))by(vm_compute;reflexivity).
destruct Kind as[->| ->];[rewrite S in L|rewrite D in L].
all: destruct(_&&_)%bool eqn:Sh in L;[injection L as _ <- _|discriminate L].
all: apply andb_true_iff in Sh as(_ & R);apply bool_decide_spec in R.
all: repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
all: match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
all: unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Definition transient_tab:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]).

Theorem transient_tail_rows {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
(forall tab,gas_cell u tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
P u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->P t /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory u a).
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
destruct(bound_row_nth _ _ _ 7%nat (Build_record_table 64 52 56 8) Tx eq_refl)as(q & _ & (Dom & _) & _).
set(en:=set_locals ls(dec_clock u))in *.
assert(SlotE:leaf_table_slot en tx 64 tab)by exact(conj Dom Slot).
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Back:P z ->P (empty_locals(set_locals(locals u)z)))by exact(rows_frame_step z (empty_locals(set_locals(locals u)z)) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl).
assert(Post:P z /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory z a=memory en a));[|exact(conj(Back(proj1 Post))(proj2 Post))].
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qg9.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
exact(transient_journal_set_rows start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M Before Low After Visit Body T K V SlotE (Floor tab Slot) Inp).
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
exact(owner_jdel_rows start en z 64 tab (block_key_address bs) v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia) Low Before After Visit Body T K ltac:(cbn;tauto) SlotE Inp (Floor tab Slot)).
Qed.
End Qbvw.

Module Qcxu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw QaCb QEU Qdhb Qbvw Qas QU Qbl QBI QsP QpF Qlb QaE QQ Qg9 Qaf Qan Qbo2 QJ QN QG Qaz Qau Q6g.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem transient_tail_pair {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet stop:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=lower ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site builder owns G M At Kind Before After IdxLo FloorLo Key Rows Pair Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
pose proof(beacon_runtime_frame u en bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl Pair)as Pe.
apply(beacon_runtime_frame z (empty_locals(set_locals(locals u)z)) bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl).
refine(transient_journal_pair start en z bs pl rows n bo arr tx log buf cell dir lower msg fence first packet stop
floor kbuf address lo L tab v M Pe Inp Before After IdxLo FloorLo Slot T K _).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qg9.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End Qcxu.

Module QaCK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbhB QaOU QbPY QnM QG4 QpF QaE Qa8 QN Qaz Qad.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.



Theorem key_buffer_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n buf)52 ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros buf Low High After G D B W Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Keep:forall a,wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(rollback_footprint_sk_buffer s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia) I)as Away.
apply W;fold buf in Away;lia. }
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
destruct(wfootprint_tables s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G) ltac:(now rewrite G) RM Ext)as((top & old' & fresh' & warm' & New) & Et).
pose proof(heap_fold t hp top Pt(proj1 New))as E;subst top.
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New (N.le_refl _) After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QaCK.

Module Qbo4.
Import QbhA QbLr Qcxu QaCb Qas Qbl Qbd.
Import Qaw.
Import Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbP Qbp QaA QEU QaCK Qa0D QaJO Qbvw Qdv QY QT QU Qn5 QcP QnM QpF QZ Qlp Qt5 Qlb QaE QQ Qa7 Qat Qab Qya Qg9 QJ Qac Qaa QN Qa9 QG Qaz Qbv Qzm Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=
forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet last in
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
G s ->G t.

Theorem transient_rows {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret:
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
(forall tab,gas_cell e tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->P t /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e t /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->memory t a=memory e a).
Proof.
intros P M0 At (Early & _) KeyGap After Sk Floor So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qlb.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
assert(Pair2:beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e x2).
{ intros buf cell dir lower packet last -> IdxLo FloorLo owns Inv Pair.
refine(beacon_key_buffer e x2 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns
(block_key_address bs) 52 M Pair R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_intror Early) _
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W).
exists (block_key_address bs),64;split;[left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity|lia]. }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,gas_cell x2 tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab S;apply Floor;unfold gas_cell in *;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>P u /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e u /\(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->memory u a=memory e a)).

assert(Move:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Eq (R0 & PairX & Cells);split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After Eq R0)|].
split.
- intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
exact(beacon_runtime_frame x y bs pl rows n bo arr tx log buf cell dir msg fence first lower owns Eq
(PairX buf cell dir lower packet last E IdxLo FloorLo Pair)).
- intros b len a Rg Cell Away Gap;rewrite(f_equal (@memory 64 _)Eq:memory y=memory x);exact(Cells b len a Rg Cell Away Gap). }
lazymatch goal with |- P ?st /\ _=>change(Post st)end.
eapply(Move t2);[reflexivity|].
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- destruct(transient_tail_rows start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before Low After K2 F2 R2 Ey)as(Done & Cells).
split;[exact Done|split;[|intros b len a Rg Cell Away Gap;exact(eq_trans(Cells b len a Rg Cell Away)(W a Gap))]].
intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
exact(transient_tail_pair start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After IdxLo FloorLo K2 R2 I2 Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,gas_cell x5 tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab S;apply F2;unfold gas_cell in *;rewrite Keep in S by lia;exact S. }
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
destruct(transient_tail_rows start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before Low After K5 F5 R5 Rest)as(Done & Cells).
+ split;[exact Done|split].
{ intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
assert(P2:heap_ptr_at x2 h).
{ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:heap_ptr_at x5 stop)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(M2:mapped x2)by exact(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ L2)).
assert(I5:Inv x5).
{ refine(beacon_journal_transfer x2 x5 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns h stop
M2 I2 P2 P5 _ ltac:(lia) Before After IdxLo FloorLo _ _ _ _ _ (eq_trans D5 D4') (eq_trans B5 B4) (fun a B _=>Keep a B)).
- unfold stop,heap_next;apply aligned_align.
- left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity.
- apply RestG;discriminate.
- apply RestG;discriminate.
- apply RestG;discriminate.
- intros [];apply RestG;discriminate. }
exact(transient_tail_pair start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After IdxLo FloorLo K5 R5 I5 Rest). }
intros b len a Rg Cell Away Gap.
rewrite (Cells b len a Rg Cell Away),<-(W a Gap);apply Keep.
pose proof(Bnd b len Rg);unfold contained_word in Cell;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qbo4.

Module QaOZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import Qbp Qag Qcc QeX Qbt Qyn QbC Qa4 Qbg Qa7 Qan Qab Qaf.
Import Qmf Qa9.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem checked_mapped_lexical_exit:invariant_check neutral_statement allow root=true ->
forall r t,P start ->evaluate(root,start)=(r,t) ->launch_flow r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\mapped u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Mu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Mu & Du & Bu & Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->calls_here site f args ->preserves_lexical_invocation root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(lreach_reached _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[exact Mt|].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t (reached_root _ _) E)as(D & B);apply(Get t D B).
eapply(ProofBatch0063.Qmf.lexical_check_sound root start Lift Same (proj1 mapped_start) allow Calls root Check start r t).
- constructor.
- exists start;repeat split;try reflexivity;try exact Init;apply mapped_start.
- exact E.
- exact Flow.
Qed.
End effect_proof.

Import QbLr Qbo4 QaCb Qby Qbd QaE Qlj Qac.
Lemma beacon_pair_low {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros M Before After Dom Byte Keys Index Words buf cell dir floor packet stop -> IdxLo FloorLo owns G Pair.
pose proof(proj1 Pair)as(hp & _ & _ & _ & H & A & Max & _).
refine(beacon_journal_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp
M Pair H _ A (conj(N.le_refl _)Max) Before After IdxLo FloorLo _ _ _ _ _ Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros [];[exact Index|apply Keys;cbn;tauto].
- intros a Bound _;apply Words;exact(N.le_trans _ _ _ Bound Max).
Qed.
Lemma beacon_pair_then {F}(x y z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let P:=beacon_pair_step bs pl rows n bo arr tx log builder msg fence first(F:=F) in
P x y ->P y z ->P x z.
Proof.
intros P A B buf cell dir floor packet stop E I L owns G Pair.
exact(B buf cell dir floor packet stop E I L(A buf cell dir floor packet stop E I L Pair)).
Qed.
Lemma beacon_pair_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
beacon_pair_step bs pl rows n bo arr tx log builder msg fence first x y.
Proof.
intros Frame buf cell dir floor packet stop E I L owns G Pair.
exact(beacon_runtime_frame x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Frame Pair).
Qed.
End QaOZ.

Module QaZl.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QKr QaKt QkI QT Qub QuG QgS QlQ Qan Qac QN Qa9.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Definition before_storage_calls f:= List.existsb(fun n=>bool_decide(f=n))
(List.map strlit ["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"]).
Definition storage_binding:=bind_key(strlit "v").
Definition storage_phrase:=Eval vm_compute in match first_mark_before_call storage_binding (strlit "get_storage")
(function_body guestFn_op_sload) with Some p=>p|None=>Skip end.
Local Example before_storage_checked:contextual_prefix_check (fun _=>false) storage_binding before_storage_calls
(function_body guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem sload_before_get {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=guest_table ->P(state_frame h) ->
lexical_frame_calls (function_body guestFn_op_sload) h P before_storage_calls ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
P(state_frame x) /\site=storage_phrase.
Proof.
intros C Init Calls At Here.
destruct(first_mark_run storage_binding (strlit "get_storage") (function_body guestFn_op_sload)
storage_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) storage_binding before_storage_calls _ _ _ _ C
ltac:(intros p Bad;discriminate) Calls Prefix before_storage_checked (lr0 _ _) Init)as Ready.
unfold storage_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(b & ls & rt & v & u & _ & _ & _ & _ & Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QaZl.

Module Qa4t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qaw QbhB QaOU Qyh QnM QG4 QpF QaE Qdh Qa8 Qbd QaH QN Qam Qar Qad Qb0.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.



Theorem rollback_footprint_evm_buffer {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a (buf:word 64):
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n a+8<=w2n buf \/w2n buf+32<=w2n a.
Proof.
intros (hp & old & fresh & warm & Layout) Low BsBuf Log Tx Fp.
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & _ & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
assert(Buf:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold contained_word in *;try lia.
assert(Away:segment_apart (n2w 88) (w2n bs+80-88) b len);[|unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- destruct(Ext h os fs ws Lay)as(G & _);exact(proj2(proj1 G r I)_ _ b len Buf Seg).
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)_ _ b len Buf Seg).
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(table_address r) /\truncate_row s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
unfold segment_apart;change(w2n(n2w 88:word 64))with 88;left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem evm_buffer_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L (buf:word 64):
88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n buf)32 ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Low High Before After G D B W Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Keep:forall a,wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(rollback_footprint_evm_buffer s bs pl rows n bo arr tx log builder msg fence first kbuf a buf RM Low High Before ltac:(lia) I)as Away.
exact(W a Away). }
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
destruct(wfootprint_tables s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G) ltac:(now rewrite G) RM Ext)as((top & old' & fresh' & warm' & New) & Et).
pose proof(heap_fold t hp top Pt(proj1 New))as E;subst top.
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New (N.le_refl _) After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qa4t.

Module QcPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qaw QfB Qa3 QY QZ QaD Qdh Qa7 Qto QbK QaH QN Qam Qar Qaz Qad Qbe Qd1 Qb0 Qae.
Open Scope N_scope.


Local Opaque evaluate guest_table.

Lemma sload_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr (kb:word 64):
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n heap_limit ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory t a=memory s a) ->
account_block_key s bs addr ->account_block_key t bs addr.
Proof.
intros (h & old & fresh & warm & Layout) K88 Fit
(Lo & End) Gl Dom Byte W.
pose proof Layout as(H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Keep:forall hp q,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address q) ->truncate_row s hp q ->
heap_ptr_at t hp /\leaf_table_slot t bs 72(table_address q) /\truncate_row t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready & Away).
assert(q=actual)by(apply(reusable_address_unique s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;split;[unfold heap_ptr_at;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- apply(truncate_row_segments s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a
(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len (or_introl(active_key_region bs pl rows n bo arr tx log builder)) Seg).
unfold contained_word,segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros [((hp & q & P & S & Tr & Size) & Low & High)|(hp & q & P & S & Tr & Size & Pos)];
destruct(Keep hp q P S Tr)as(Pt & St & Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
End QcPq.

Module Qa61.
Import QL1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QkG QaEs Qa4t QbhA QVw Qati QpX QcPq QaCK Qas QY QpF QZ QaE QQ QqH Qa7 Qkz Qa8 Qto QN Qaz Qgy Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma evm_catalog (s t:state 64 F)(kb:word 64):
mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)evm_key_name=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair & (Warm & Fields) & Early).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp & os & fs & ws & H & A & Max & BT & TF & FM & MF & FH & _).
split.
- refine(beacon_key_buffer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32
M Pair RM Low ltac:(lia) L ltac:(lia) ltac:(left;lia) _ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply W;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_ [_ [_ [[_ Key] _]]]]];try rewrite frame_slot_offset by lia;try lia.
specialize(Key kb KH);lia.
Qed.


 
Lemma sload_buffer_step (x y:state 64 F)prior kbuf address lo items (kb:word 64):
let builder:=BuilderKeyBuffer buf in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped x ->G x ->R x ->FLOOKUP(globals head)evm_key_name=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
G y /\R y /\
(forall addr,account_block_key x bs addr ->account_block_key y bs addr) /\
forall ws cache,cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n heap_limit ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y /\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M
(conj Gl(conj D(conj B H))) Gx).
- exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After
(conj Gl(conj D(conj B H))) Rx).
- exact(evm_catalog x y kb M Gx PL KH K88 ltac:(lia) Before ltac:(lia) O BA Low Gl D B H).
- exact(evm_buffer_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)
Before After Gl D B H Rx).
- exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia) O BA Low Gl D B H).
- exact(key_buffer_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(sload_key_frame x y bs pl rows n bo arr tx log builder msg fence first addr kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
K88 ltac:(lia) Order Gl D B W).
- intros ws cache C;exact(cache_prefix_frame x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia) Order Gl D B W).
Qed.
End Getter.
End Qa61.

Module QaN0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qaw QaOU QaGb Qa3 QHX QakG Qb8 QY QT QU QnM QlK QQ QbK Qak5 Qkq QAy Qari Qbi QaH QaQ QN Qam Qar Qj3 QaJ Qpg Qad QaX Qbe QaR Qb0.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.

 
Definition warm_binding {F}(s:state 64 F)msg r:Prop:=
gas_cell s msg 152=Word(table_address r) \/ gas_cell s msg 160=Word(table_address r).

Lemma warm_binding_spec {F}(s:state 64 F)msg r:
warm_binding s msg r ->
exists spec,List.In spec message_access_rows /\gas_cell s msg(record_offset spec)=Word(table_address r).
Proof.
intros [A|K].
- exists(Build_record_table 152 20 24 4);split;[now left|exact A].
- exists(Build_record_table 160 52 56 4);split;[right;now left|exact K].
Qed.

 
Import Qjq Qxz.

Definition warm_query r hp key :=
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) \/
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r).

Theorem warm_query_owned {F}(s t:state 64 F)bs tx msg fence first r hp key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
mutable_cells s t tx hp /\exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M (h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run.
pose proof(heap_fold s hp h0 H Ptr)as E;subst h0.
destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(reusable_address_unique s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(reusable_set_segment s t hp r key value ret (proj1 Row) H Max M ArgD Key Val Run)as Keep.
assert(Mutable:mutable_cells s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(journal_mutable_spec off I)as(specQ & InSpec & Mut & E);subst off.
destruct(row_binding_member s tx tx_rows fresh specQ Tx InSpec)as(preR & row & postR & Parts & (Sq & _)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(reusable_address_unique s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
rewrite Eq in Gr,ND.
destruct(setter_layout_globals s t hp ret M H A Max Run)as(_ & top & P & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Next:exists arrays,reusable_instance_group t top owns(front++replace_arrays r arrays::post) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ assert(Cases:truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order)).
{ destruct Q as[Regular|Resident].
- exact(public_set_supported_key s t hp r key (Word value) ret Row H A Max Regular M ArgD Key Val Run).
- exact(resident_query_truncate_result s t hp r key value ret Row H A Max Resident M ArgD Key Val Run). }
destruct Cases
as[Same|(ns & ord & stop & Ps & _ & Grown)].
- exists(table_arrays_at r);replace(replace_arrays r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(raise_row_bound _ _ _ _ Same(proj1 Span))as New.
exact(bounded_segment_member s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(heap_fold t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(relocated_segment_member s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays & Group & W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,fresh,(pre++replace_arrays r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(updated_row_bindings t msg _ pre r post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
*
replace ((old++fresh)++(pre++replace_arrays r arrays::post))with(front++replace_arrays r arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem warm_set_owned {F}(s t:state 64 F)bs tx msg fence first r hp key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
mutable_cells s t tx hp /\exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros B T F0 M Tables Slot Row H Q ArgD Key Val Run.
exact(warm_query_owned s t bs tx msg fence first r hp key value ret owns B T F0 M Tables Slot Row H
(or_introl Q) ArgD Key Val Run).
Qed.
End QaN0.

Module Qckr.
Import Qa4j QaFF QaXP Qap.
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
Import Qaw Qbj QbhA QpX QaN0 Qa3 Qby Qas Qb8 QY QT QaW QU Qbl QnM QZ QQ Qkz QqG Qa2 Qbd QbK QbE Qkq Qari Qbi QaH QN Qam Qar Qtf Qpg Qfm Qad QaX Qgy Qbe QaR Qb0 QbW QBR.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_warm_catalog {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) BL DirLo IxLo TxLo Slot Tr Hs Q T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(warm_set_owned s t bs tx msg fence first r hp key value ret owns BsO TxO FenceO M (proj1 Pair) Slot Tr Hs Q T K V Run)
as(Post & Words & _ & top & Hst & Grow).
pose proof Pair as((h0 & old & fresh & warm & Ptr & A & Lim & BsTx & TxEnd & FM & MF & FH & Bs & Ts & L1 & L2 & L3 & GrL & ND & Bounds) & Cat & P & h & st & H & Nx & Rst & Upper).
assert(h0=hp)by exact(heap_fold s hp h0 Hs Ptr);subst h0.
pose proof(w2n_lt hp)as Hdim.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Names:forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)).
{ intros flag;exact(full_globals_sound (builder_index_name flag) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(destruct flag;vm_compute;reflexivity) s t _ (proj1 M) Run). }
pose proof(full_globals_sound (strlit "bal_accounts") _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run)as Ac.
pose proof(reusable_set_segment s t hp r key value ret (proj1 Tr) Hs Lim M T K V Run)as Keep.
assert(Ir:List.In r warm).
{ destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec L3 Member)as(pre & item & post & Eq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(I:List.In item warm)by(rewrite Eq;apply in_elt).
assert(item=r)by exact(reusable_address_unique s hp hp item r(proj1(proj1 GrL item(in_or_app _ _ _(or_intror I))))(proj1 Tr)(eq_sym Di)).
congruence. }
assert(Early:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a).
{ pose proof(warm_header_after_message s msg warm L3 (proj1 Warm0)(proj2 Warm0)r Ir)as Low.
pose proof(Bounds bs 80 BsO).
intros a L U;apply(Keep bs (w2n fence-w2n bs) a);try lia;[|unfold contained_word;lia].
apply(proj1(apart_as_segments (fun b len=>b=bs /\len=w2n fence-w2n bs) r));[|split;reflexivity].
intros b len c k0 [-> ->] Seg;pose proof(reusable_table_start s hp r c k0 (proj1 Tr)Seg);unfold segment_apart;lia. }
assert(Ready:forall q,List.In q(old++fresh) ->reusable_instance_ready s hp q)
by(intros q I;exact(proj1(proj1 GrL q(in_or_app _ _ _(or_introl I))))).
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|exact(conj Dom(fun a=>Words bs 80 a BsO))|exact L1].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|exact(conj Dom(fun a=>Words tx 72 a TxO))|exact L2].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Peers:forall q,List.In q(old++fresh) ->forall b len a,instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q I b len a Seg C.
pose proof(nodup_app_distinct _ _ q r ND I Ir)as Ne.
pose proof(proj2 GrL r q (in_or_app _ _ _(or_intror Ir))(in_or_app _ _ _(or_introl I)) (not_eq_sym Ne))as Peer.
destruct(Ready q I)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) C). }
split.
2:{ split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x CellX;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as Ppl.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
}
split;[exact Post|split].
- exact(key_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst Grow ltac:(lia) BsTx Ac (Names false) Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready Peers).
- assert(h=hp)by(unfold heap_ptr_at in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:instance_ready t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live Grow W eq_refl Dom Be).
intros b len a Seg C;destruct(instance_span s hp st b len (conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold contained_word in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
assert(Rv:forall q,List.In q(old++fresh) ->reusable_instance_ready t top q).
{ intros q I;exact(proj1(proj1(runtime_group_data_frame s t hp top owns (old++fresh)
(reusable_rows_by_membership s hp owns _ _ (fun x J=>in_or_app _ _ _(or_introl J)) GrL)
Grow Dom Be (fun x b len a J=>Peers x J b len a)) q I)). }
assert(old'=old)by(apply(reusable_rows_unique t hp' top bs _ old' old B' Bt);intros q I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(reusable_rows_unique t hp' top tx _ fresh' fresh T' Tt);intros q I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qckr.

Module Qa8J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qaw QaZf QaOU QaN0 QY QT QaW QU Qn8 QnM QpF QaE QiL QQ QgC Qari QN Qam Qar Qpg Qad QaX Qb0.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma set_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_htab_set,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_htab_set)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.


Lemma warm_query_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(warm_query_owned s t bs tx msg fence first r hp key value ret O BsR TxR MsgR M Tables Slot Tr H Q T K V Run)
as(Own & Keep & Mutable & stop & Ptr & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(set_journal_globals s t _ (proj1 M) Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.

Lemma warm_set_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
exact(warm_query_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret
M After Rows Slot Tr H (or_introl Q) T K V Run).
Qed.
End Qa8J.

Module QcPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qa3 QY QT QU QLD QaD Qdh QQ Qto QbK Qari QaH QN Qar Qbe QciI Qb0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma warm_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r warm ->account_block_key s bs addr ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->account_block_key t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Gr & ND & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R & Apart).
assert(Peer:forall q,truncate_row s hp q ->leaf_table_slot s bs 72(table_address q) ->apart_from(instance_segments q)r).
{ intros q Row Slot.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;now left).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(nodup_app_distinct _ _ _ _ ND Io I(eq_sym Eq)). }
destruct Key as[(Idx & Lo & Hi)|Heap].
- left;split;[|auto].
exact(set_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret RM Idx H R Apart Peer M T K V Run).
- right;exact(set_keeps_heap_block_read s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Heap H R Apart Peer M T K V Run).
Qed.
End QcPr.

Module QbG0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qdq QfB Qa3 QY QU QZ QLD QaD QQ Qa7 Qa8 Qto Qg6 Qac QbK QaH QN Qam Qar Qaz QaJ Qad Qbe QMK QaR Qd1 Qb0.
Open Scope N_scope.


Local Opaque evaluate guest_table.

 
Lemma buffer_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n(block_key_address bs))52 ->
account_block_key s bs addr ->account_block_key t bs addr.
Proof.
intros (h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
(Lo & End) Gl Dom Byte W.
assert(Keep:forall hp q,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address q) ->truncate_row s hp q ->
heap_ptr_at t hp /\leaf_table_slot t bs 72(table_address q) /\truncate_row t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready & Away).
assert(q=actual)by(apply(reusable_address_unique s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;split;[unfold heap_ptr_at;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite W;[exact(proj2 Slot)|]].
left;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- apply(truncate_row_segments s t hp actual Row Dom Byte).
intros b len a Seg [L U].
specialize(Away _ _ b len (or_introl(active_key_region bs pl rows n bo arr tx log builder)) Seg).
unfold segment_apart in Away;apply W;lia. }
intros [((hp & q & P & S & Tr & Size) & Low & High)|(hp & q & P & S & Tr & Size & Pos)];
destruct(Keep hp q P S Tr)as(Pt & St & Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.

Lemma transaction_storage_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs addr ->mapped s ->has_word s(strlit "k")key ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->account_block_key t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct C as[(Linked & Lo & Hi)|C].
- left;split;[|auto].
exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first row "k" key G Linked Member M Key Run).
- right.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(heap_block_read_frame fin t _ _ Exit).
exact(transaction_set_keeps_heap_block_read en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(heap_block_read_frame s en _ _ Entry C) Member SlotE Me T K V Body).
Qed.
End QbG0.

Module QaCL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdq Qaw Qbp QaA Qky QcA QQV Q1i QkG QY QT QU Qba QcP Qbg QFo Qsf Qdh QQ Qcv Qa7 QgW Qa8 Qat Qab Qbn Qac Qag QSP QOL QN Qam Qar Qaz QaJ Qad Qao QaR Qb0 Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Lemma cache_data_eq {F}(s t:state 64 F) ws row kb bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
cache_prefix s ws row kb bs pl rows n bo arr tx log builder msg fence first ->cache_prefix t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq D B;refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first s t _ _ D B _).
- intros k _;now rewrite(f_equal snd Eq:globals t=globals s).
- now rewrite(f_equal snd Eq:globals t=globals s).
- intros q _;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma cache_code_key_frame {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
unchanged_around_bytes x y (w2n(block_key_address bs))52 ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h & H & A & Cap & Low & Ready) & Clear & Gap & hp & old & fresh & warm & Layout & Sep)
(Lo & Hi) G D B W.
split.
- exists h;split;[unfold heap_ptr_at;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(cache_regions_frame x y h h ws item Ready (N.le_refl _) ltac:(now rewrite G) D B _).
intros b len a R C;specialize(Clear b len R);unfold contained_word,segment_apart in *;apply W;lia.
- split;[exact Clear|split;[exact Gap|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P & Al & Lim & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & Gr & _).
assert(Py:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite G;exact P).
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout
Py Al (conj(N.le_refl _)Lim) ltac:(now rewrite G) ltac:(now rewrite G) D B _).
intros a [C|[C|[C|(r & b & len & I & S & C)]]];apply W;unfold contained_word in C;try lia.
assert(Key:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold segment_apart in Away;lia.
Qed.

Lemma cache_code_mark {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:
cache_prefix s ws row kb bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
mapped s ->has_word s(strlit "k")buf ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
cache_prefix t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp & item & Ptr & Slot & Row & Size & Older)M K Run.
pose proof Prefix as(_ & _ & _ & h & old & fresh & warm & (H & Al & Limit & _ & _ & _ & _ & _ & _ & TG & _) & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(returning_mark_read s t 40 "k" tx(table_address item)buf(proj1 M)TG Slot K Run)as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx 40=Word(table_address item))
by(change(gas_cell(state_frame en)tx 40=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(cache_frame_eq fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(cache_supported_set en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret
(cache_frame_eq s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix) Member Field(truncate_row_frame s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem get_code_cache {F}(s t:state 64 F) ws row kb bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
cache_prefix s ws row kb bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(cache_data_eq s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(cache_data_eq s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(cache_code_key_frame entry z ws row kb bs pl rows n bo arr tx log builder msg fence first (cache_frame_eq en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)
(conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(cache_code_mark u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf (cache_frame_eq z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck) Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(cache_data_eq mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End QaCL.

Module QbCr.
Import Qt5.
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
Import QaEs Qati QpX QmN QEU QaCK Qckr Qa8J Qas Qwj Qf7 Qc6 QY QT Qvq Qqf QcP Qr9 QsP Qxd QpF Qaq QaE Qzw QQ Qa7 QgW Qat QaB Qac QbE QaH QN Qar Qaz Qbv Qzm QaJ Qpg QaX Qau.
Import QcPr QbG0 QSy Qto QkG Qky QQV QaCL.
Import Qkq Qam Qaw Qbd.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Lemma storage_warm_preserves {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\
G t /\R t /\
(forall addr,account_block_key c bs addr ->account_block_key t bs addr) /\
forall ws cache kb,cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(rows_frame_step z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(gas_cell e msg 160=Word(table_address b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Q:supported_set_key(table_address b)(array_order(table_arrays_at b))(array_capacity(table_arrays_at b))
(block_key_address bs)hp(table_bytes b)).
{ destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B.
left;left;rewrite Wb0;lia. }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(state_frame (leave_local c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b ((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
change(memory u2 ptr=memory c ptr).
rewrite(reusable_set_segment e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(apart_as_segments _ _)Sep _ _ Own) ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(beacon_warm_catalog head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge
Before Low ltac:(lia) ltac:(lia) (or_intror Field) Tb2 Hp Q T K V Run2).
- split;[|split].
+ apply(rows_frame_step u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(warm_set_rows e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry
(or_intror Field) Tb2 Hp Q T K V Run2).
+ intros addr Key.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
apply(account_block_key_frame_k u2 _ bs addr Final).
exact(warm_block_key e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (account_block_key_frame_k z1 e bs addr eq_refl Kz) Me T K V Run2).
+ intros ws cache kb Prefix.
pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix) Order G1 D1 B1 U1)as Cz.
apply(cache_frame_eq u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(cache_supported_set e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(cache_frame_eq z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl)) Field Tb2 Hp Al Lim Q Me T K V Run2).
Qed.
End QbCr.

Module QbyM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QQV QkG QVw QpX QaCJ QmN QaZl Qa61 QaDj QEU Qan4 QbCr Qas QT QaW Qqf QsP Qvo QpF QZ Qaq Qlb QaE QgS Qeg QQ Qa7 Qa8 Qto QSy Qab QhI Qan QJ Qac QN Qa9 Qaz Qbv Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_prelude_call {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
G x ->R x ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y /\R y /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\
(forall addr,account_block_key x bs addr ->account_block_key y bs addr) /\
forall ws cache,cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
destruct(storage_warm_preserves head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Run)
as(Warm & Gy & Ry & Key & Cache).
split.
- exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia) Up)|split]]].
+ intros addr K;exact(Key addr(account_block_key_frame_k x c bs addr eq_refl K)).
+ intros ws cache K;exact(Cache ws cache kb(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n heap_limit ->memory y u=memory x u) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(binding_heap x ev (strlit "stack_pop") args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(pose proof(w2n_lt log);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En Qvo.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W);split;[now rewrite Gl|].
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy & Ry & Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.

Theorem sload_prelude {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr) /\site=storage_phrase /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u /\R u /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,account_block_key h bs addr ->account_block_key u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (E & Gu & Ru & Sl & Cu & K).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(rows_frame_step u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite (f_equal (@memory 64 _) Eq:memory z=memory u);exact Sl|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(account_block_key_frame_k u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj (fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:lexical_frame_calls (function_body guestFn_op_sload) h P before_storage_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Gu & Ru & Sl & Cu & K).
destruct(sload_prelude_call head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low
Visit Call Allowed En Run E (All q u Visit) Gu Ru)as(Ez & Gz & Rz & Wz & Kz & Cz).
apply(Move z (state_frame z) eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite (Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(sload_before_get h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Calls At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(_ & Gx & Rx & Sl & Cx & Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End QbyM.

Module Qbo5.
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
Import Qt5 Qani QaZl Qaj1 Qdv QY QT QU QuG Qvo QZ Qaq Qjk QQ QlQ Qan QJ QkV QN Qa9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma sload_target {F}(h x:state 64 F)ev cm target kb:
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sload) h storage_phrase x ->
has_word x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(frame_record_room ev Fr)as(End & Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[function_body guestFn_op_sload body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(pop_call h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
destruct(u256_call x2 x3 _ _ kb (eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia) E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Px:gas_cell x3 ev 112=Word cm).
{ unfold gas_cell;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:gas_cell x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v4 & Val & _ & L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(balance_input x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 balance_target=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold has_word;lazymatch type of L with lreach ?root _ _ _ =>
rewrite(lreach_lkeep (strlit "target") root _ _ _ ltac:(vm_compute;reflexivity)L) end.
lk;reflexivity.
Qed.

Lemma sload_address_entry {F}(x:state 64 F)target args p ls rt:
code x=guest_table ->has_word x(strlit "target")target ->
calls_here storage_phrase(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
p=read_storage_body /\has_word(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T [_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold has_word in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold has_word;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End Qbo5.

Module Q0z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QkG QaEo QEg QaE QaH Qam Qar.
Open Scope N_scope.

 
Definition storage_cache_gap bs pl bo tx log msg (fence:word 64) L item:=
apart_from(fun b len=>
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=log /\len=journal_bytes) \/
(b=log /\len=w2n fence-w2n log) \/(b=pl /\len=64) \/(b=bo /\len=72) \/
exists r,List.In r L /\instance_segments r b len)item.

Lemma storage_cache_gap_at {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L ws item kb:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
apart_from(storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L)item.
Proof.
intros(_ & _ & _ & hp & old & fresh & warm & Lay & Sep) Gap b len c k I Seg.
destruct I as[[A|[A|[A|[A|(r & (hq & o2 & f2 & w2 & Lay2 & Ext & I) & Sg)]]]]|[A|[A|A]]];
try solve[apply(Gap b len c k);[tauto|exact Seg]].
apply in_app_or in I as[Inner|I].
{ apply(Gap b len c k);[do 7 right;exists r;auto|exact Seg]. }
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(rows_unique s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(rows_unique s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(rows_unique s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len (or_intror Seg) Sg)as Away.
unfold segment_apart in *;tauto.
Qed.
End Q0z.

Module QbmA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qaw QaZf QaNf QbhB QpX QaOU Qbas QaOY Qas QY QT QaW QU QjZ Qn8 QnM QpF QaE QiL QQ Qto QgC Qac Qari QN Qam Qar QE2 QasJ Qad Qb0.
Import Qbd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma storage_block_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_record_pre_state_read,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_record_pre_state_read)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem storage_block_preserves {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->account_block_key s bs key ->
G s ->R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t /\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (linked_mark_support en O tab key TargetE) T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
split.
{ intros ptr Lp Up;apply(Keep (n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold withdrawal_block_regions;do 5 right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
split;[exact(beacon_block_mark head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready ltac:(unfold has_word;exact K) Run)|].
destruct(checked_success_heap_growth (function_body guestFn_record_pre_state_read) s t hp (Some(panSem.Return result)) ltac:(vm_compute;reflexivity) M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(block_mark_mutable s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(storage_block_globals s t _ (proj1 M) Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End QbmA.

Module Qa62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qdq Qaw QfB QbH QaZf QaNf QaXT QbhB QpX QaOU Qbas QmN QaOY Qas QY QaW QU Qn8 QnM QpF QaE QiL QQ Qa7 QgC Qac QbK Qari QN Qam Qar Qaz QE2 QaJ QasJ Qbe QaR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma storage_mark_support {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab (owns:word 64->N->Prop):
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
gas_cell s tx 24=Word tab ->owns(block_key_address bs)64 ->storage_key_order bs tx ->
supported_mark s owns tab (block_key_address bs).
Proof.
intros G D O (_ & Gap) h r P Eq Ready.
pose proof(proj1 G)as(_ & (hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & _) & _).
pose proof(heap_fold s hp h H P)as E;subst h.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & target & post & Parts & ((_ & Slot) & Size & _)).
change(gas_cell s tx 24=Word(table_address target))in Slot.
assert(I:List.In target(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(target=r)by(apply(reusable_address_unique s hp hp target r(proj1(proj1 Group target I))Ready);congruence).
subst target;right;split.
- apply(Strong r I);right;exists 24;split;[cbn;tauto|exact Slot].
- change(table_bytes r=52)in Size;rewrite Size.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
split;[exact Fit|intros a(j & Jj & ->)].
exists(block_key_address bs),64;split;[exact O|].
unfold contained_word;rewrite(query_cell_address(block_key_address bs)52 j Fit Jj).
assert(Al:aligned 3(block_key_address bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(block_key_address bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(block_key_address bs))8 ltac:(discriminate));lia.
Qed.

Lemma storage_mark_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(mark_read_call 24 "k",s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (mark_read_call 24 "k")
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem storage_mark_preserves {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
G s ->R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
G t /\R t.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
split.
- apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp fin t Exit).
exact(beacon_read_set_supported head en fin bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first
tab key (n2w 1) ret Me Pre Mark (storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE (or_introl(or_introl Reg)) Order) T Key V Body).
- assert(Q:supported_mark en O tab key).
{ exact(storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE (or_introl(or_introl Reg)) Order). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark Q T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
destruct(checked_success_heap_growth (mark_read_call 24 "k") s t hp None ltac:(vm_compute;reflexivity) M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(tx_mark_mutable s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl)) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(storage_mark_globals s t _ (proj1 M) Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End Qa62.

Module QaPK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdq QfB Qky QcA QQV QkG QaNf QaXT QpX Qbas QmN Qa62 QaOY Qas QY QT Qah QU QjZ Qay QQ Qa7 Qto Qac QN Qar Qj3 Qlf Qaz QaJ Qad Qbe QaR Qb0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example setter_ws:keeps_key(strlit "ws")outside_state_init (function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma cache_read_set {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first tab key value ret:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
mark_slot s bs tx tab ->supported_mark s (cache_ownership ws item bs pl rows n bo arr tx log builder fence first) tab key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Slot Q M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(mark_tables s t bs tx msg fence first tab key value ret O BsR TxR MsgR M Tables Slot Q T K V Run)as(Post & Keep & _).
pose proof Tables as(hp & _ & _ & _ & H & Al & Lim & _).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow & Cap).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold heap_ptr_at in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ D B _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 M) setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.

Lemma transaction_storage_cache {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp ws cache kb:
let builder:=BuilderKeyBuffer buf in
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->mapped s ->has_word s(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Before Prefix Order M K Run.
pose proof(proj1(proj1 Before))as Tables.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
apply(cache_frame_eq fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(cache_read_set en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key (n2w 1) ret
(cache_frame_eq s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix) Mark _ Me T Key V Body).
refine(storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE _ Order).
left;now left.
Qed.

Lemma block_storage_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(cache_owns s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }
apply(cache_frame_eq fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(cache_read_set en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key (n2w 1) ret
(cache_frame_eq s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
(or_introl SlotE) (linked_mark_support en _ tab key TargetE) Me T Key V Body).
Qed.
End QaPK.

Module QaKz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QaQJ QY QT QaW Qr9 QsP QZ QbL Qaq QKN QaK Qlb Qeg QQ Qa7 QgC Qcu QJ QN Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma startup_stack_above {F}(x z:state 64 F) ev rec floor:
frame_record ev ->floor<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,floor<=w2n addr ->memory z addr=memory x addr) ->
startup_stack x ev rec ->startup_stack z ev rec.
Proof.
intros (_ & Roof & _) Gap Gk Mem (V & C & B & Stack).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold active_child;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.

Lemma sstore_warm_stack {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec a b args p ls rt v:
mapped x ->frame_record ev ->startup_stack x ev rec ->
linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
QJ.entry_call x(strlit "warm_storage_key")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->startup_stack z ev rec.
Proof.
intros M Fr Live (R & _ & Links) K Order En Body.
pose proof(proj1 M)as C.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
refine(startup_stack_above x z ev rec scratchStart Fr (proj1 Fr) _ _ Live).
- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
- pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
M R' (proj1 Live) Fr Links K Order Body).
Qed.
End QaKz.

Module Qtk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Import QH4.
Import QDt QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGW.
Import alignment.

Import QcY.
Import QS1 QTB QhM Qba.
Import Qad Q4s Qae Qgz Qi1 QTv Qfi Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlp QQ Q1W QfW Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4E QjP QcS QaZ Q5i.

Import Q3k QFw Q39 Q2E QHN QSF QSW Q3p Qpu QqK Q4I Qra Qba QD6 QcS QQ Qdt Q4r Q0X QEW QBC QrC QGj Qac Q49 QIi QkD Qpz Q4J.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QB6 Qsz QCN.
Import SourceAllocation.
Import QtT Q21.
Import QMx Q22.
Import QUY QPB QYN.
Import QiZ Qip Ql3 QcW Qam Qg2 QsS.
Import QGh Qdm QbD Qo6 Qw8.
Import Qwk QzS Qqb.
Import QCU Qei Qdo Qcu QdM Qnw.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qcn Qbk Qah QbG.
Import Qfd.
Import Qaj QY.
Import Qf1 Qel Qao Qan Qbg Qa7 QhH Qe5 Qaf.
Import Qee QbL QaU Qjf QaO QaF.
Import QiR Qhp.
Import Qk4 Qj6.
Import Qeg QID QKh.
Import QgU.
Import QMR QM8.
Import QNd Qv7.
Import Qks QjF QrS QbD Qff.

Import Qlj QeO Qir.
Import QdU QI5 QOh QcY Qk1.
Import QNz QAv Qqj QHs QBe QaC QaI Qbz Qc0.
Import QrZ Qqv.
Import Qii QmQ.
Import Q9v QKk QnN QuQ.
Import QKs QGh Qqb QcW Qo6 Qam Qiw Qwm Q0Y QAM QaN Qad Qwk QzS Qei Qcu QdM Qnw Qg0 QiD Qmu Qa4.
Import Qez Qim QaK.
Import Qjy QfH.
Import QSR QiZ.
Import QpZ QLh Qhl QaQ.
Import Qa3 QaR Qaw Qa2 QaH Qdh Qbi.
Import QJQ Qqr Qw8.

Import Q6v ProtectedGlobal QUe Q0M QWD Qy2 QVh Q5c.
Import QiU QgK Qax QIe QiN Qq8 QHR Ql3 Qip.
Import Qade Q9y QaW Qb5 Qw3 QII Qpy Qae QbP Qat Qhv QdR Qbp Qbt QQ Q5b QabI Q3e QyS Qau Qf3 QjT Qa9 QbC Qag QHx QiE QhB Qi0 Qnk Qij QEH Qro QAa Qjg.
Import Qic QZ Qct Qd8 Qab Qaa QBX Qyx QPt QqU Qdo.
Import SourceSemantics.
Import Q6R QaU QmR QGv Qee Qjy QK1 QhB QfH Qac QpZ Qhl QaO.
Import QaeZ QagZ Q7B QQH Qll QrD.
Import QbE QnN.
Import Q87 QaC QAj Q60 QaW Qbz QdT Qel Qm8 QaaW Qny Qrr QWD QHx.
Import Qbg QiE.
Import QaA.
Import Qy2 QgK Qax Qct QyS QmY QmM QmA QiG QkA Qbp QeJ Qjw QEH Qro Qb5 Qd8 Qbt QaI Qa8 QhC Qpy Qic Qa9.
Import QVE QFf QaL Qp7.

Import QabJ Qhl Q5P Qqr.

Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau Qfn QrD.
Import Qll Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import Qu8 Qtm.
Import MessageFields Qmc Qt8 QeO QGm QqV QdM QaK Qcu.
Import Qag0 QgU QXE Qh0 Qp8 QeJ QafZ Qjp Qbg.
Import Qx9 QgK.
Import QqJ QHx Qij Q7B Qm8.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma light_refund_keep {F}(s t o:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
bank_words o s ev rec ->bank_words o t ev rec.
Proof.
intros Fe Gap Gl Keep(Sx & Os).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(executing_stack_floor s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a.
assert(Ii:i<=216)by(cbn in I;intuition lia).
destruct A as[A|[A|(j & J & E)]];[rewrite Off in A by lia;lia|rewrite Off in A by lia;lia|].
apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in I,J;intuition lia. }
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(executing_stack_fields s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in *;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off & L & ->)|Hi] & _);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.

Lemma light_refund_store_keep {F}(s t o:state 64 F) ev rec a e:
slot_write refund_frame_fields a e=true ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->bank_words o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ s ev dst v Safe(proj1(proj1(proj1 Bs)))A V)as(i & scalar & In & -> & ->).
exact(light_refund_keep s t o ev rec Fe Gap(proj2(store_keeps_bindings _ _ _ _ Run))
(fun addr Away=>proj2(proj2(stored_word _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.

Lemma light_optional_refund_keep {F}(s t o:state 64 F) ev rec:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words o s ev rec ->evaluate(refund_if_charged,s)=(None,t) ->bank_words o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1 Bs)))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 3)(refund_if_charged)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(light_refund_keep s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Away;apply Other;apply Away;cbn[refund_frame_fields List.In];auto 8.
Qed.

Lemma light_push_tail_keep {F}(s t o:state 64 F) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words o s ev rec ->evaluate(reject_push_tail,s)=(r,t) ->launch_flow r ->bank_words o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>bank_words o x ev rec).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(bank_words_data o x y ev rec E B)).
assert(Calls:forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation reject_push_tail s Q site f args)
by(intros site f args Se Here;exact(banked_stack_invocation reject_push_tail s o ev rec site f args M Fr Gap Se Here)).
exact(checked_effects_sound reject_push_tail s Q Transfer _(checked_function_invocation reject_push_tail s Q Transfer stack_effect Calls M 2)M reject_push_tail reject_push_effect s r t(reached_root _ _)Qs Run Flow).
Qed.

Lemma light_reject_branch_keep {F}(s t o:state 64 F) ev rec rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words o s ev rec ->evaluate(reject_branch,s)=(Some(panSem.Return rv),t) ->bank_words o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(light_refund_store_keep s u o ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v o ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(light_push_tail_keep w t o ev rec _(mapped_preserved _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.

 
Theorem rejected_generic_light {F}(s t:state 64 F) ev rec flag:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\bank_words s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(rejected_call_before_message s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
pose proof(light_reject_branch_keep u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(bank_words_data s last t ev rec);[|exact Il].
unfold memory_globals;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.

Definition rjbL {F}(o:state 64 F) ev rec(x:state 64 F):=bank_words o x ev rec /\placed_frame_buffer x ev /\guest_arenas x.

Lemma rjbL_data {F}(o x y:state 64 F) ev rec:
memory_globals y=memory_globals x ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros E(Ix & Bf & Ba);split;[exact(bank_words_data o x y ev rec E Ix)|split].
- exact(buffer_data_transfer x y ev E Bf).
- unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd E:globals y=globals x);exact Ba.
Qed.

Lemma light_frame_keep {F}(s t o:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
bank_words o s ev rec ->bank_words o t ev rec.
Proof.
intros Fe Gap Gl Kp(Sx & Os).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(executing_stack_floor s ev rec Sx)as Rlo.
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(executing_stack_fields s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in *;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off & L & ->)|Hi] & _);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.

Lemma rjbL_write {F}(s t o:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
rjbL o ev rec s ->rjbL o ev rec t.
Proof.
intros Fe Gap Gl Kp(Ix & Bf & Ba).
split;[exact(light_frame_keep s t o ev rec Fe Gap Gl Kp Ix)|split].
- apply(buffer_fields_transfer s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold gas_cell;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
- unfold guest_arenas,arena_pointers in *;rewrite Gl;exact Ba.
Qed.

Lemma light_launch_store_keep {F}(x z o:state 64 F) ev rec a e r:
slot_write[72;184]a e=true ->frame_record ev ->w2n rec+104<=w2n ev ->
rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->launch_flow r ->rjbL o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(rjbL_write x z o ev rec Fe Gap(proj2(store_keeps_bindings _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

Lemma light_extend {F}(start x z o:state 64 F) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
rjbL o ev rec z.
Proof.
intros Cs Root Here Mx Fe Gap((Sx & Ox) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
split;[split;[exact Sz|]|exact(conj Bz Az)].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(executing_stack_floor x ev rec Sx);lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

 
Theorem light_launch_prefix_keep {F}(start e y o:state 64 F) f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached QG.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(started_prefix(function_body f0),e)=(r,y) ->launch_flow r ->
rjbL o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:checked_extra_effects launch_store(effect_function launch_bnd 5)(started_prefix(function_body f0))=true)
by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T launch_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(light_extend start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Lemma light_checked_stack_keep {F}(s t o:state 64 F) ev rec stmt fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words o s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->bank_words o t ev rec.
Proof.
intros Check M Fr Gap Qs Run Flow.
set(Q:=fun x=>bank_words o x ev rec).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(bank_words_data o x y ev rec E B)).
assert(Calls:forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation stmt s Q site f args)
by(intros site f args Se Here;exact(banked_stack_invocation stmt s o ev rec site f args M Fr Gap Se Here)).
exact(checked_effects_sound stmt s Q Transfer _(checked_function_invocation stmt s Q Transfer stack_effect Calls M fuel)M stmt Check s r t(reached_root _ _)Qs Run Flow).
Qed.

 
Theorem launch_rejected_light {F}(start e t:state 64 F) f0 ev rec ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached QG.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body f0,e)=(Some(panSem.Return ret),t) ->
exists en mid flag,reached(function_body f0)e(function_body guestFn_generic_call)en /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\quiet_generic_arguments en /\
rjbL e ev rec en /\(flag=ValWord(n2w 1) ->state_frame t=state_frame mid) /\
(flag<>ValWord(n2w 1) ->bank_words e t ev rec /\placed_frame_buffer t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))QFf.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(checked_call_post op _ e t ret Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & Inner & Call & Qg & One & Fp & Mp & Tail & End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(light_launch_prefix_keep start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Pre Logic.I)as Ipre.
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact One|]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen & Oen) & Ben & _).
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap Sen Call Rej)as(_ & Bm).
assert(Im:bank_words e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:bank_words e post ev rec).
{ apply(bank_words_data e mid post ev rec);[|exact Im].
unfold memory_globals;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(light_checked_stack_keep post fin e ev rec QFf.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(rejected_generic_buffer en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_ & Bmid).
assert(Bpost:buffered_stack post ev rec).
{ apply(buffered_same_data mid post ev rec);[|exact Bmid].
unfold memory_globals;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(buffered_phrase QFf.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:memory_globals t=memory_globals fin)
by(unfold memory_globals;rewrite(f_equal(@memory 64 F)End:memory t=memory fin),(f_equal(@globals 64 F)End:globals t=globals fin);reflexivity).
split;[exact(bank_words_data e fin t ev rec Et Ifin)|exact(proj2(buffered_same_data fin t ev rec Et Bfin))].
Qed.

Import QabJ Qhl Q5P Qqr.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QeJ.
Local Example refund_quiet_l:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.
 

Lemma light_reject_throw_keep {F}(s t o:state 64 F) ev rec rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words o s ev rec ->evaluate(reject_branch,s)=(Some(Exception evm_tag rv),t) ->bank_words o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t rv(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t rv(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))refund_quiet_l End)as(w & Cond & Push).
pose proof(light_refund_store_keep s u o ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v o ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(light_push_tail_keep w t o ev rec _(mapped_preserved _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.

Lemma light_scratch_keep {F}(x y o:state 64 F) ev rec fp sp m:
frame_record ev ->w2n rec+104<=w2n ev ->guest_arenas x ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n m ->w2n m<=w2n sp ->w2n sp<=w2n rec ->
globals y=globals x |+ (strlit "scratch_ptr",ValWord m) ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory y a=memory x a) ->
bank_words o x ev rec ->bank_words o y ev rec.
Proof.
intros Fr Gap Ga Fp Sp Lo Hi SpR G Keep(Sx & Ox).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ga as(hp & fp' & sp' & (Hpg & Fpg & Spg) & (HpLo & HpHi & FpLo & FS & SpHi & _)).
rewrite Fp in Fpg;injection Fpg as <-;rewrite Sp in Spg;injection Spg as <-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(executing_stack_floor x ev rec Sx)as Rlo.
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hk:forall a,w2n sp<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
assert(Kev:forall i,i<=232 ->memory y(ev+n2w i)%w=memory x(ev+n2w i)%w)by(intros i I;apply Hk;rewrite Off by lia;lia).
assert(Krec:forall i,i<64 ->memory y(rec+n2w i)%w=memory x(rec+n2w i)%w)by(intros i I;apply Hk;rewrite Ro by lia;lia).
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
pose proof Sx as((E & Cur & Em & Plc) & Bk & Rc).
assert(Ev':active_child y ev)by(unfold active_child in *;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
split.
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold empty_word in *;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Plc as(b & h & c & fp2 & top & Bb & H & C & Size & Limit & Floor & Fit & Top & Fpp & Lo2 & Order & End).
rewrite Fp in Fpp;injection Fpp as <-.
exists b,h,c,fp,m;unfold gas_cell in *;rewrite !Kev by lia;rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base & cap & top' & B8 & C232 & T & TR & Side).
exists base,cap,m;unfold gas_cell in *;rewrite !Kev by lia;repeat split;try assumption;lia.
- destruct Rc as(e' & r' & A & C & Fe & Lr & Gr & V).
unfold active_child in A,E;rewrite E in A;injection A as <-;rewrite Cur in C;injection C as <-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold gas_cell in *;rewrite Krec by lia;exact V|right;unfold load_table in *;rewrite !Krec by lia;exact V]. }
intros a A;rewrite Hk;[exact(Ox a A)|].
destruct A as([(off & L & ->)|Hh] & _);[rewrite Ro by lia;lia|lia].
Qed.


Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau Qfn QrD.
Import Qll Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import Qu8 Qtm.
Import MessageFields Qmc Qt8 QeO QGm QqV QdM QaK Qcu.
Import Qag0 QgU QXE Qh0 Qp8 QeJ QafZ Qjp Qbg.
Import Qm8 Qx9 QgK.
Local Opaque guest_table guestAst evaluate dispatcher.


Lemma light_launch_throw_keep {F}(s t o:state 64 F) ev rec err:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->guest_arenas s ->child_arena s rec ->
bank_words o s ev rec ->
evaluate(snd depth_parts,s)=(Some(Exception evm_tag err),t) ->bank_words o t ev rec.
Proof.
intros M Fr Gap Ga Ar Is Run.
assert(Tr:forall x y,memory_globals y=memory_globals x ->bank_words o x ev rec ->bank_words o y ev rec)
by(intros x y E;exact(bank_words_data o x y ev rec E)).
destruct(throwing_prefix_path _ _ _ Qu8.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v & last & Path & Here & Bind)].
{ exact(Tr s t(read_only_sound _(@mark_readers_sound F)_ child_prefix_is_read_only s t _(proj1 M)Early)Is). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(read_only_sound _(@mark_readers_sound F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:memory_globals v=memory_globals s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Iv:bank_words o v ev rec)by exact(Tr s v MGv Is).
assert(Cv:code v=guest_table)by(rewrite(reached_code _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
assert(Avoid:@callee_avoids F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(child_entry_arguments x vs p ls rt Look)as(-> & _).
exact(evm_free_sound(function_body guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(finished_bind_to_frame true _ _ _ _(strlit "cm")One(strlit "child_message")binding_actuals launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(child_entry_arguments(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct Ar as(fp & sp & Fp & Sp & Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(child_message_globals(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m & -> & Lo & Hi & Gm).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region & Rlo & Rhi & Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:has_word site(strlit "cm")m)by(unfold site,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=guest_table)by(rewrite(reached_code _ _ _ _ Launch);exact(proj1 M)).
pose proof(launch_tail_throw site fin m err Cs Cm Tail)as Same.
assert(Isite:bank_words o site ev rec).
{ apply(light_scratch_keep v site o ev rec fp sp m Fr Gap);
[unfold guest_arenas,arena_pointers in *;rewrite Gv;exact Ga|exact Fpv|exact Spv|exact Lo|lia|lia|exact Gm| |exact Iv].
intros a A;apply Outside;unfold outside_allocation;lia. }
pose proof(Tr site fin Same Isite)as Ifin.
pose proof(eq_trans Exit End)as SF.
apply(Tr fin t);[|exact Ifin].
unfold memory_globals;rewrite(f_equal(@memory 64 F)SF:memory t=memory fin),(f_equal(@globals 64 F)SF:globals t=globals fin);reflexivity.
Qed.

 
Lemma generic_throw_light {F}(s t:state 64 F) ev rec err:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->guest_arenas s ->child_arena s rec ->
executing_stack_state s ev rec ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->bank_words s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev & Cur & (empty & Empty) & _) & _).
destruct(throwing_call_before_message s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
assert(Il:bank_words s last ev rec).
{ destruct Cases as[-> | ->].
- exact(light_reject_throw_keep u last s ev rec err Mu Fr Gap Iu Branch).
- apply(light_launch_throw_keep u last s ev rec err Mu Fr Gap);[| |exact Iu|exact Branch].
+ unfold guest_arenas,arena_pointers in *;rewrite Gl;exact Ga.
+ unfold child_arena in *;rewrite Gl;exact Ar. }
apply(bank_words_data s last t ev rec);[|exact Il].
unfold memory_globals;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.

Import QaMu QVE.
Local Opaque guest_table guestAst evaluate dispatcher.
 
Theorem launch_throw_light {F}(start e t:state 64 F) f0 ev rec exn:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached QG.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body f0,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
bank_words e t ev rec /\buffered_stack t ev rec.
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))QFf.after_started))
by(destruct Kind as[->| ->];reflexivity).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(checked_throw op _ e t exn Op Args Cut M Run)as[Early|(pre & en & mid & Prefix & Data & Inner & _ & Throw & End)].
- destruct(light_launch_prefix_keep start e t e f0 ev rec _ Kind Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bw & Bt & _).
exact(conj Bw(conj(proj1(proj1 Bw))Bt)).
- pose proof(light_launch_prefix_keep start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Prefix Logic.I)as Ipre.
pose proof(rjbL_data e pre en ev rec(eq_sym Data)Ipre)as Ien.
destruct Ien as((Sen & Oen) & Ben & Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le & _)).
destruct(proj1(proj2 Sen))as(base & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof(generic_throw_light en mid ev rec exn Men Fe Gap Aen Ca Sen Throw)as(Sm & Om).
pose proof(buffered_throwing_generic en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)Throw)as Bm.
assert(Et:memory_globals t=memory_globals mid)by exact(f_equal(@memory_globals F)End).
split.
+ apply(bank_words_data e mid t ev rec Et);split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
+ exact(buffered_same_data mid t ev rec Et Bm).
Qed.
End Qtk.

Module Qpe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Import QH4.
Import QDt QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGW.
Import alignment.

Import QcY.
Import QS1 QTB QhM Qba.
Import Qad Q4s Qae Qgz Qi1 QTv Qfi Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlp QQ Q1W QfW Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4E QjP QcS QaZ Q5i.

Import Q3k QFw Q39 Q2E QHN QSF QSW Q3p Qpu QqK Q4I Qra Qba QD6 QcS QQ Qdt Q4r Q0X QEW QBC QrC QGj Qac Q49 QIi QkD Qpz Q4J.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QB6 Qsz QCN.
Import SourceAllocation.
Import QtT Q21.
Import QMx Q22.
Import QUY QPB QYN.
Import QiZ Qip Ql3 QcW Qam Qg2 QsS.
Import QGh Qdm QbD Qo6 Qw8.
Import Qwk QzS Qqb.
Import QCU Qei Qdo Qcu QdM Qnw.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qcn Qbk Qah QbG.
Import Qfd.
Import Qaj QY.
Import Qf1 Qel Qao Qan Qbg Qa7 QhH Qe5 Qaf.
Import Qee QbL QaU Qjf QaO QaF.
Import QiR Qhp.
Import Qk4 Qj6.
Import Qeg QID QKh.
Import QgU.
Import QMR QM8.
Import QNd Qv7.
Import Qks QjF QrS QbD Qff.

Import Qlj QeO Qir.
Import QdU QI5 QOh QcY Qk1.
Import QNz QAv Qqj QHs QBe QaC QaI Qbz Qc0.
Import QrZ Qqv.
Import Qii QmQ.
Import Q9v QKk QnN QuQ.
Import QKs QGh Qqb QcW Qo6 Qam Qiw Qwm Q0Y QAM QaN Qad Qwk QzS Qei Qcu QdM Qnw Qg0 QiD Qmu Qa4.
Import Qez Qim QaK.
Import Qjy QfH.
Import QSR QiZ.
Import QpZ QLh Qhl QaQ.
Import Qa3 QaR Qaw Qa2 QaH Qdh Qbi.
Import QJQ Qqr Qw8.

Import Q6v ProtectedGlobal QUe Q0M QWD Qy2 QVh Q5c.
Import QiU QgK Qax QIe QiN Qq8 QHR Ql3 Qip.
Import Qade Q9y QaW Qb5 Qw3 QII Qpy Qae QbP Qat Qhv QdR Qbp Qbt QQ Q5b QabI Q3e QyS Qau Qf3 QjT Qa9 QbC Qag QHx QiE QhB Qi0 Qnk Qij QEH Qro QAa Qjg.
Import Qic QZ Qct Qd8 Qab Qaa QBX Qyx QPt QqU Qdo.
Import SourceSemantics.
Import Q6R QaU QmR QGv Qee Qjy QK1 QhB QfH Qac QpZ Qhl QaO.
Import QaeZ QagZ Q7B QQH Qll QrD.
Import QbE QnN.
Import Q87 QaC QAj Q60 QaW Qbz QdT Qel Qm8 QaaW Qny Qrr QWD QHx.
Import Qbg QiE.
Import QaA.
Import Qy2 QgK Qax Qct QyS QmY QmM QmA QiG QkA Qbp QeJ Qjw QEH Qro Qb5 Qd8 Qbt QaI Qa8 QhC Qpy Qic Qa9.
Import QVE QFf QaL Qp7.

Import QabJ.

Import Qqj Qg0 Qaj.
Import QhG Qc0 Qq2 QuC.
Import Qkd Qhf QaM.
Import Qrr Qfn QrD.
Import Qbu Qcc QuJ Qa5 Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import Qu7 Qvu QvH Qft Qqe.
Import Qu8 Qtm.

Import Qag0 Qh0 QafZ.
Import Qx9.
Import QHx.
Import QaMu.
Import QDk QyS QaL Qb5.
Import QeJ.
Import QdR Q7t QaeK Qag9.

Import QDW QD1 QDm QE6 Qm7 QcX QES Qj6.
Import QBe Qhz QgR QAv QaI.
Import Q7e.
Import Qmc Qt8.
Import QQH QAj Qny Q60 QhF.
Import QtZ Qw5 Qwc Qvr.
Import Qbi QqE Qvl Qv6 Qeg Qf7 Qc6 QvZ Qar QaX Qef Qb0.
Import Qadx Q7Q.
Import Qt2 QgU.
Import QjJ Qad8 QeO.
Import Q5P Qae0 Qi6.
Import Q9O.
Import Qp7 QadV.
Import Qada.
Import Qwk Qw8 Qqn.

Import Qvv.
Import QB3 Qk4.
Import Quq Qok QsI.
Import Qlu Qca.
Import Qc5.
Import QHM Qv7.
Import QEw QFx.
Import Qqi Qdy Qai QeD Qb3 QG Qaf Qav QbB Qak QdL QbM.
Import QeS Qpk QuQ.
Import QGm QO8 Qxm.

Import QFy QuN QsG QjU Qiy Qay QiJ QFL QbC Qco QcM.
Import Qahj.
Import QagY QGI Qhb.

Import QsT.
Import QFr QvL Qj8 Qd6 Qaq QY Qac.
Import Qqv Qjn Qg8 Qko QrS QaW QaG Qa6 QbL Qj4 QwD Qff Qbz Qii ProtectedGlobal QaC QU QdT.

Import QfC QPh QmR Qr6 Qdj QkH QaT QZ.
Import QjF.
Import QI6.
Import Qau QqR.

Import Qr1 QmZ Qa1 QrH QyZ QEL MessageFields.

Import QcZ QaP Qs5.
Import Q1I QGT QpK QnL Qo6 QTn Qo9.
Import QacU Qpm Qev Qa4 QN QT QJ Qah Qcm Qaa Qab Qan QZq Qqa.
Import QGv Qur Qll Qk1.
Import QacV QaK.

Import QsS QMx Qsz QtT QMl QHN QcS QaD Qae.
Import Qqr Qab9 QSR QzS QdM Qei.
Import QCU QJB.
Import QIz QFE Qql QEx QpI.
Import QHR Qacv Q9w QxP Qee Qfd Qjy QfH QaU QaF QaO.
Import Q2K QCT QrZ Qcu Qnw.
Import QqU QnN QbE.
Import Qnk.
Import Qa8 QQ QGh QaN Qad Qdo.
Import QK1 QxI QkF QhB Qbf Qfr QiE Qij Qdm Qi0 Quz QcY.
Import Qtd Ql3 Qip Qq8 Qqb QiZ Qam QIe.
Import QcW.
Import Qaca Q4h Qafg QMJ Qhl Qahl.
Import QCk QEy QqP QqV.
Import QmY QmM Qbt QiN Qct Qax.

Import Quc QbD.
Import QabK QqJ QVE Qcs QaA QbS Qbs Qbg.
Import QXE Qjw Qm1 Qp8 Q2t Qag Qbp Q5Z QkK Qb7 Qjp.
Import QVF QII Q7B Qtk QPR Q87 Qo2 QgK Qm8 QaB QaZ.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Theorem cc_prefix_light {F}(start e y o:state 64 F) ev rec r:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_callcode)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_callcode))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark funds_mark(function_body guestFn_op_callcode),e)=(r,y) ->launch_flow r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:checked_extra_effects launch_store(effect_function cc_bnd 5)(before_mark funds_mark(function_body guestFn_op_callcode))=true)
by exact cc_prefix_checked.
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T cc_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold cc_bnd,launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity) Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(light_extend start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+ apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Ga;subst f.
assert(Wg:(member_name setup_writers(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate) Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Definition qbb {F}(o:state 64 F) ev rec(x:state 64 F):=bank_words o x ev rec /\placed_frame_buffer x ev.

 
Lemma retclear_light {F}(x z o:state 64 F) ev rec:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(None,z) ->
qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx & Ox) & Bx) Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qau.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(ordinary_call_exit _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
split.
- apply(light_refund_keep x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto.
- apply(buffer_fields_transfer x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
intros i I;unfold gas_cell;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(unfold buffer_offset in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold buffer_offset in I;cbn in J,I;intuition lia.
Qed.

 
Lemma cc_reject_light {F}(s t o:state 64 F) ev rec:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(cc_reject,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs & Bf) Run.
change cc_reject with(Seq(match cc_reject with Seq a _=>a|_=>panLang.Skip end)(match cc_reject with Seq _ b=>b|_=>panLang.Skip end))in Run.
destruct(seq_done _ _ _ _ Run)as(m1 & Push & Rest).
assert(Ck1:checked_effects(effect_function stack_effect 1)(match cc_reject with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
pose proof(light_checked_stack_keep s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(buffered_phrase _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(mapped_preserved _ _ _ _ Push M)as M1.
change(match cc_reject with Seq _ b=>b|_=>panLang.Skip end)with(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])
(Seq(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end))))in Rest.
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(seq_done _ _ _ _ Eu)as(m2 & Rc & Stores).
assert(Qd:qbb o ev rec d)by exact(conj Bm1(proj2 Wm1)).
pose proof(retclear_light d m2 o ev rec M1 Fe Gap Qd Rc)as Q2.
pose proof(mapped_preserved _ _ _ _ Rc M1)as M2.
destruct(seq_done _ _ _ _ Stores)as(m3 & St1 & St2).
assert(W1:slot_write refund_frame_fields(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
assert(W2:slot_write refund_frame_fields(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
change(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)with(panLang.Store
(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St1.
change(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end)with(panLang.Store
(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match cc_reject with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St2.
destruct Q2 as(B2 & P2).
pose proof(light_refund_store_keep m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(buffered_refund_store m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(light_refund_store_keep m3 _ o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(buffered_refund_store m3 _ ev rec _ _ W2 Fe P3 St2)as P4.
assert(E:memory_globals(leave_local m1 u(strlit "empty"))=memory_globals u)by reflexivity.
split;[exact(bank_words_data o u _ ev rec E B4)|exact(proj2(buffered_same_data u _ ev rec E P4))].
Qed.


 
Lemma cc_reject_throw_light {F}(s t o:state 64 F) ev rec ex:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(cc_reject,s)=(Some(Exception evm_tag ex),t) ->
qbb o ev rec t.
Proof.
intros M Fe Gap(Bs & Bf) Run.
change cc_reject with(Seq(match cc_reject with Seq a _=>a|_=>panLang.Skip end)(match cc_reject with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:checked_effects(effect_function stack_effect 1)(match cc_reject with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match cc_reject with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)_ Ck m t ex(proj1(mapped_preserved _ _ _ _ Push M))Rest).
- split;[exact(light_checked_stack_keep s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(buffered_phrase _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.

 
Theorem cc_op_light {F}(start e t:state 64 F) ev rec ret:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_callcode)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_callcode,e)=(Some(panSem.Return ret),t) ->
(bank_words e t ev rec /\placed_frame_buffer t ev) \/
(exists en mid,reached(function_body guestFn_op_callcode)e(function_body guestFn_generic_call)en /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\state_frame t=state_frame mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0 & Sh & FT).
destruct(checked_prefix_path _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(cc_prefix_light start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(returning_sequence _ _ _ _ _ FT Bind)as(m & IfRun & TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->bank_words e t ev rec /\placed_frame_buffer t ev).
{ intros(Bm & Pm).
pose proof(light_checked_stack_keep m last e ev rec QFf.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(buffered_phrase QFf.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:memory_globals t=memory_globals last)by exact(f_equal(@memory_globals F)Exit).
exact(conj(bank_words_data e last t ev rec Et Bl)(proj2(buffered_same_data last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(cc_reject_light u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(cc_pay_run _ _ _ _(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;subst flag.
assert(Hs:has_word m(strlit "started")(n2w 1))by(unfold has_word;exact Sm).
pose proof(QFf.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+ left.
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(rejected_generic_buffer en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:memory_globals m=memory_globals mid)by exact(f_equal(@memory_globals F)SFm).
apply Tail;split.
* apply(bank_words_data e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
* exact(proj2(buffered_same_data mid m ev rec Em Pm)).
Qed.

 
Theorem cc_throw_light {F}(start e t:state 64 F) ev rec exn:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_callcode)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_callcode,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
bank_words e t ev rec /\buffered_stack t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0 & Sh & FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,state_frame t=state_frame x ->qbb e ev rec x ->bank_words e t ev rec /\buffered_stack t ev rec).
{ intros x SF(Bx & Px);assert(Et:memory_globals t=memory_globals x)by exact(f_equal(@memory_globals F)SF).
exact(conj(bank_words_data e x t ev rec Et Bx)(buffered_same_data x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(throwing_prefix_path _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(cc_prefix_light start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt & Pt & _).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(cc_prefix_light start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' & _) & _ & Ar).
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le' & _)).
destruct(proj1(proj2 Sx'))as(base & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & IfRun & TailRun)|(_ & IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->bank_words e t ev rec /\buffered_stack t ev rec).
{ intros(Bm & Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(light_checked_stack_keep m last e ev rec QFf.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(buffered_phrase QFf.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+ exact(Tail(cc_reject_light u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+ destruct(cc_pay_run _ _ _ _(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
* subst flag;assert(Hs:has_word m(strlit "started")(n2w 1))by(unfold has_word;exact Sm).
destruct(started_tail_return m last _ Hs TailRun)as(v & Bad);discriminate Bad.
* pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(rejected_generic_buffer en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:memory_globals m=memory_globals mid)by exact(f_equal(@memory_globals F)SFm).
apply Tail;split.
{ apply(bank_words_data e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(buffered_same_data mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+ exact(FromQ last Exit(cc_reject_throw_light u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+ destruct(cc_pay_throw _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en & mid & Inner & MGen & GT & SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(generic_throw_light en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm & Om).
pose proof(buffered_throwing_generic en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:state_frame t=state_frame mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
* split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
* exact(proj2 Bm).
Qed.
End Qpe.

Module QaoW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Import QH4.
Import QDt QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGW.
Import alignment.

Import QcY.
Import QS1 QTB QhM Qba.
Import Qad Q4s Qae Qgz Qi1 QTv Qfi Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlp QQ Q1W QfW Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4E QjP QcS QaZ Q5i.

Import Q3k QFw Q39 Q2E QHN QSF QSW Q3p Qpu QqK Q4I Qra Qba QD6 QcS QQ Qdt Q4r Q0X QEW QBC QrC QGj Qac Q49 QIi QkD Qpz Q4J.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QB6 Qsz QCN.
Import SourceAllocation.
Import QtT Q21.
Import QMx Q22.
Import QUY QPB QYN.
Import QiZ Qip Ql3 QcW Qam Qg2 QsS.
Import QGh Qdm QbD Qo6 Qw8.
Import Qwk QzS Qqb.
Import QCU Qei Qdo Qcu QdM Qnw.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qcn Qbk Qah QbG.
Import Qfd.
Import Qaj QY.
Import Qf1 Qel Qao Qan Qbg Qa7 QhH Qe5 Qaf.
Import Qee QbL QaU Qjf QaO QaF.
Import QiR Qhp.
Import Qk4 Qj6.
Import Qeg QID QKh.
Import QgU.
Import QMR QM8.
Import QNd Qv7.
Import Qks QjF QrS QbD Qff.

Import Qlj QeO Qir.
Import QdU QI5 QOh QcY Qk1.
Import QNz QAv Qqj QHs QBe QaC QaI Qbz Qc0.
Import QrZ Qqv.
Import Qii QmQ.
Import Q9v QKk QnN QuQ.
Import QKs QGh Qqb QcW Qo6 Qam Qiw Qwm Q0Y QAM QaN Qad Qwk QzS Qei Qcu QdM Qnw Qg0 QiD Qmu Qa4.
Import Qez Qim QaK.
Import Qjy QfH.
Import QSR QiZ.
Import QpZ QLh Qhl QaQ.
Import Qa3 QaR Qaw Qa2 QaH Qdh Qbi.
Import QJQ Qqr Qw8.

Import Q6v ProtectedGlobal QUe Q0M QWD Qy2 QVh Q5c.
Import QiU QgK Qax QIe QiN Qq8 QHR Ql3 Qip.
Import Qade Q9y QaW Qb5 Qw3 QII Qpy Qae QbP Qat Qhv QdR Qbp Qbt QQ Q5b QabI Q3e QyS Qau Qf3 QjT Qa9 QbC Qag QHx QiE QhB Qi0 Qnk Qij QEH Qro QAa Qjg.
Import Qic QZ Qct Qd8 Qab Qaa QBX Qyx QPt QqU Qdo.
Import SourceSemantics.
Import Q6R QaU QmR QGv Qee Qjy QK1 QhB QfH Qac QpZ Qhl QaO.
Import QaeZ QagZ Q7B QQH Qll QrD.
Import QbE QnN.
Import Q87 QaC QAj Q60 QaW Qbz QdT Qel Qm8 QaaW Qny Qrr QWD QHx.
Import Qbg QiE.
Import QaA.
Import Qy2 QgK Qax Qct QyS QmY QmM QmA QiG QkA Qbp QeJ Qjw QEH Qro Qb5 Qd8 Qbt QaI Qa8 QhC Qpy Qic Qa9.
Import QVE QFf QaL Qp7.

Import QabJ.

Import Qqj Qg0.
Import Qq2 QuC.
Import Qkd Qhf.
Import Qrr Qfn QrD.
Import Qbu Qcc QuJ Qa5 Qat QeC Qcv Qem QlT.
Import Qth.
Import Qu7 Qvu QvH Qft Qqe.
Import Qu8 Qtm.

Import Qag0 Qh0 QafZ.
Import Qx9.
Import QHx.
Import QaMu.
Import QDk QyS QaL.
Import QeJ.
Import QdR Q7t QaeK Qag9.

Import QDW QD1 QDm QE6 Qm7 QES Qj6.
Import QBe Qhz QgR QAv QaI.
Import Q7e.
Import Qmc Qt8.
Import QQH QAj Q60 QhF.
Import QtZ Qw5 Qwc Qvr.
Import Qbi QqE Qvl Qv6 Qeg Qf7 Qc6 QvZ Qar QaX Qef Qb0.
Import Qadx Q7Q.
Import Qt2 QgU.
Import QjJ Qad8 QeO.
Import Q5P Qae0 Qi6.
Import Q9O.
Import Qp7 QadV.
Import Qada.
Import Qwk Qw8 Qqn.

Import Qvv.
Import QB3 Qk4.
Import Quq Qok QsI.
Import Qlu Qca.

Import QHM Qv7.
Import QEw QFx.
Import Qqi Qdy Qai QeD Qb3 Qav QbB Qak QdL.
Import QeS Qpk QuQ.
Import QGm QO8.

Import QFy QuN QsG QjU Qiy Qay QiJ QFL Qco QcM.
Import Qahj.
Import QagY.

Import QsT.
Import QFr QvL Qj8 Qd6.
Import Qqv Qjn Qg8 Qko QrS QaG Qa6 QwD Qii QdT.

Import QfC QPh QmR Qr6 Qdj QkH QaT QZ.

Import QI6.
Import Qau QqR.

Import Qr1 QmZ Qa1 MessageFields.

Import QcZ QaP Qs5.
Import Q1I QGT QpK QnL Qo6 QTn Qo9.
Import QacU Qpm Qev Qab QZq Qqa.
Import QGv Qur Qll Qk1.
Import QacV QaK.

Import QsS QMx Qsz QtT QMl QHN QcS QaD Qae.
Import Qqr Qab9 QSR QzS QdM Qei.
Import QCU QJB.
Import QIz QFE Qql QEx QpI.
Import QHR Qacv Q9w QxP Qee Qfd Qjy QfH QaF QaO.
Import Q2K QCT QrZ Qcu Qnw.
Import QqU QnN QbE.
Import Qnk.
Import Qa8 QGh QaN Qad Qdo.
Import QK1 QxI QkF QhB Qfr QiE Qij Qi0 Quz.
Import Qtd Ql3 Qip Qq8 Qqb QiZ Qam QIe.
Import QcW.
Import Qaca Q4h Qafg QMJ Qhl Qahl.
Import QCk QEy QqP QqV.
Import QmY QmM Qbt QiN Qct Qax.

Import Quc.

Import QXE Qjw Qm1 Qp8 Q2t Qbp Q5Z QkK Qb7 Qjp.
Import QII Q7B Qtk Q87 Qo2 QgK Qm8 QaZ.

Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi QY.
Import Qda QEL Qao.
Import QrH Qhb.
Import QQ QyZ QGI QbL.
Import Qc1.
Import QlX QcY.
Import Qxm Qsd.
Import QKF QjA.
Import QeW Qbc Qaa QbM QoA.
Import Qg1.
Import Qc5 QGK Qmj QiO QjL Qac QaB.

Import Qa4.
Import Qah Qbo Qnd QbG Qj4.
Import Q2D QmT Qbf QbO QaU.
Import Q91 QE8.

Import QbC.
Import Qyn.
Import QaeA.
Import QaeB.
Import QaeQ QOp.
Import Qjo Qafk.
Import QbD QiW.
Import QhV Qb5 Qmy Qc0 QjF Qff Qbz Qaq QaC Qaj.
Import QEP QhG.
Import QUV Qug QqX Qnu QwA.
Import QEv.
Import Qny.
Import QMv Qcm QpP.
Import QaW QIL ProtectedGlobal QTA QvT Q7M QZP QvS Qag Qdm QvA.


Import QabK QqJ QVE QPR QVF Qcs QaA QbS Qbs Qbg.
Import Qpe QSY QZz Q51.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma slot3_kp {F}(x z:state 64 F) ev body leaves r:
code x=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
List.forallb(bound_slot_routine(member_name leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->
bound_frame_writes(member_name leaves)[64;72;192]body=true ->checked_writes body=true ->evaluate(body,x)=(r,z) ->
forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory x a.
Proof.
intros C Ev Fe Calls Glob Slots CW Body.
pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(slot3_body_keep x z ev body leaves r C Ev Calls Glob Slots CW Body)as Keep.
intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j & J & E)]];
[rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia
|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia].
Qed.

 
Lemma charge_inv_light {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "charge_state_gas")args ->
preserves_invocation root start(rjbL o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx & _) & _).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(slot3_kp(set_locals ls(dec_clock x))z ev _ state_charge_leaves r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(rjbL_write x z o ev rec Fe Gap(charge_globals(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.

Definition qbbC {F}(o:state 64 F) ev rec(x:state 64 F):=bank_words o x ev rec /\placed_frame_buffer x ev.

 
Lemma credit_inv_light {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "credit_state_gas_refund")args ->
preserves_invocation root start(qbbC o ev rec)site(strlit "credit_state_gas_refund")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Look)as ->.
destruct Ix as((Sx & Ox) & Bf).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(slot3_kp(set_locals ls(dec_clock x))z ev _[strlit "min"]r(proj1 Mx)Ev Fe
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body)as Kp.
pose proof(credit_globals(set_locals ls(dec_clock x))z r(proj1 Mx)Body)as Gl.
split;[exact(light_frame_keep x z o ev rec Fe Gap Gl Kp(conj Sx Ox))|].
apply(buffer_fields_transfer x z ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold gas_cell;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.

 
Theorem call_prefix_light {F}(start e y o:state 64 F) ev rec r:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_call)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_call))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark funds_mark(function_body guestFn_op_call),e)=(r,y) ->launch_flow r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:checked_extra_effects launch_store(effect_function call_bnd 5)(before_mark funds_mark(function_body guestFn_op_call))=true)
by exact call_prefix_checked.
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T call_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold call_bnd,cc_bnd,launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity) Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(light_extend start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+ apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Ga;subst f.
assert(Wg:(member_name setup_writers(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account") ||bool_decide(strlit "get_account"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;left;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate) Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Ia;subst f.
assert(Wa:(member_name setup_writers(strlit "is_account_alive") ||bool_decide(strlit "is_account_alive"=strlit "get_account") ||bool_decide(strlit "is_account_alive"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "is_account_alive")args Wa ltac:(discriminate) Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Cg;subst f.
exact(charge_inv_light _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Definition cr_push:=match call_reject with Seq a _=>a|_=>panLang.Skip end.
Definition cr_body:=match call_reject with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition cr_s1:=match cr_body with Seq a _=>a|_=>panLang.Skip end.
Definition cr_s2:=match cr_body with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Definition cr_if:=match cr_body with Seq _(Seq _ c)=>c|_=>panLang.Skip end.
Definition st_a(p:panLang.prog 64):=match p with panLang.Store a _=>a|_=>panLang.Const(n2w 0)end.
Definition st_v(p:panLang.prog 64):=match p with panLang.Store _ v=>v|_=>panLang.Const(n2w 0)end.
Example cr_shape:
call_reject=Seq cr_push(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])(Seq cr_s1(Seq cr_s2 cr_if)))) /\
cr_s1=panLang.Store(st_a cr_s1)(st_v cr_s1) /\cr_s2=panLang.Store(st_a cr_s2)(st_v cr_s2).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition credit_bnd f:=bool_decide(f=strlit "credit_state_gas_refund").
Example cr_checks:
checked_effects(effect_function stack_effect 1)cr_push=true /\checked_effects(effect_function credit_bnd 5)cr_if=true /\
slot_write refund_frame_fields(st_a cr_s1)(st_v cr_s1)=true /\slot_write refund_frame_fields(st_a cr_s2)(st_v cr_s2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma call_reject_light {F}(s t o:state 64 F) ev rec:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(call_reject,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs & Bf) Run.
destruct cr_shape as(Sh & S1 & S2).
destruct cr_checks as(Ck1 & Ckf & W1 & W2).
rewrite Sh in Run.
destruct(seq_done _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(light_checked_stack_keep s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(buffered_phrase _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(mapped_preserved _ _ _ _ Push M)as M1.
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(seq_done _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(retclear_light d m2 o ev rec M1 Fe Gap(conj Bm1(proj2 Wm1))Rc)as(B2 & P2).
pose proof(mapped_preserved _ _ _ _ Rc M1)as M2.
destruct(seq_done _ _ _ _ Stores)as(m3 & St1 & Rest2).
destruct(seq_done _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite S1 in St1;rewrite S2 in St2.
pose proof(mapped_preserved _ _ _ _ St1 M2)as M3.
pose proof(mapped_preserved _ _ _ _ St2 M3)as M4.
pose proof(light_refund_store_keep m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(buffered_refund_store m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(light_refund_store_keep m3 m4 o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(buffered_refund_store m3 m4 ev rec _ _ W2 Fe P3 St2)as P4.
set(Q:=qbbC o ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _(Bx & Px);exact(conj(bank_words_data o x y ev rec E Bx)(buffer_data_transfer x y ev E Px))).
assert(Calls:forall site f args,credit_bnd f=true ->calls_here site f args ->preserves_invocation cr_if m4 Q site f args)
by(intros site f args B Here;apply bool_decide_spec in B;subst f;exact(credit_inv_light cr_if m4 o ev rec site args M4 Fe Gap Here)).
pose proof(checked_effects_sound cr_if m4 Q T _(checked_function_invocation cr_if m4 Q T credit_bnd Calls M4 5)M4 cr_if Ckf m4 None u(reached_root _ _)(conj B4(proj2 P4))IfR Logic.I)as(B5 & P5).
assert(E:memory_globals(leave_local m1 u(strlit "empty"))=memory_globals u)by reflexivity.
split;[exact(bank_words_data o u _ ev rec E B5)|exact(buffer_data_transfer u _ ev E P5)].
Qed.

Lemma call_reject_throw_light {F}(s t o:state 64 F) ev rec ex:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(call_reject,s)=(Some(Exception evm_tag ex),t) ->
qbb o ev rec t.
Proof.
intros M Fe Gap(Bs & Bf) Run.
change call_reject with(Seq(match call_reject with Seq a _=>a|_=>panLang.Skip end)(match call_reject with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:checked_effects(effect_function stack_effect 1)(match call_reject with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match call_reject with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)_ Ck m t ex(proj1(mapped_preserved _ _ _ _ Push M))Rest).
- split;[exact(light_checked_stack_keep s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(buffered_phrase _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.

Theorem call_op_light {F}(start e t:state 64 F) ev rec ret:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_call)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_call))e(rjbL e ev rec)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
(bank_words e t ev rec /\placed_frame_buffer t ev) \/
(exists en mid,reached(function_body guestFn_op_call)e(function_body guestFn_generic_call)en /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\state_frame t=state_frame mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0 & Sh & FT).
destruct(checked_prefix_path _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(call_prefix_light start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(returning_sequence _ _ _ _ _ FT Bind)as(m & IfRun & TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->bank_words e t ev rec /\placed_frame_buffer t ev).
{ intros(Bm & Pm).
pose proof(light_checked_stack_keep m last e ev rec QFf.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(buffered_phrase QFf.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:memory_globals t=memory_globals last)by exact(f_equal(@memory_globals F)Exit).
exact(conj(bank_words_data e last t ev rec Et Bl)(proj2(buffered_same_data last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(call_reject_light u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(call_pay_run _ _ _ _(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;subst flag.
assert(Hs:has_word m(strlit "started")(n2w 1))by(unfold has_word;exact Sm).
pose proof(QFf.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+ left.
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(rejected_generic_buffer en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:memory_globals m=memory_globals mid)by exact(f_equal(@memory_globals F)SFm).
apply Tail;split.
* apply(bank_words_data e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
* exact(proj2(buffered_same_data mid m ev rec Em Pm)).
Qed.

Theorem call_throw_light {F}(start e t:state 64 F) ev rec exn:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_call)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_call))e(rjbL e ev rec)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
bank_words e t ev rec /\buffered_stack t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0 & Sh & FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,state_frame t=state_frame x ->qbb e ev rec x ->bank_words e t ev rec /\buffered_stack t ev rec).
{ intros x SF(Bx & Px);assert(Et:memory_globals t=memory_globals x)by exact(f_equal(@memory_globals F)SF).
exact(conj(bank_words_data e x t ev rec Et Bx)(buffered_same_data x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(throwing_prefix_path _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(call_prefix_light start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt & Pt & _).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(call_prefix_light start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' & _) & _ & Ar).
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le' & _)).
destruct(proj1(proj2 Sx'))as(base & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & IfRun & TailRun)|(_ & IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->bank_words e t ev rec /\buffered_stack t ev rec).
{ intros(Bm & Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(light_checked_stack_keep m last e ev rec QFf.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(buffered_phrase QFf.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+ exact(Tail(call_reject_light u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+ destruct(call_pay_run _ _ _ _(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
* subst flag;assert(Hs:has_word m(strlit "started")(n2w 1))by(unfold has_word;exact Sm).
destruct(started_tail_return m last _ Hs TailRun)as(v & Bad);discriminate Bad.
* pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(rejected_generic_buffer en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:memory_globals m=memory_globals mid)by exact(f_equal(@memory_globals F)SFm).
apply Tail;split.
{ apply(bank_words_data e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(buffered_same_data mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+ exact(FromQ last Exit(call_reject_throw_light u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+ destruct(call_pay_throw _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en & mid & Inner & MGen & GT & SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(generic_throw_light en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm & Om).
pose proof(buffered_throwing_generic en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:state_frame t=state_frame mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
* split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
* exact(proj2 Bm).
Qed.
End QaoW.

Module QXd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import Qda Qdj Qhx.
Import QgB Qcs.
Import QGc QoD Qhz.
Import QGD Qgu.


Import QH4.
Import QDt QcG QbB QfG.
Import QuX QGW.


Import QS1 QTB QhM.
Import Q4s Qgz Qi1 Qfi QcP Qha QaD Qkl QaB QuZ Qlp Q1W QfW Qdw.
Import Qj2 Qji Q4E QjP Q5i.
Import Q3k QFw Q39 Q2E QHN QSF QSW Q3p Qpu QqK Q4I Qra Qba QD6 QcS Qdt Q4r Q0X QEW QBC QrC QGj Q49 QIi QkD Qpz Q4J.
Import QMl QjB QTu Qcf QTv Qsk QiK QGf QB6 Qsz QCN.
Import QtT Q21.
Import QMx Q22.
Import QUY QPB QYN.
Import Qg2 QsS.
Import Qdm.

Import QCU.
Import Qbo QbO Qc7 QhD QaG QhP Qec QaS Qbf.
Import QiH Qcn Qbk Qah QbG.
Import Qfd.

Import Qf1 Qan Qa7 QhH Qe5.
Import Qjf.
Import QiR Qhp.
Import Qk4 Qj6.
Import Qeg QID QKh.

Import QMR QM8.
Import QNd Qv7.
Import Qks QjF QrS Qff.

Import Qlj Qir.
Import QdU QI5 QOh QcY.
Import QNz QAv QHs QBe.
Import QrZ Qqv.
Import Qii QmQ.
Import Q9v QKk QuQ.
Import QKs QGh Qqb QcW Qo6 Qam Qiw Qwm Q0Y QAM QaN Qad Qwk QzS Qei Qnw QiD Qmu Qa4.
Import Qez Qim.

Import QSR QiZ.
Import QLh QaQ.
Import Qa3 QaR Qaw Qa2 QaH Qdh Qbi.
Import QJQ Qw8.

Import Q6v ProtectedGlobal QUe Q0M QVh Q5c.
Import QiU QIe QiN Qq8 QHR Ql3 Qip.
Import Qade Q9y Qw3 QII Qae QbP Qhv Q5b QabI Q3e Qf3 QjT QbC Qi0 Qnk Qij QAa Qjg.
Import QBX Qyx QPt QqU Qdo.
Import Q6R QaU QmR QGv Qee Qjy QK1 QhB QfH Qac QpZ.
Import QaeZ QagZ Q7B QQH.
Import QnN.
Import Q87 QAj Q60 QaW Qel QaaW Qny QWD QHx.
Import QiE.
Import QaA.
Import Qy2 Qct QmM QmA QiG QkA QEH Qro Qd8 Qbt Qa8 QhC Qpy Qic Qa9.
Import QVE QFf Qp7.
Import QabJ Qhl Q5P Qqr.

Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qrr QmZ QaT Qfn QrD.
Import Qll Qr1 Qbu Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import Qu8 Qtm.
Import MessageFields Qmc Qt8 QeO QGm QqV QdM QaK Qcu.
Import Qag0 QgU QXE Qh0 QafZ Qbg.
Import Qm8 Qx9 QgK.
Import QqJ QDk QyS QmY Qbp QaL Qb7 Qb5.
Import Qo2 Qau Qjw QeJ Qm1 Qp8 Q2t.
Import QdR QkK Q7t QaeK Qag9 Qjp.
Import Q5Z.
Import asm.
Import QtZ Qw5 Qwc Qvr.
Import Qbi QqE Qvl Qv6 Qeg Qf7 Qc6 QvZ Qar QaX Qef Qb0.
Import Qadx Q7Q.
Import Qt2 QgU.
Import QjJ Qad8 QeO.
Import Q5P Qae0 Qi6.
Import Q9O.
Import Qp7 QadV.
Import Qada.
Import Qwk Qw8 Qqn.

Import Qvv.
Import QB3 Qk4.
Import Quq Qok QsI.
Import Qlu Qca.

Import QHM Qv7.
Import QEw QFx.
Import Qqi Qdy Qai QeD Qb3 Qav QbB Qak QdL.
Import QeS Qpk QuQ.
Import QGm QO8.

Import QFy QuN QsG QjU Qiy Qay QiJ QFL Qco QcM.
Import Qahj.
Import QagY.

Import QsT.
Import QFr QvL Qj8 Qd6.
Import Qqv Qjn Qg8 Qko QrS QaG QwD Qii QdT.

Import QfC QPh QmR Qr6 Qdj QkH QaT QZ.

Import QI6.
Import Qau QqR.

Import Qr1 QmZ Qa1 MessageFields.

Import QcZ QaP Qs5.
Import Q1I QGT QpK QnL Qo6 QTn Qo9.
Import QacU Qpm Qev Qab QZq Qqa.
Import QGv Qur Qll Qk1.
Import QacV QaK.

Import QsS QMx Qsz QtT QMl QHN QcS QaD Qae.
Import Qqr Qab9 QSR QzS QdM Qei.
Import QCU QJB.
Import QIz QFE Qql QEx QpI.
Import QHR Qacv Q9w QxP Qee Qfd Qjy QfH QaF QaO.
Import QDW QD1 QDm QE6 Qm7 QES Qa6 Qj6.
Import Q2K QCT QrZ Qcu Qnw.
Import QqU QnN QbE.
Import Qnk.
Import Qa8 QGh QaN Qad Qdo.
Import QK1 QxI QkF QhB Qfr QiE Qij Qi0 Quz.
Import Qtd Ql3 Qip Qq8 Qqb QiZ Qam QIe.
Import QcW.
Import Qaca Q4h Qafg QMJ Qhl Qahl.
Import QCk QEy QqP QqV.
Import QmY QmM Qbt QiN Qct Qax.

Import Quc.

Import QXE Qjw Qm1 Qp8 Q2t Qbp Q5Z QkK Qb7 Qjp.
Import QabK QqJ QVE QVF QSY Qcs QaA Qbs Qbg.

Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi QY.
Import Qda QEL Qao.
Import QrH Qhb QbS.
Import QQ QyZ QGI QbL.
Import Qc1.
Import QlX QcY.
Import Qxm Qsd.
Import QKF QjA.
Import QeW Qbc Qaa QbM QoA.
Import Qg1.
Import Qc5 QGK Qmj QiO QjL Qac QaB.

Import Qa4.
Import Qah Qbo Qnd QbG Qj4.
Import Q2D QmT Qbf QbO QaU.
Import Q91 QE8.

Import QbC.
Import Qyn.
Import QaeA.
Import QaeB.
Import QaeQ QOp.
Import Qjo Qafk.
Import QbD QiW.
Import QhV Qb5 Qmy Qc0 QjF Qff Qbz Qaq QaC Qaj.
Import QEP QhG.
Import QUV Qug QqX Qnu QwA.
Import QEv.
Import Qny.
Import QMv Qcm QpP.
Import QaW QIL ProtectedGlobal QTA QvT Q7M QZP QvS Qag Qdm QvA.

Import QPR Q51.
Import Base.
Import QrD Qak2 QaaO Qaen Qaae Qbu QT QaL QaF QaO QgT QQ QgF QdG QrL QJy.
Import QN QmM QJ Qa5 Qbs.
Import QPR QOT.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QPR QVF QSY QZz QOT Q96 QII.
Import Qnp Q8Z.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Fixpoint lr2(p:prog 64):option(list(exp 64)):=
match p with
|panLang.Skip=>Some []
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match lr2 a,lr2 b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end
|Dec _ _ _ p|DecCall _ _ _ _ p=>lr2 p
|panLang.Store _ _=>Some []
|panLang.Call(Some(None,None))_ _=>Some []
|_=>None end.

Theorem lr2_return {F} p xs:lr2 p=Some xs ->
forall (root:prog 64)(start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists expr st,List.In expr xs /\ reached root start (panLang.Return expr) st /\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn [lr2] in Check;
repeat match type of Check with context[match ?x with Some _=>_ |None=>_ end]=>
match x with lr2 _=>fail 1 |_=>destruct x end end;
try discriminate Check;
intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;
repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run;
try(injection Run as Run _;discriminate Run)].
all:lazymatch goal with At: reached _ _ (Dec _ _ _ _) _ |- _ =>
destruct(eval st0 e) as[val|] eqn:E;[|discriminate Run];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];
destruct(evaluate(p,_)) as[o u] eqn:Body;injection Run as -> _;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body] |_=>idtac end.
all:lazymatch goal with At: reached _ _ (DecCall _ _ _ _ _) _ |- _ =>
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate Run];
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate Run];
destruct(clock st0=?0) eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;
destruct(evaluate(b,_)) as[[r|] u] eqn:B;[destruct r|];try discriminate Run;
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;
destruct(evaluate(p,_)) as[o z] eqn:Body;injection Run as -> _;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;split;[exact A|split;[exact L|exact Cl]]|exact B|exact S|exact T]]|exact Body] |_=>idtac end.
all:try solve[
destruct(eval st0 e) as[val|] eqn:E;[|discriminate Run];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];
destruct(evaluate(p,_)) as[o u] eqn:Body;injection Run as -> _;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body]].
all:try solve[
destruct(lr2 p1) as[lefts|];[|discriminate Check];destruct(lr2 p2) as[rights|];[injection Check as <-|discriminate Check];
destruct(evaluate(p1,st0)) as[[r|] u] eqn:First;
[injection Run as -> <-;destruct(IHp1 _ eq_refl _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) First) as(x & st & In & R & E);
exists x,st;split;[apply in_or_app;left;exact In|auto]
|destruct(IHp2 _ eq_refl _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)) Run) as(x & st & In & R & E);
exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[
destruct(lr2 p1) as[lefts|];[|discriminate Check];destruct(lr2 p2) as[rights|];[injection Check as <-|discriminate Check];
destruct(eval st0 e) as[[[w]| | ]|] eqn:G;try discriminate Run;
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G)) as Branch;
destruct(negb _) eqn:Z in Run,Branch;
[destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run) as(x & st & In & R & E);exists x,st;split;[apply in_or_app;left;exact In|auto]
|destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run) as(x & st & In & R & E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate Run];
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate Run];
destruct(clock st0=?0) eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;
destruct(evaluate(b,_)) as[[r|] u] eqn:B;[destruct r|];try discriminate Run;
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;
destruct(evaluate(p,_)) as[o z] eqn:Body;injection Run as -> _;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body]].
all:try solve[
injection Check as <-;destruct(eval st0 e) eqn:E;[|discriminate Run];destruct(_<=?_) in Run;[injection Run as -> _|discriminate Run];
exists e,st0;split;[now left|auto]].
all:repeat match goal with q:(_*_)%type |- _ => destruct q end;
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check;
cbn in Run;repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;
repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run.
Qed.

 
Example gc_rest2_returns:lr2 gc_rest2=Some[panLang.Const(n2w 1)].
Proof. vm_compute;reflexivity. Qed.
Lemma gc_rest2_one {F}(u last:state 64 F) v:evaluate(gc_rest2,u)=(Some(panSem.Return v),last) ->v=ValWord(n2w 1).
Proof.
intro Run;destruct(lr2_return _ _ gc_rest2_returns gc_rest2 u u last v(reached_root _ _)Run)as(e & st & [<-|[]] & _ & Read).
cbn in Read;injection Read as <-;reflexivity.
Qed.

 
Definition sc_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "start_child") |_=>false end.


Definition sc_args:=match prefix_target sc_mark [] gc_rest2 with Some(Seq(panLang.Call _ _ a)_)=>a |_=>[] end.
Definition sc_call:prog 64:=panLang.Call(Some(None,None))(strlit "start_child")sc_args.
Example sc_cut:prefix_target sc_mark [] gc_rest2=Some(Seq sc_call(panLang.Return(panLang.Const(n2w 1)))).
Proof. vm_compute;reflexivity. Qed.






 
End QXd.

Module Qvm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Import QH4.
Import QDt QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGW.
Import alignment.

Import QcY.
Import QS1 QTB QhM Qba.
Import Qad Q4s Qae Qgz Qi1 QTv Qfi Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlp QQ Q1W QfW Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4E QjP QcS QaZ Q5i.

Import Q3k QFw Q39 Q2E QHN QSF QSW Q3p Qpu QqK Q4I Qra Qba QD6 QcS QQ Qdt Q4r Q0X QEW QBC QrC QGj Qac Q49 QIi QkD Qpz Q4J.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QB6 Qsz QCN.
Import SourceAllocation.
Import QtT Q21.
Import QMx Q22.
Import QUY QPB QYN.
Import QiZ Qip Ql3 QcW Qam Qg2 QsS.
Import QGh Qdm QbD Qo6 Qw8.
Import Qwk QzS Qqb.
Import QCU Qei Qdo Qcu QdM Qnw.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qcn Qbk Qah QbG.
Import Qfd.
Import Qaj QY.
Import Qf1 Qel Qao Qan Qbg Qa7 QhH Qe5 Qaf.
Import Qee QbL QaU Qjf QaO QaF.
Import QiR Qhp.
Import Qk4 Qj6.
Import Qeg QID QKh.
Import QgU.
Import QMR QM8.
Import QNd Qv7.
Import Qks QjF QrS QbD Qff.

Import Qlj QeO Qir.
Import QdU QI5 QOh QcY Qk1.
Import QNz QAv Qqj QHs QBe QaC QaI Qbz Qc0.
Import QrZ Qqv.
Import Qii QmQ.
Import Q9v QKk QnN QuQ.
Import QKs QGh Qqb QcW Qo6 Qam Qiw Qwm Q0Y QAM QaN Qad Qwk QzS Qei Qcu QdM Qnw Qg0 QiD Qmu Qa4.
Import Qez Qim QaK.
Import Qjy QfH.
Import QSR QiZ.
Import QpZ QLh Qhl QaQ.
Import Qa3 QaR Qaw Qa2 QaH Qdh Qbi.
Import QJQ Qqr Qw8.

Import Q6v ProtectedGlobal QUe Q0M QWD Qy2 QVh Q5c.
Import QiU QgK Qax QIe QiN Qq8 QHR Ql3 Qip.
Import Qade Q9y QaW Qb5 Qw3 QII Qpy Qae QbP Qat Qhv QdR Qbp Qbt QQ Q5b QabI Q3e QyS Qau Qf3 QjT Qa9 QbC Qag QHx QiE QhB Qi0 Qnk Qij QEH Qro QAa Qjg.
Import Qic QZ Qct Qd8 Qab Qaa QBX Qyx QPt QqU Qdo.
Import SourceSemantics.
Import Q6R QaU QmR QGv Qee Qjy QK1 QhB QfH Qac QpZ Qhl QaO.
Import QaeZ QagZ Q7B QQH Qll QrD.
Import QbE QnN.
Import Q87 QaC QAj Q60 QaW Qbz QdT Qel Qm8 QaaW Qny Qrr QWD QHx.
Import Qbg QiE.
Import QaA.
Import Qy2 QgK Qax Qct QyS QmY QmM QmA QiG QkA Qbp QeJ Qjw QEH Qro Qb5 Qd8 Qbt QaI Qa8 QhC Qpy Qic Qa9.
Import QVE QFf QaL Qp7.

Import QabJ.

Import Qqj Qg0.
Import Qq2 QuC.
Import Qkd Qhf.
Import Qrr Qfn QrD.
Import Qbu Qcc QuJ Qa5 Qat QeC Qcv Qem QlT.
Import Qth.
Import Qu7 Qvu QvH Qft Qqe.
Import Qu8 Qtm.

Import Qag0 Qh0 QafZ.
Import Qx9.
Import QHx.
Import QaMu.
Import QDk QyS QaL.
Import QeJ.
Import QdR Q7t QaeK Qag9.

Import QDW QD1 QDm QE6 Qm7 QES Qj6.
Import QBe Qhz QgR QAv QaI.
Import Q7e.
Import Qmc Qt8.
Import QQH QAj Q60 QhF.
Import QtZ Qw5 Qwc Qvr.
Import Qbi QqE Qvl Qv6 Qeg Qf7 Qc6 QvZ Qar QaX Qef Qb0.
Import Qadx Q7Q.
Import Qt2 QgU.
Import QjJ Qad8 QeO.
Import Q5P Qae0 Qi6.
Import Q9O.
Import Qp7 QadV.
Import Qada.
Import Qwk Qw8 Qqn.

Import Qvv.
Import QB3 Qk4.
Import Quq Qok QsI.
Import Qlu Qca.

Import QHM Qv7.
Import QEw QFx.
Import Qqi Qdy Qai QeD Qb3 Qav QbB Qak QdL.
Import QeS Qpk QuQ.
Import QGm QO8.

Import QFy QuN QsG QjU Qiy Qay QiJ QFL Qco QcM.
Import Qahj.
Import QagY.

Import QsT.
Import QFr QvL Qj8 Qd6.
Import Qqv Qjn Qg8 Qko QrS QaG Qa6 QwD Qii QdT.

Import QfC QPh QmR Qr6 Qdj QkH QaT QZ.

Import QI6.
Import Qau QqR.

Import Qr1 QmZ Qa1 MessageFields.

Import QcZ QaP Qs5.
Import Q1I QGT QpK QnL Qo6 QTn Qo9.
Import QacU Qpm Qev Qab QZq Qqa.
Import QGv Qur Qll Qk1.
Import QacV QaK.

Import QsS QMx Qsz QtT QMl QHN QcS QaD Qae.
Import Qqr Qab9 QSR QzS QdM Qei.
Import QCU QJB.
Import QIz QFE Qql QEx QpI.
Import QHR Qacv Q9w QxP Qee Qfd Qjy QfH QaF QaO.
Import Q2K QCT QrZ Qnw.
Import QqU QnN QbE.
Import Qnk.
Import Qa8 QGh QaN Qad Qdo.
Import QK1 QxI QkF QhB Qfr QiE Qij Qi0 Quz.
Import Qtd Ql3 Qip Qq8 Qqb QiZ Qam QIe.
Import QcW.
Import Qaca Q4h Qafg QMJ Qhl Qahl.
Import QCk QEy QqP QqV.
Import QmY QmM Qbt QiN Qax.

Import Quc.

Import QXE Qjw Qm1 Qp8 Q2t Qbp Q5Z QkK Qb7 Qjp.
Import QII Q7B Qtk Q87 Qo2 Qm8 QaZ.

Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi QY.
Import Qda QEL Qao.
Import QrH Qhb.
Import QQ QyZ QGI QbL.
Import Qc1.
Import QlX QcY.
Import Qxm Qsd.
Import QKF QjA.
Import QeW Qbc Qaa QbM QoA.
Import Qg1.
Import Qc5 QGK Qmj QiO QjL Qac QaB.

Import Qa4.
Import Qah Qbo Qnd QbG Qj4.
Import Q2D QmT Qbf QbO QaU.
Import Q91 QE8.

Import QbC.
Import Qyn.
Import QaeA.
Import QaeB.
Import QaeQ QOp.
Import Qjo Qafk.
Import QbD QiW.
Import QhV Qb5 Qmy Qc0 QjF Qff Qbz Qaq QaC Qaj.
Import QEP QhG.
Import QUV Qug QqX Qnu QwA.
Import QEv.
Import Qny.
Import QMv Qcm QpP.
Import QaW QIL ProtectedGlobal QTA QvT Q7M QZP QvS Qag Qdm QvA.


Import QabK QqJ QVE QPR QVF Qcs QaA QbS Qbs Qbg.
Import Qpe QSY QZz Q51.
Import QgK Qct Qcu.
Import Base.
Import QrD Qak2 QaaO Qaen Qaae Qbu QT QaL QaF QaO QgT QQ QgF QdG QrL QJy.
Import QN QmM QJ Qa5 Qbs.

Import QPR QSY QZz QOT QII.
Import Q8Z.

Import QaoW Qpe Qm8 Qnp QXd Q96 Q16 QVF.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma qbb_data {F}(o x y:state 64 F) ev rec:memory_globals y=memory_globals x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intros E(B & P);exact(conj(bank_words_data o x y ev rec E B)(buffer_data_transfer x y ev E P)). Qed.

Lemma qbb_frame {F}(o x y:state 64 F) ev rec:state_frame y=state_frame x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intro E;exact(qbb_data o x y ev rec(f_equal(@memory_globals F)E)). Qed.

 
Lemma qbb_write {F}(s t o:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
qbb o ev rec s ->qbb o ev rec t.
Proof.
intros Fe Gap Gl Kp(Bx & Bf).
split;[exact(light_frame_keep s t o ev rec Fe Gap Gl Kp Bx)|].
apply(buffer_fields_transfer s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold gas_cell;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.

 
Lemma buffered_stack_invocation {F} root(start:state 64 F) ev rec site f args:
mapped start ->frame_record ev ->stack_effect f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>buffered_stack x ev rec)site f args.
Proof.
intros M Fr Check Here x body ls rt o z Visit((Ex & Cur & Empty & Sx) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key handler_global_keys ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(effect_member f Check))as K.
exact(preserves_key_sound key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold active_child;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w & Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:placed_stack z ev ->placed_frame_buffer z ev ->buffered_stack z ev rec)by(intros St Buf;split;[unfold startup_stack;tauto|exact Buf]).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ apply Finish;[exact(slot_helper_placed x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(slot_buffer x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(stack_pop_placed(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(pop_buffer(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(buffer_data_transfer x _ ev eq_refl Gx))].
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args body ls rt(proj1 Mx)Enter)as(-> & Width).
apply Finish;[exact(stack_push_placed(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(push_buffer(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(buffer_data_transfer x _ ev eq_refl Gx)).
Qed.

Lemma stack_inv_q {F} root(start o:state 64 F) ev rec site f args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->stack_effect f=true ->calls_here site f args ->
preserves_invocation root start(qbb o ev rec)site f args.
Proof.
intros M Fe Gap Se Here x p ls rt r z At(Bx & Px)Enter Body Fl.
pose proof(banked_stack_invocation root start o ev rec site f args M Fe Gap Se Here x p ls rt r z At Bx Enter Body Fl)as Bz.
pose proof(buffered_stack_invocation root start ev rec site f args M Fe Se Here x p ls rt r z At(conj(proj1(proj1 Bx))Px)Enter Body Fl)as Pz.
exact(conj Bz(proj2 Pz)).
Qed.

 
Lemma charge_inv_q {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "charge_state_gas")args ->
preserves_invocation root start(qbb o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx & _) & _).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(slot3_kp(set_locals ls(dec_clock x))z ev _ state_charge_leaves r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(qbb_write x z o ev rec Fe Gap(charge_globals(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.

 
Lemma retclear_light_r {F}(x z o:state 64 F) ev rec r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->
qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx & Ox) & Bx) Run Flow.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qau.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
split.
- apply(light_refund_keep x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto.
- apply(buffer_fields_transfer x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
intros i I;unfold gas_cell;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(unfold buffer_offset in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold buffer_offset in I;cbn in J,I;intuition lia.
Qed.

 
Lemma store_light_q {F}(x z o:state 64 F) ev rec a e r:
slot_write[64;72;184]a e=true ->frame_record ev ->w2n rec+104<=w2n ev ->
qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->launch_flow r ->qbb o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(qbb_write x z o ev rec Fe Gap(proj2(store_keeps_bindings _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

 
Definition gcw {F}(o:state 64 F) ev rec(q:panLang.prog 64)(s:state 64 F):=forall site f args,gc_wr f=true ->calls_here site f args ->
preserves_invocation q s(qbb o ev rec)site f args.

 
Lemma gc_keep_light {F}(s t o:state 64 F) ev rec stmt r:
checked_extra_effects gc_store(effect_function gc_bnd 5)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gcw o ev rec stmt s ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(qbb_data o x y ev rec E)).
assert(Calls:forall site f args,gc_bnd f=true ->calls_here site f args ->preserves_invocation stmt s Q site f args).
{ intros site f args B Here.
unfold gc_bnd in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- exact(stack_inv_q stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;exact(charge_inv_q stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;exact(credit_inv_light stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(checked_extra_effects_sound stmt s Q Transfer _(checked_function_invocation stmt s Q Transfer gc_bnd Calls M 5)M gc_store _ stmt Check s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold gc_store,cc_special in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply retclear_shape in Rc;subst q.
exact(retclear_light_r x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _;reflexivity. }
subst r0;destruct Ix as(Bx & Px).
split;[exact(light_refund_store_keep x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(buffered_refund_store x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(store_light_q x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.

 
Lemma gc_stage_light {F}(en u last o:state 64 F) ev rec c a b ret:
checked_extra_effects gc_store(effect_function gc_bnd 5)a=true ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached gc_body en(Seq(If c a panLang.Skip)b)u ->(forall s,reached gc_body en a s ->gcw o ev rec a s) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_keep_light u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_keep_light u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

Lemma gc_stage_x_light {F}(en u last o:state 64 F) ev rec c a b ex:
checked_extra_effects gc_store(effect_function gc_bnd 5)a=true ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached gc_body en(Seq(If c a panLang.Skip)b)u ->(forall s,reached gc_body en a s ->gcw o ev rec a s) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_keep_light u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_keep_light u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

 
Definition gc_writers_at {F}(o:state 64 F) ev rec(en:state 64 F):=
gcw o ev rec(before_mark gc_m1 gc_body)en /\
(forall q s,reached gc_body en q s ->gcw o ev rec q s) /\
(forall s,reached gc_body en gc_rest1 s ->gcw o ev rec(before_mark gc_m2 gc_rest1)s).

 
Theorem gc_return_light {F}(en t o:state 64 F) ev rec ret:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->gc_writers_at o ev rec en ->
qbb o ev rec en ->evaluate(gc_body,en)=(Some(panSem.Return ret),t) ->
qbb o ev rec t \/
exists u last,reached gc_body en gc_rest2 u /\qbb o ev rec u /\
evaluate(gc_rest2,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Fe Gap(W1 & Wr & W2) Ien Run.
destruct gc_checked as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(checked_prefix_path _ _ _ _ C1 _ _ _ _ _(reached_root gc_body en)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(gc_keep_light en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(qbb_data o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(gc_stage_light en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(qbb_frame o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(checked_prefix_path _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2 & last2 & Path2 & Site2 & _ & Bind2).
destruct(caller_path_exit_frame _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(before_mark_state _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(gc_keep_light m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(qbb_data o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:state_frame t=state_frame last2)by(rewrite Exit;exact Exit2).
destruct(gc_stage_light en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(qbb_frame o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

 
Theorem gc_throw_light {F}(en t o:state 64 F) ev rec ex:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->gc_writers_at o ev rec en ->
qbb o ev rec en ->evaluate(gc_body,en)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb o ev rec t \/
exists u last,reached gc_body en gc_rest2 u /\qbb o ev rec u /\
evaluate(gc_rest2,u)=(Some(Exception(strlit "EvmErr")ex),last) /\state_frame t=state_frame last.
Proof.
intros M Fe Gap(W1 & Wr & W2) Ien Run.
destruct gc_checked as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(throwing_prefix_path _ _ _ C1 gc_body en en t _ ex(reached_root gc_body en)Run)as[Pre|(u & last & Path & Site & Bind)].
{ left;exact(gc_keep_light en t o ev rec _ _ K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(gc_keep_light en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(qbb_data o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(gc_stage_x_light en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(qbb_frame o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(throwing_prefix_path _ _ _ C2 gc_body en m last _ ex SiteR Rest)as[Pre2|(u2 & last2 & Path2 & Site2 & Bind2)].
{ left;exact(qbb_frame o last t ev rec Exit(gc_keep_light m last o ev rec _ _ K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(before_mark_state _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(gc_keep_light m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(qbb_data o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:state_frame t=state_frame last2)by(rewrite Exit;exact Exit2).
destruct(gc_stage_x_light en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(qbb_frame o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

 
Theorem create_prefix_light {F}(start e y o:state 64 F) ev rec r:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_create)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark create_mark(function_body guestFn_op_create))e(rjbL o ev rec)site f args) ->
(forall site f args,create_wr f=true ->calls_here site f args ->
preserves_invocation(before_mark create_mark(function_body guestFn_op_create))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark create_mark(function_body guestFn_op_create),e)=(r,y) ->launch_flow r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:checked_extra_effects launch_store(effect_function create_bnd 5)(before_mark create_mark(function_body guestFn_op_create))=true)
by exact create_prefix_checked.
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T create_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold create_bnd in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold create_rd in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity) Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(light_extend start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+ apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Ga;subst f.
assert(Wg:(member_name setup_writers(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate) Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

 
Theorem create_op_light {F}(start e t:state 64 F) ev rec ret:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_create)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark create_mark(function_body guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall site f args,create_wr f=true ->calls_here site f args ->
preserves_invocation(before_mark create_mark(function_body guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall en,reached(function_body guestFn_op_create)e gc_body en ->gc_writers_at e ev rec en) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_create,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(function_body guestFn_op_create)e gc_rest2 u2 /\qbb e ev rec u2 /\
evaluate(gc_rest2,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\state_frame t=state_frame last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(checked_prefix_path _ _ _ _ create_cut _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(create_prefix_light start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & v & w' & En & Body & Sh1 & Sh2 & TailRun & SFw).
pose proof(create_entry u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(qbb_data e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:state_frame t=state_frame w')by(rewrite Exit;exact SFw).
destruct(gc_return_light en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(qbb_frame e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(light_checked_stack_keep post w' e ev rec QFf.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(buffered_phrase QFf.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(qbb_frame e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(gc_rest2_one u2 last2 v Rest)as ->.
assert(Hs:has_word(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QFf.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

 
Theorem create_throw_light {F}(start e t:state 64 F) ev rec ex:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_create)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark create_mark(function_body guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall site f args,create_wr f=true ->calls_here site f args ->
preserves_invocation(before_mark create_mark(function_body guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall en,reached(function_body guestFn_op_create)e gc_body en ->gc_writers_at e ev rec en) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
(forall u2 last2 exn,reached(function_body guestFn_op_create)e gc_rest2 u2 ->qbb e ev rec u2 ->
evaluate(gc_rest2,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(function_body guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(throwing_prefix_path _ _ _ create_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(create_prefix_light start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt & Pt & _);exact(conj Bt Pt). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(create_prefix_light start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & En & Cases).
pose proof(create_entry u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(qbb_data e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body & SFw)|(v & w' & Body & Sh1 & Sh2 & TailRun & SFw)].
- assert(SFt:state_frame t=state_frame z0)by(rewrite Exit;exact SFw).
destruct(gc_throw_light en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ exact(qbb_frame e z0 t ev rec SFt Iz).
+ assert(SF3:state_frame t=state_frame last2)by(rewrite SFt;exact SF2).
exact(qbb_frame e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:state_frame t=state_frame w')by(rewrite Exit;exact SFw).
destruct(gc_return_light en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(qbb_frame e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(light_checked_stack_keep post w' e ev rec QFf.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(buffered_phrase QFf.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(qbb_frame e w' t ev rec SFt(conj Bw(proj2 Pw))).
+ pose proof(gc_rest2_one u2 last2 v Rest)as ->.
assert(Hs:has_word(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return _ _ _ Hs TailRun)as(v' & Bad);discriminate Bad.
Qed.
End Qvm.

Module Qala.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Import QH4.
Import QDt QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGW.
Import alignment.

Import QcY.
Import QS1 QTB QhM Qba.
Import Qad Q4s Qae Qgz Qi1 QTv Qfi Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlp QQ Q1W QfW Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4E QjP QaZ Q5i.
Import Q3k QFw Q39 Q2E QHN QSF QSW Q3p Qpu QqK Q4I Qra Qba QD6 QcS QQ Qdt Q4r Q0X QEW QBC QrC QGj Qac Q49 QIi QkD Qpz Q4J.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QB6 Qsz QCN.
Import SourceAllocation.
Import QtT Q21.
Import QMx Q22.
Import QUY QPB QYN.
Import QiZ Qip Ql3 QcW Qam Qg2 QsS.
Import QGh Qdm QbD Qo6 Qw8.
Import Qwk QzS Qqb.
Import QCU Qei Qdo Qcu QdM Qnw.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qcn QbG.
Import Qfd.
Import Qaj QY.
Import Qf1 Qel Qao Qan Qbg Qa7 QhH Qe5 Qaf.
Import Qee QbL QaU Qjf QaO QaF.
Import QiR Qhp.
Import Qk4.
Import Qeg QID QKh.
Import QgU.
Import QMR QM8.
Import QNd Qv7.
Import Qks QjF QrS QbD Qff.

Import Qlj QeO Qir.
Import QdU QI5 QOh QcY Qk1.
Import QNz QAv Qqj QHs QBe QaC QaI Qbz Qc0.
Import Qqv.
Import Qii QmQ.
Import Q9v QKk QuQ.
Import QKs QGh Qqb QcW Qo6 Qam Qiw Qwm Q0Y QAM QaN Qad Qwk QzS Qei QdM Qg0 QiD Qmu Qa4.
Import Qez Qim QaK.
Import Qjy QfH.
Import QSR QiZ.

Import Qbk.




Import QDW QD1 QDm QE6 Qm7 QcX Qa8 QES Qa6 Qj6.
Import QrZ Qnw.
Import QnN QbE.

Import Qa1 QhS QPY QSc QSv.
Import Qah Qcu Q2K QCT QapI QB3 Quq Qfr Qc5.
Import QpZ QLh Qhl QaQ.
Import Qa3 QaR Qaw Qa2 QaH Qdh Qbi.
Import QJQ Qqr Qw8.

Import Q6v ProtectedGlobal QUe Q0M QWD Qy2 QVh Q5c.
Import QiU QgK Qax QIe QiN Qq8 QHR Ql3 Qip.
Import Qade Q9y QaW Qb5 Qw3 QII Qpy Qae QbP Qat Qhv QdR Qbp Qbt QQ Q5b QabI Q3e QyS Qau Qf3 QjT Qa9 QbC Qag QHx QiE QhB Qi0 Qnk Qij QEH Qro QAa Qjg.
Import Qic QZ Qct Qd8 Qab Qaa QBX Qyx QPt QqU Qdo.
Import SourceSemantics.
Import Q6R QmR Qac QpZ.
Import QaeZ QagZ Q7B QQH.

Import Q87 QAj Q60 QaW Qel QaaW Qny QWD QHx.

Import QaA.
Import Qy2 Qct QyS QmY QmM QmA QiG QkA Qbp QEH Qro Qb5 Qd8 Qbt QhC Qpy Qic Qa9.
Import QVE QFf Qp7.
Import QabJ Q5P.

Import QT QN Qqj Qg0 Qaj Qa1.
Import QU QY QhG Qc0 Qaq Qq2 QuC.
Import Qkd Qhf QaI QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau Qfn QrD.
Import Qll Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import Qu7 Qvu QvH Qab QbE QdT Qft QZ Qg8 Qjn QbL Qqe QJ.
Import Qu8 Qtm.
Import MessageFields Qmc Qt8 QeO QGm QqV QaK.
Import Qag0 QgU QXE Qh0 Qp8 QeJ QafZ Qjp Qbg.
Import Qm8 Qx9 QgK.
Import Qqr Qab9 QSR QzS QdM Qei.
Import Qvv.
Import QB3 Qk4.
Import Quq Qok QsI.
Import QrZ QbS QaC Qcm Qlu Qcu QwD Qca Qbz.
Import Qnw QCT Qc5 Qa6.
Import QHM Qv7 QnN.
Import QqU Qj4 Qff QEw QFx.
Import Qqi QeD Qaf Qav QbB QdL QbM.
Import QCU QJB.
Import QIz QFE Qql Qjw Qm1 QEx QpI.
Import QHR Qacv Q9w QxP Qee Qfd Qjy QfH QaU QaF.
Import Qa8 QGh QaN Qad Qdo.
Import QK1 Qbf Qfr QiE Qij Quz QcY.
Import Qtd Ql3 Qip Qq8 Qqb QiZ Qam QIe QcW QiN.
Import Q4h QxI QkF QhB Qax Qdm QbD Qi0 Qnk Qb3 Qdy Qai QG Qaa Qak QQ QaO.
Import Quc Qhl QGv.
Import SourceSemantics Parameters.
Import QtZ Qw5 Qwc Qvr Qca.
Import Qbi QqE Qvl Qv6 Qeg Qf7 QvZ Qar QaX Qef Qb0.
Import Qadx Q7Q.
Import Qt2 QgU.
Import QjJ Qad8 QeO.
Import Q5P Qae0 Qi6.
Import Q1I QGT QpK QTn Qo9.
Import QacU Qpm Qab.
Import QGv Qur Qll Qk1.


Import QamP Q27.
Import QAR Qc7.
Import QaF QaO.
Import QdL.
Import QUo Qfr QpV Qc6 QDD QMO.
Import QQm QED.
Import QwG Qi0 QiE.
Import QlI QE1 QLm.
Import QhB.
Import QIH QGa QrG.
Import Q5q QVD QsJ QaQ QqI QEl.
Import QWQ QMc.
Import Q9R QLu Qaz.
Import QzA QMe Qxu Qdy.
Import QBS QCm QyC.
Import Qro Qrn.
Import Qyx.
Import QLn.
Import QIS.
Import QamO QJe QQa.
Import Q5c QVh QUe Q0M Qa9.
Import Q9O.
Import Qp7 QadV.
Import Qada.
Import Qqb Qo6 Qwk Qw8 QzS Qad QZq Ql3 Qqn Qqa QK1.

Import QxI QeS Qpk QuQ.
Import QGm QnL QO8.
Import Qjy.
Import QFy QuN QsG QjU Qiy Qay QiJ QFL Qco QcM Qev.
Import Qahj.
Import QagY.

Import QsT Qnk.
Import QFr QbE QvL Qj8 Qd6 Qnw.
Import Quz Qqv Qjn Qg8 Qko QrS Qcu QaG Qa6 QwD Qii QdT.

Import QfC QPh QmR Qr6 Qdj QkH QaT QZ.

Import QI6.
Import QqR.

Import Qr1 QmZ Qa1 MessageFields.

Import QcZ QaP Qs5 QdM QnN.
Import Qip QkF QacV QIe Qdo QaK.

Import QGh QsS QMx Qsz QtT QMl QHN QcS QaD QaN Qae.
Import QcW.
Import Qaca Q4h Qafg QMJ Qhl Qahl.
Import QCk QEy QqP QqV.
Import QmM Qbt QiN Qct Qax.

Import Quc.
Import QyS QmY QaL.
Import Qo2 Qau QeJ.
Import QdR Q7t QaeK Qag9.


Import QXE Qjw Qm1 Qp8 Q2t Qbp Q5Z QkK Qb7 Qjp.
Import QDk Qbu.
Import QabK QVE QVF Qcs QaA Qbs Qbg.

Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi QY.
Import Qda QEL Qao.
Import QrH Qhb QbS.
Import QQ QyZ QGI QbL.
Import Qc1.
Import QlX QcY.
Import Qxm Qsd.
Import QKF QjA.
Import QeW Qbc Qaa QbM QoA.
Import Qg1.
Import Qc5 QGK Qmj QiO QjL Qac QaB.

Import Qa4.
Import Qah Qbo Qnd QbG Qj4.
Import Q2D QmT Qbf QbO QaU.
Import Q91 QE8.

Import QbC.
Import Qyn.
Import QaeA.
Import QaeB.
Import QaeQ QOp.
Import Qjo Qafk.
Import QbD QiW.
Import QhV Qb5 Qmy Qc0 QjF Qff Qbz Qaq QaC Qaj.
Import QEP QhG.
Import QUV Qug QqX Qnu QwA.
Import QEv.
Import Qny.
Import QMv Qcm QpP.
Import QaW QIL ProtectedGlobal QTA QvT Q7M QZP QvS Qag Qdm QvA.

Import QPR Q51.
Import QagF QSY QZz.
Import QaoG Q16 Q96 QOT.
Import Q3Y Q2n Qnp.
Import Qy2 Qij Qq8 QqJ.
Local Opaque guest_table guestAst evaluate dispatcher.

Import QKN QiE QgK Qct Qi0 Qnk.
Open Scope N_scope.

 
Lemma high_keys_banks {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
bank_words origin s ev rec ->placed_frame_buffer s ev ->bank_words origin t ev rec /\placed_frame_buffer t ev.
Proof.
intros Fr Gap Gk Mem(Sx & Ob)Buf.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[split|].
- exact(executing_stack_high_keys s t ev rec Fr Gap Gk Mem Sx).
- intros a A;rewrite Mem;[exact(Ob a A)|].
destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);change(dimword 64)with 18446744073709551616;lia);lia|lia].
- apply(buffer_fields_transfer s t ev);[apply Gk;cbn;tauto| |exact Buf].
intros i I;unfold buffer_offset in I;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qala.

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
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Import QH4.
Import QDt QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGW.
Import alignment.

Import QcY.
Import QS1 QTB QhM Qba.
Import Qad Q4s Qae Qgz Qi1 QTv Qfi Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlp QQ Q1W QfW Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4E QjP QcS QaZ Q5i.

Import Q3k QFw Q39 Q2E QHN QSF QSW Q3p Qpu QqK Q4I Qra Qba QD6 QcS QQ Qdt Q4r Q0X QEW QBC QrC QGj Qac Q49 QIi QkD Qpz Q4J.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QB6 Qsz QCN.
Import SourceAllocation.
Import QtT Q21.
Import QMx Q22.
Import QUY QPB QYN.
Import QiZ Qip Ql3 QcW Qam Qg2 QsS.
Import QGh Qdm QbD Qo6 Qw8.
Import Qwk QzS Qqb.
Import QCU Qei Qdo Qcu QdM Qnw.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qcn Qbk Qah QbG.
Import Qfd.
Import Qaj QY.
Import Qf1 Qel Qao Qan Qbg Qa7 QhH Qe5 Qaf.
Import Qee QbL QaU Qjf QaO QaF.
Import QiR Qhp.
Import Qk4 Qj6.
Import Qeg QID QKh.
Import QgU.
Import QMR QM8.
Import QNd Qv7.
Import Qks QjF QrS QbD Qff.

Import Qlj QeO Qir.
Import QdU QI5 QOh QcY Qk1.
Import QNz QAv Qqj QHs QBe QaC QaI Qbz Qc0.
Import QrZ Qqv.
Import Qii QmQ.
Import Q9v QKk QnN QuQ.
Import QKs QGh Qqb QcW Qo6 Qam Qiw Qwm Q0Y QAM QaN Qad Qwk QzS Qei Qcu QdM Qnw Qg0 QiD Qmu Qa4.
Import Qez Qim QaK.
Import Qjy QfH.
Import QSR QiZ.
Import QpZ QLh Qhl QaQ.
Import Qa3 QaR Qaw Qa2 QaH Qdh Qbi.
Import QJQ Qqr Qw8.

Import Q6v ProtectedGlobal QUe Q0M QWD Qy2 QVh Q5c.
Import QiU QgK Qax QIe QiN Qq8 QHR Ql3 Qip.
Import Qade Q9y QaW Qb5 Qw3 QII Qpy Qae QbP Qat Qhv QdR Qbp Qbt QQ Q5b QabI Q3e QyS Qau Qf3 QjT Qa9 QbC Qag QHx QiE QhB Qi0 Qnk Qij QEH Qro QAa Qjg.
Import Qic QZ Qct Qd8 Qab Qaa QBX Qyx QPt QqU Qdo.
Import SourceSemantics.
Import Q6R QaU QmR QGv Qee Qjy QK1 QhB QfH Qac QpZ Qhl QaO.
Import QaeZ QagZ Q7B QQH Qll QrD.
Import QbE QnN.
Import Q87 QaC QAj Q60 QaW Qbz QdT Qel Qm8 QaaW Qny Qrr QWD QHx.
Import Qbg QiE.
Import QaA.
Import Qy2 QgK Qax Qct QyS QmY QmM QmA QiG QkA Qbp QeJ Qjw QEH Qro Qb5 Qd8 Qbt QaI Qa8 QhC Qpy Qic Qa9.
Import QVE QFf QaL Qp7.

Import QabJ.

Import Qqj Qg0.
Import Qq2 QuC.
Import Qkd Qhf.
Import Qrr Qfn QrD.
Import Qbu Qcc QuJ Qa5 Qat QeC Qcv Qem QlT.
Import Qth.
Import Qu7 Qvu QvH Qft Qqe.
Import Qu8 Qtm.

Import Qag0 Qh0 QafZ.
Import Qx9.
Import QHx.
Import QaMu.
Import QDk QyS QaL.
Import QeJ.
Import QdR Q7t QaeK Qag9.

Import QDW QD1 QDm QE6 Qm7 QES Qj6.
Import QBe Qhz QgR QAv QaI.
Import Q7e.
Import Qmc Qt8.
Import QQH QAj Q60 QhF.
Import QtZ Qw5 Qwc Qvr.
Import Qbi QqE Qvl Qv6 Qeg Qf7 Qc6 QvZ Qar QaX Qef Qb0.
Import Qadx Q7Q.
Import Qt2 QgU.
Import QjJ Qad8 QeO.
Import Q5P Qae0 Qi6.
Import Q9O.
Import Qp7 QadV.
Import Qada.
Import Qwk Qw8 Qqn.

Import Qvv.
Import QB3 Qk4.
Import Quq Qok QsI.
Import Qlu Qca.

Import QHM Qv7.
Import QEw QFx.
Import Qqi Qdy Qai QeD Qb3 Qav QbB Qak QdL.
Import QeS Qpk QuQ.
Import QGm QO8.

Import QFy QuN QsG QjU Qiy Qay QiJ QFL Qco QcM.
Import Qahj.
Import QagY.

Import QsT.
Import QFr QvL Qj8 Qd6.
Import Qqv Qjn Qg8 Qko QrS QaG Qa6 QwD Qii QdT.

Import QfC QPh QmR Qr6 Qdj QkH QaT QZ.

Import QI6.
Import Qau QqR.

Import Qr1 QmZ Qa1 MessageFields.

Import QcZ QaP Qs5.
Import Q1I QGT QpK QnL Qo6 QTn Qo9.
Import QacU Qpm Qev Qab QZq Qqa.
Import QGv Qur Qll Qk1.
Import QacV QaK.

Import QsS QMx Qsz QtT QMl QHN QcS QaD Qae.
Import Qqr Qab9 QSR QzS QdM Qei.
Import QCU QJB.
Import QIz QFE Qql QEx QpI.
Import QHR Qacv Q9w QxP Qee Qfd Qjy QfH QaF QaO.
Import Q2K QCT QrZ Qnw.
Import QqU QnN QbE.
Import Qnk.
Import Qa8 QGh QaN Qad Qdo.
Import QK1 QxI QkF QhB Qfr QiE Qij Qi0 Quz.
Import Qtd Ql3 Qip Qq8 Qqb QiZ Qam QIe.
Import QcW.
Import Qaca Q4h Qafg QMJ Qhl Qahl.
Import QCk QEy QqP QqV.
Import QmY QmM Qbt QiN Qax.

Import Quc.

Import QXE Qjw Qm1 Qp8 Q2t Qbp Q5Z QkK Qb7 Qjp.
Import QII Q7B Qtk Q87 Qo2 Qm8 QaZ.

Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi QY.
Import Qda QEL Qao.
Import QrH Qhb.
Import QQ QyZ QGI QbL.
Import Qc1.
Import QlX QcY.
Import Qxm Qsd.
Import QKF QjA.
Import QeW Qbc Qaa QbM QoA.
Import Qg1.
Import Qc5 QGK Qmj QiO QjL Qac QaB.

Import Qa4.
Import Qah Qbo Qnd QbG Qj4.
Import Q2D QmT Qbf QbO QaU.
Import Q91 QE8.

Import QbC.
Import Qyn.
Import QaeA.
Import QaeB.
Import QaeQ QOp.
Import Qjo Qafk.
Import QbD QiW.
Import QhV Qb5 Qmy Qc0 QjF Qff Qbz Qaq QaC Qaj.
Import QEP QhG.
Import QUV Qug QqX Qnu QwA.
Import QEv.
Import Qny.
Import QMv Qcm QpP.
Import QaW QIL ProtectedGlobal QTA QvT Q7M QZP QvS Qag Qdm QvA.


Import QabK QqJ QVE QPR QVF Qcs QaA QbS Qbs Qbg.
Import Qpe QSY QZz Q51.
Import QgK Qct Qcu.
Import Base.
Import QrD Qak2 QaaO Qaen Qaae Qbu QaL QaF QaO QgT QgF QdG QrL QJy.
Import QmM Qa5 Qbs.

Import QPR QSY QZz QOT QII.
Import Q8Z.

Import QaoW Qpe Qm8 Qnp QXd Q96 Q16 QVF.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU QZ QY.
Import QcF Qe7 Qfp Qgf QhE Qt1 QcO.
Import QcS Qe9 Qcr QaC QmU QmE QcE QeN.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import QjZ Qej QbH Qah Qqk.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.

Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qgo Qa3.
Import QDC.
Import QapX.
Import Qas.
Import words alignment.
Import panSem.
Import Qaw Qa3 Qb8 Qbd Qbi QaH Qam Qar QaJ Qad Qbe QaR Qae.
Import SourceSemantics Parameters.
Import QcB QcX Qaqe Qe8 QFD Qhr Qfk Qil Qe3 Qfg.

Import QJa Qb6 Qia Qcb QcM QhY QkX Qhe.
Import QOd.
Import Qb8.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl Qa2 QbI.
Import Qaw.
Import Qcn.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Ast HostMemory.
Import QanQ Qav Qap Qak QIl QbQ Qeu Qfx Qaa Qhr Qmw QG Qao.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qbt.
Import Qwo QIQ QI7 Qd1 Qcf Qbl Qca QaK.
Import QakG QbK QLB Qef.
Import QlK Qak5.
Import Qh3 QzD Qs3 Qah2 Qof QacO QeN.
Import Qpg.


Import Qat.

Import QaA QU QQ Qp6 Qab QJ Qac.
Import QjZ.
Import Qey Qgx QbH.
Import QbT Qbd QeM Qdq.
Import QbI Qfk Qb8.
Import Qhj.
Import QgW Qbe.

Import Qamh.
Import Qao6 QbE.

Import Qkq.
Import QGl.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import Qaz QO5 Qy9 Qsf.
Import QGg.

Import QLD.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q47 Q6f Qj3.
Import Qvj.
Import QN QT QaQ Qjd QIo Qqn Qa2 Qaw QaR Qa3 Qlp QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg5 Qht.
Import Qajz Qak7 Qaih QakH Qb0.
Import QLt Qake QDC QQB Qaav Q8c QaoC QqI Qapp QapL.
Import QIE Qgo QKZ Qto QMK Qg6.
Import Qbi Qbk QHY QSy QJn.
Import extra.
Import Qag Qcc QaM QaG QbP QaC QZ QfY QeZ Qdg QcD QaI.
Import Qbs Qch Qjc QbA Qf0 Qai QbN.
Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS.
Import QjE Qg4 Qib.
Import QcF Qfp QhO.
Import Qg3 Qe7 QeN.
Import Qkb.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK QjN.
Import Qkg Qkh.
Import QjS Qej Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import Qaj Qdl Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QwO Qbu Qb7 Qwq Qem QbU Qax QbV.
Import Qwl Qdd QdF Qbb Qap Qab QcI.
Import QdZ QamI QcT.
Import Qapn Qns Qnq QmV.
Import Qrv.
Import QrY QhY Qcb QapW Qhe.


Import QJa QFD.
Import QapY Qapq QNg Qye QSy QJn Qto QHY Qbi Qbk QKZ QMK.

Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import QFu QaH Qgo Qy9 Qsf Qg6.
Import QDC QhW QakI Qang.
Import QajZ Qajf Qacu Qj3.
Import QPi.
Import QN QT Qae Qad Qba Quy Qpi Qes Qao.
Import Qq5 Qw0 Qcy QbQ QaA QaN.
Import Qah QAl QU6 QTV Qek QdS.
Import Qqg.
Import Qaf QG Qav QQ Qaq8 Qbt.
Import QJ QaL QaB Qat Qac QU.
Import Qamw Qap1 QIu Qfx Qmw QGF QcZ.
Import option.

Import QaW ProtectedGlobal Qd2 QaS Qag QaO.
Import Qse Qara Q8Q.
Import Qae Qat QN QU.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau QeC.
Import Qda Qgb Qj5.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QeR QdQ.
Import QkU.
Import Ql4 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlY QlS Qld.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Import QlO Qmm QhJ.
Import QmI.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qbc Qiu Qkt.


Import Qe8 QgZ Qoi Qbh.
Import QbG.
Import QcB.
Import Qcx Qne Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qad Qrs QGp QhO Qgh QuT Qn0.
Import QmK Qap Qie QcH.
Import QBt QaN QbU Qjr Qcl.
Import QgV QdF.
Import Qfh Qc9 Qlx.
Import Qce QcK QhL Qfo.
Import QJQ QHR QWD.
Import QpZ Qw8 Qbk.
Import Qae QbP Qhv QII.
Import QdR.
Import QPt Qic QEH Qjg.

Import Qa1 QPY QSc QSv.
Import Qah Q2K QCT QapI QB3 Quq.
Import Qb3 Qai QG.
Import Qhl QGv.
Import QabK QVE Qaca QMJ QcZ QaP Quc.
Import Qmj QiO.
Import QamP QPR QVF Q27.
Import Qao QOp Qr6 QbO Qjo QAR Qaa Qc7.
Import QmY QmM Qb5 Qs5 Qdm QaU QaF QaO.
Import QdL.
Import QUo QiW QcY Qfr QpV Qc6 QDD QMO.
Import QkF QQm QED Ql3.
Import QwG QxI QiN.
Import QE1 QLm.
Import Quz Q4h QacV.
Import QrG QbM.
Import Q5q QVD QaQ QqI.
Import QWQ QMc.
Import Q9R QLu Qaz.
Import QMe Qxu Qdy.
Import QBS QyC.
Import Qro Qrn.
Import Qyx.
Import QLn.
Import QIS.
Import QamO QJe QQa.
Import Q5c QVh QUe Q0M Qa9 Qac.
Import QDk Qbu.
Import QagF QSY QZz.
Import QaoG Q16 Q96 QOT.
Import Q3Y Q2n Qnp.
Import Qy2 Qij Qq8 QqJ.
Import QgC QahU Qcg QKN.

Import Qrl Qahz.
Import QrP Q0L Qav Qak QcT QhN Qno.
Import QaiL Qbp QJv QaZ QmZ Qty Qah4 QahE.
Import QFx Qd8 Qel Qaiq.
Import QX3.
Import QEl QmR.
Import QsJ QahF Qt3 QE8.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahk QQv Qim Qjw.
Import Qaj QhS Qac8 QsY Qbf Qc5 Qec Qdj.
Import QLS Qat QBX QLc Qpo.
Import QaB.
Import QsH.
Import QaaP QO9 Qez.
Import QafE Qafn QJi Q5z QHx QeX.
Import QIH Qair Qagi Qah5 QaiM Qajh Qqr QlI QqU Qw3 Qlj QG6 Qql Qvv.
Import QzA QAa QajG QCm QyS.
Import QN QT QU Qhm Q4u QZ QY Qaq QQ QUU Qlc Qct QdM QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnk QnN Qdo Qnw Qff.
Import QgK Qa8 QbD.
Import QaiI QV8 QYv Q2J QJ Qaf Qab QdT QaI Qbz QhG Qc0.
Import QKv Qakp.
Import Qagj Qpy QKU.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qoo Qow QlN QoA QVl Q3T Q5j QDA Q1m QZ2 QoZ QC7 QZR QB9.
Import Q6h QoB QyO QgS Qb1.
Import Qabb.

Import Q5a.
Import QG QY Qeq Qc7 QoP Qco QaS Qaf Qaa QhT QbM QdL QaF QaO QbB Qca Qlu QBb Qac QaA Qau Qao.
Import Qk4 QaU Qd8 Qab Qmj Qbf QiO QaB QDJ Qag QbO QdU.
Import QDQ Qmt QDn Qok Qrk QpI Qcu.
Import Qkr.
Import QbX QaV Qck QbN Qb3.
Import Qtw.
Import Qay Qa0 QcU QKi Qc1 QeW QHI QbJ.
Import Qqo QKT Qf7 Qu9.
Import Qg1 Qe6 Qc5.
Import QqZ QAc QdK QeT Qdg QyL Qah Qcm.
Import QIm QxK QjA Qbs Qbg.
Import QtJ Qfb Qdk Qoa Qai.


Import Q86.
Import QMc Qabc Qak Qav Qc2.
Import Qabw Qwt.
Import QabG QabH.
Import Qadd Qacw QacT Qic QJp Qabx Qax Qk1.
Import Qadv Qrn.
Import QadL Qadw Qpy Qa4 Qbt Qan.
Import QVD Q6Q Qako.
Import Qbp Qj6 Qir Qhp QiR QdM QaW Qii ProtectedGlobal QbL.
Import QT QN QJ Qaq QZ QU QgU QhC Qm7 Qct Qeg QaK QQ.
Import QmR QXB Qabd Qaff Q7A QyS Qx9 Qm8 QgK.
Import QafY Qjv QhH Qe5 Qaio Qajg Qf3 QaZ Qt3 Qaj Qbz Qc0 QdT QhG QOp QhS Qpo QBX QEx QE8 QV8 QYv QIa QbE QkY.
Import QdR Qa9 Qh8.
Import QBS QlC QcP Qan2 Qaip QMd.
Import QEH QPt QAa Qjg QhI Qai3.
Import QsJ QEl QIH Qq8 QHR Ql3 Qip QGh QzS QiZ Qqb Qhl QiN Qij QcW.
Import Qbe QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Import Qni.
Import Qain Qam Qb8 QaQ QzA QWQ.
Import Qro.
Import list.
Import Qal9 Qm7 QaoR QaoS QaoT QLn.
Import Qjy QfH QMM Qdo Qbt.
Import QwG QeH Qhl QaQ QiN QcW Qij.
Import Qwk Qqb Qo6 QzS.
Import Qq8 QHR Ql3 Qip QGh.
Import Qlm Qng QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi.
Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qfn.

Import Qhz.
Import Qmy.

Import QhG.
Import QgP Qax QgO QgR QaM QfG.

Import QcY QP5 Qk1 QJj Qzn.
Import Qg8.
Import QaB.
Import QSV Qj8 QLO.

Import QUn QaN.
Import QT QN QU QY QSa Qat QK8 QIX QT1 QaC QaI Qkc Qaj QQ Qa6 Qaq QZ.
Import QHe QUO QTh QbL QbV Qca QQh QP6 Qd6 ProtectedGlobal QaW Qac.
Import QB6 QCN Qsz.
Import QQu QtT.
Import ffi.
Import QvA QrM.
Import QsY.
Import QB1 Qqz Qec QeP.
Import QpO.
Import QvS.
Import QvT.
Import QzN QBj Qob Qtz QiW.
Import QBd QAE QhV.
Import Qks.
Import Qdm QBL.
Import QDN Qvd.
Import QoA.



Import Qoe Qck Qx7 QmT.

Import QTU.
Import QB6 QCN QUx QK8 Qkc.
Import QVg.
Import QQu QUZ QRF.
Import QVu QTk QFH Qfu.
Import QadK QQj QtK.
Import QbV Qhn.
Import QaoF QUY QsS Qlp.

Import Qoq QFO.
Import QI2.
Import Q9Q Qadu.

Import QTl.
Import Qfw Qhq.


Import QkL Qdh.
Import QanR QJE QtT QMx.
Import QlX.
Import Qw8 Qwk.

Import QqI Qqn.


Import QnL Qqa.
Import Q95 Qfd QsN Qrw.
Import QpZ Qbk.
Import Qaj0 Qam2.
Import QYN.
Import QHj.
Import QqM Qgz QdG Qm5.
Import QfY Qfi Qkl Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.

Import QjP Qpu.
Import Qdw.
Import QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCd Qpz QcP.

Import QsL Qaf8 Qi2.
Import Qdt QSW QHN.
Import QTu QSF QaiB QaG.
Import Q3J Qsz.
Import QJo QIM QJu Qp4 QJA Qtl QFh.
Import Qfp QoY QHr.
Import QfW QJk Qra.
Import QJG QJw.
Import QKb QiX QB2 QJ4.
Import QHu QBo QCy QiT QKB QKg QJ5 QnZ QJN Qsk QuZ QAA Qh7.
Import QMG QMH Qvj QKS.
Import QMY Qeb.
Import QNb QM2.
Import QeN.
Import QlK QNV QMZ QNN Qjq.
Import Q4t Qe7 QOq.
Import QQS.
Import Q7d.
Import Q7v Q6M.
Import Qg2 QdS.
Import Q3Y Q2n.
Import QanN Qaog QanO QKR QalM.
Import QX3 Qan1.
Import QqU QhB QQZ.
Import Qarj Qaqh Q0L Qno Qapm Qjw.

Import Q5q Qaqy.
Import QVD QlI Qqr Q3W QfH QMM QE8.
Import QsJ Qwt QcW QEl.
Import QpH QrP QhN QcJ Qkf.
Import QG6 Qw3 QNH Qel Qd8 QdU Qlj Qaqg Qii Qpy.
Import Qalk.
Import QIH QHR Ql3 QGh QzS QiZ.
Import QLh Qhu QQl QarJ.
Import Qaml.
Import QMB.


Import QnT.
Import QGQ.
Import QUl Qri QamY Qaqb QYf Qfb Qdk.
Import Qane QeA.
Import QiU QFC QLO Qo9 QpK Qarc Qff.
Import QN3 QOb QiJ.

Import Qmz Qwa Qcm Qco QeW.
Import QnN QE5.
Import QGR QqV QGm Qnw Qdy Qwv Qd6 QeD QgC QgG QgN QdM QKw.
Import Qlu Qjy Qa4 QpP QEs.
Import QsT QrK QeX QbC.
Import QoS QuN QFy Qarm QZq Qip Qo6 Q1I QIe Qqb Qu0 Qj8 QhK QahV.
Import Qpm Qev QK1.
Import Qq8 QiN Qdo QeS.
Import Qpk Qqi QxI.
Import QMJ Qhl Quc.
Import QSO.
Import Qyy QGl QaY Qfq QeB QfV QfN.
Import Qdx Qce Qea Qeo Qch QcL QbA Qbh.
Import Qc8 QaN QcK Qcl Qbv QbY Qbb Qbr Qfa.
Import Qbm QeG Qao Qa1 Qag QbJ.
Import QaV Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5.
Import QbR Qab QcH QdF Qdl QcF.
Import Qbc Qcr Qdi QdP Qb9 QdA QdZ Qdd.
Import QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO.
Import QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv.
Import QfA Qd5 QeV Qgd Qge QaP Qf8 Qgg Qcg Qgn Qgl.
Import Qgm Qfs Qek Qgp Qgi Qc2 QfX QcT Qgq Qgj QfP.
Import QfI QfJ Qb7 Qdz Qgs Qb4 Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qb2 Qgr.
Import Qc4 QcV QdN QeI Qet Qcd Qd3 QdC.
Import Qe2 Qbj Qcq QcO QaX Qey Qgx QbH QbT.
Import Qbd QeM Qdq QbI Qfk Qb8 Qhj Qil Qe8 Qcx QcB.
Import Qe3 Qfg Qcb Qb6 Qia Qfy Qx5 Qou Qhw QM3 QER.
Import Qul Qa7 QGg Qr2 QvR QsV QfB Qcn QIY QUL.
Import QTa Qe0 QNA QhF QVn QV9 QqE QOE QTD.
Import QVo Qqf QO5 QO6 Qy9.
Import QMK QKZ QWO QVp QWZ QXa QXC.
Import Qqj Qg0 QhG Qc0 QbD Qq2 QuC Qkd.
Import Qhf QaZ Qo2 Qrr QmZ.
Import QrD Qll Qqe Qr1 Qcc QuJ Qk1 Qbs QeC Qcv Qem QlT.
Import Qth Qu7 Qvu QvH QdT Qft Qg8 Qjn QbL QbS.
Import Qu8 Qtm QtZ Qw5 Qwc Qvr QaW Qqv.
Import Qko Qbg Qvl Qv6 Qi6 QvZ Qyo.
Import Qt2 Qy4 Qhb Qzx QfC QmQ Qzp QrT.
Import Qur Qqp Qzq QmY.

Import QYt Qak6.
Import QuI Qami Qaly Qal6 QaeE.


Import QadX Q2f.

Import Qrd Qbt.
Import QbG Q7f Q4R Qxc Q2X Qbo.
Import Qxn Q9u Qbp QmM.
Import Q8x.

Import QRT QEC.
Import Qf1 Q2Y Qba.
Import Q7g Qacq.
Import QWM QJl Qadq.
Import QanZ.
Import Qkj QanP QamK.

Import Qapr QTN.

Import QPi.
Import QaS QaO QaF Qc5 QaU Qbf.
Import Qok QbB QbM QaqA Qkr.
Import QaqC.
Import Q27 Qaqi Qaf.
Import QaqR QaqS Qaga Qwx Qjo.
Import Qarn Qaro QaqB Qp7.
Import QarL QarM.
Import Qarp QGX QahA Qan3.
Import QarN.
Import Qpb Q65 Qav Qc6 QjF.
Import QkF QarO.
Import Qaqj.

Import Qass.
Import Qas1 Qmj QdL QiO.
Import Qas2.

Import QEz Qanj Qank.
Import QT QU QaT Qat QgR Qau Qbn Qda Qdj Qcs QbO.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import QFZ Qi3.
Import Qzn QqD.
Import QQ.

Import QcX.
Import QnS Qih QOI.
Import Qee.
Import Qa3 QY Qh3 QDC Qgo Qa2 Qac Qbw Qad Qbe QaR.
Import Qai4 QHY QsX QbP Qeu.
Import Qafm Qcu.
Import QhS Qpo QBX.

Import Qak QG QmR QNX Qe6 Qar4 Qbz.
Import Qa6 Qap Qai QbN Qax.
Import QapH.
Import Qak9 Qmc Qani QqJ Qnp.
Import Qb3 Qx9 Qm8 QJ1.
Import QB4 QT3.
Import QUd Qae.
Import QNF.
Import QmG QXB QgU QhT QDQ QDn Qeg.
Import QarK QI0 QJV QjJ Qar2 Qmt Qrk.
Import QpV.
Import Qij QGJ.
Import Qup Qj3 QJn Qqc.
Import QI7 Qd1 Qar Qam QaK.
Import Qbx QaA Qfx QhI QaD Qaj.
Import QaqL QOD.
Import Q1G Qaqv Qal5.
Import Q3o.
Import QLD QLt Qg6.
Import Qaz Qja Q14 QamZ Qsf QhW Qar1.
Import Qamj.
Import Qpw.
Import QIE Qaoh.
Import QKN QiE QgK Qct Qi0 Qnk.

Import Qrg.
Import Qaw Qbl.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import QbK Qf7 QazQ QbE.
Import QaHP QaQ Qrh Qwp QoG Q4V QaJ.
Import QqZ Qw6 Qv0 QzG Qate.
Import QzX QaBb QiL QaE QayY Qawi Qtc.
Import Qay Qd2.
Import QNM Qm1 Qp8.
Import QJ QaL Qbu QN Qan.
Import QoU QFs Qca.
Import QRP QaM5.
Import QeL Qaa Qaq.
Import QfE.
Import Qvm QaqT QDi Qala Qk6 QBZ QpB QkA QcZ.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma htab_set_frame_keys {F}(x z:state 64 F) r:panSem.code x=guest_table ->evaluate(function_body guestFn_htab_set,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(full_globals_sound k _(preserves_key_sound k 7)(function_body guestFn_htab_set)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.

 
Theorem warm_address_light {F}(s t o:state 64 F) ev rec r hp addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n heap_limit<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps) Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(arbitrary_key_set_high en fin hp r addr(n2w 1)rv(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(htab_set_frame_keys en fin _(proj1 Men)SetCall)as G.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(high_keys_banks o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf & Pf).
exact(qbb_frame o fin t ev rec FrT(conj Bf Pf)).
Qed.


 
Theorem get_account_light input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(get_account_high_k input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia) ltac:(lia) U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(high_keys_banks o en z ev rec Fe Gap Gk High Bs Ps).
Qed.

Lemma warm_address_no_evm {F}(s t:state 64 F) ex:
panSem.code s=guest_table ->evaluate(function_body guestFn_warm_address,s)=(Some(Exception(strlit "EvmErr")ex),t) ->False.
Proof.
intros C Run.
assert(Ck:evm_error_free(evm_safe_callee 16)(function_body guestFn_warm_address)=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)_ Ck s t ex C Run).
Qed.

 
Definition warm_seeds {F}(rec:word 64)(x:state 64 F):=exists ev r hp addr,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\gas_cell x ev 168=Word(table_address r) /\
truncate_row x hp r /\heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\has_word x(strlit "addr")addr /\w2n heap_limit<=w2n rec.

 
Lemma warm_inv_light {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
preserves_invocation root start(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' & r0 & hp & addr & Ev' & S168 & Row & Hp & Lim & Addr & HL).
pose proof Ix as((Sx & _) & _).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as <-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_light(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


 




 
Definition ga_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\account_key_phase true en tx key /\has_word en(strlit "addr")key.

 
Lemma get_account_inv_light input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
mapped start' ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(function_body guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z /\
ga_rt(set_locals ls(dec_clock x))) ->
preserves_invocation root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(get_account_light input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


 
Lemma call_site_child {F}(x:state 64 F) site f args p ls rt:
calls_here site f args ->QJ.entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter.
Qed.

 
Lemma cut_invocation_anchor {F}(a u e x z:state 64 F) mark body site f args p ls rt r lower:
reached frame_dispatch_call a body e ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
reached(before_mark mark body)e site x ->calls_here site f args ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
lower<=clock z /\reached frame_dispatch_call a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
assert(Rp:reached frame_dispatch_call a p(set_locals ls(dec_clock x)))
by exact(reached_child _ _ _ _ _ _ R'(call_site_child x site' f args p ls rt H' Enter)).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End QxC.

Module Qcxv.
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
Import QaEs QpX QmN QEU QaCK Qa62 Qaj1 QaJO Qas QT QU Qba QcP QsP QpF Qlb QaE QQ Qa7 Qac QN Qa9 Qaz Qbv Qzm Qau.
Import QbG0 QSy Qto Qr9 Qvq Qati.
Import QaPK QkG QQV QaCL.
Import QaKz QaQJ Qaq Qcu QxC Qab Q6g Qae QJ Qan.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_read_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
(forall ev rec,frame_record ev ->startup_stack c ev rec ->startup_stack mid ev rec) /\
has_word mid(strlit "addr")addr /\account_block_key mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Bound:w2n(block_key_address bs)+52<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Site))as Mx.
destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & b2 & ls2 & rt2 & rv & y & A & D & E & _ & ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_ =>
assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2) end.
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Mark))). }
pose proof(get_storage_rows c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order (N.le_refl _) (N.le_refl _) Site (conj eq_refl eq_refl)(or_introl eq_refl) Enter)as Ready.
refine(startup_stack_above c (set_locals (locals x1) y) ev rec scratchStart Fr (proj1 Fr) _ _ Stack).
+ intros key I.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter QsP.hset_lookup)as ->.
exact(eq_trans(htab_set_frame_keys (set_locals ls2(dec_clock x1)) y _ (proj1 Mx) E key I)
(f_equal (fun gs=>FLOOKUP gs key) G1)).
+ intros a High;exact(eq_trans(selected_mark_high x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
exact(transaction_storage_block_key x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(account_block_key_frame_k z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qcxv.

Module Qa63.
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
Import QaA Qaj1 QT QU Qba QaL Qat QRI QJ Qac Qbx QN Qer Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit := (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load (Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup := (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup")
[panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss := (Seq record_call after_storage_mark).

Lemma skip_missed_lookup {F} root (start s t:state 64 F) tail val:
reached root start (Seq hit tail) s ->evaluate(Seq hit tail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s (Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.

Theorem storage_read_split {F} root (start s t:state 64 F) addr val:
reached root start read_storage_suffix s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(read_storage_suffix,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(storage_lookup_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(skip_missed_lookup root start after last (Seq lookup(Seq hit miss)) val Post Tail)as[Same|(Visit0 & More)].
{ left;exact(eq_trans Same Frame). }
destruct(returning_sequence lookup _ _ _ _ eq_refl More)as(step & Call & Next).
assert(Visit1:reached root start (Seq hit miss) step)by(eapply reached_child;[exact Visit0|apply seq_right_run;exact Call]).
assert(C0:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Data:state_frame step=state_frame s /\has_word step(strlit "addr")addr).
{ destruct(assignment_call _ _ _ _ _ Call)as(vv & pc & ll & sh & v2 & u & _ & Lk & R & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C0 D Lk)as ->.
split;[exact(eq_trans(storage_lookup_return_frame (set_locals ll(dec_clock after)) u v2 C0 R) Frame)|apply bind_other;[discriminate|exact K]]. }
destruct Data as(Frame2 & K2).
destruct(skip_missed_lookup root start step last miss val Visit1 Next)as[Same|(SeqVisit & Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Call);exact C0).
destruct(returning_sequence record_call _ _ _ _ eq_refl Miss)as(before & Mark & End).
assert(Visit:reached root start after_storage_mark before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call step before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:QJ.entry_call step (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K2|auto]]]]].
Qed.
End Qa63.

Module Qdhd.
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
Import QpX QmN QEU QbmA Qaj1 Qcxv Qa63 Qas QT QU QpF QaE QQ Qa7 Qto Qab QRI QfE QJ Qac QN Qa9 Qaz Qbv.
Import QSy.
Import QaPK QkG QQV QaCL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_read_joint {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->
(forall before last,reached read_storage_body c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->G last /\R last) ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->G t /\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & _ & A & Km & Cm & Gm & Rm).
apply(Move last t Close).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Move mid last Frame(conj Gm Rm)).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(Move done_ last Exit).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read).
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End Qdhd.

Module QbVU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Theorem registered_storage_outer_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 32=Word aw ->indexed_row_key s aw addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 32=Word aw)by(change(gas_cell(state_frame en)tx 32=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 32 20 24 8).
assert(InSpec:List.In spec tx_rows)by(right;right;right;left;reflexivity).
pose proof(registered_indexed_block_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(registered_scan_packet_view en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime & Cat).
destruct(bound_block_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_ & Words).
split;[exact(registered_scan_tables_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End QbVU.

Module Qbat.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import QbVU QRI.
Import Qrt QbB8 QbB7 Qep Q1p.
Theorem full_registered_storage_getter {F}(s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer rv (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
let post:=fun u v=>(tables v /\index_message_separation v msg) /\index_scan_observations u v tx wanted in
mapped s ->tables s ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 32=Word outer ->indexed_row_key s outer addr ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
(forall u v,reached(function_body guestFn_get_pre_tx_storage)s after_storage_mark u ->has_word u(strlit "addr")addr ->
tables u ->index_message_separation u msg ->evaluate(after_storage_mark,u)=(Some(panSem.Return rv),v) ->post u v) ->
evaluate(function_body guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->post s t.
Proof.
intros owns tables post M I Sep A Slot Row Wc Suffix Run.
assert(Frame:forall u v,state_frame v=state_frame u ->tables u ->tables v).
{ intros u v E;apply registered_scan_tables_frame;exact E. }
destruct(storage_lookup_frame_reached_read _ s s t addr rv (reached_root _ _) (proj1 M) A Run)
as[E|(en & fin & before & last & v & Site & Entry & Key & Mark & Back & Local & Reach & Tail & Exit)].
- exact(conj(conj(Frame s t E I)(index_separation_same_frame s t msg E Sep))(scan_observations_same_frame s t tx wanted E)).
- assert(Me:mapped en)by(change(mapped(state_frame en));now rewrite Entry).
pose proof(Frame s en Entry I)as Ie.
assert(Se:gas_cell en tx 32=Word outer)by(change(gas_cell(state_frame en)tx 32=Word outer);now rewrite Entry).
assert(Re:indexed_row_key en outer addr)by(change(indexed_row_key(state_frame en)outer addr);now rewrite Entry).
pose proof(proj1(registered_storage_outer_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer v Me Ie Key Se Re Mark))as Tf.
pose proof(registered_read_mark_separation en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie(index_separation_same_frame s en msg Entry Sep)Key Mark)as Sf.
destruct(registered_read_mark_fields en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie Key Mark)as(Fields & Words).
assert(Obs:index_scan_observations en fin tx wanted).
{ split;[exact Fields|intros a W;destruct(Wc a W)as(b & len & O & Cell);exact(Words b len a O Cell)]. }
destruct(Suffix before last Reach Local(Frame fin before Back Tf)(index_separation_same_frame fin before msg Back Sf)Tail)as((Tl & Sl) & Ol).
split;[exact(conj(Frame last t Exit Tl)(index_separation_same_frame last t msg Exit Sl))|].
eapply scan_observations_trans;[exact(scan_observations_same_frame s en tx wanted Entry)|].
eapply scan_observations_trans;[exact Obs|].
eapply scan_observations_trans;[exact(scan_observations_same_frame fin before tx wanted Back)|].
eapply scan_observations_trans;[exact Ol|exact(scan_observations_same_frame last t tx wanted Exit)].
Qed.
End Qbat.

Module QbdL.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute; reflexivity. Qed.
End QbdL.

Module QaNg.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import Qbr2 QbVh Qde QamL QaNe Qdn.
Theorem cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->witness_cache_after_workspaces start ws ->
witness_storage_cache s hp ws item ->apart_from X item ->
lower<=clock(snd(evaluate(after_storage_mark,s))) ->storage_cache_sites s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(initialized_decoder_cache_sites start s X lower M (declaration_base _ _ _ D) U Pair Root Cut(path_mapped _ _ _ _ M Root) _).
intros cache Path.
destruct(storage_cache_entries input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h & P & C).
exists ws,(table_address item);split;[pose proof(proj1 Work);change(w2n sponge_frontier)with 2701132496 in *;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QaNg.

Module Qb2k.
Import Qar Qcb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QkG QpX Q0z Qaj1 Qdhd QaEo Qas QT QU Qap QpF QaE QjM QQ Qa7 Qto Qab Qai QRI QJ Qde Qaa QN QG Qaz QaNg Qbv QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(storage_read_joint head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_joint input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib) _ _ Read End).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qb2k.

Module Qcks.
Import Qcb QcJ Qar QaEo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QQV QkG QpX QmN QbyM Qbo5 QEU Q0z Qb2k Qkj Qas QY QT Qap QpF Qaq QaE Qeg QQ Qa7 Qto QSy Qab Qai Qan QJ Qde Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem beacon_sload_get input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.
End Qcks.

Module Qa1T.
Import Qaw Qbl QbT.
Import Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qhp QdU Qbp Qa4t QJf QVw QEU Qan4 Qbo4 QaEp QaRG QaLe QY QT QaW Qvo QpF QZ QbL Qaq QKN QaK Qlb QaE Qa4 Qls QQ Qa7 QO9 QeJ Qab QeL Qg9 Qcu QJ Qag Qmf QaLV Qaa QN Qqy Qa9 QG Qw3 Qaz Qbv Qad Qae.
Import QaOZ QbhA QaCb Qby Qlj Qbd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma transient_stack {F}(s t:state 64 F)ev rec:
frame_record ev ->startup_stack s ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->startup_stack t ev rec.
Proof.
intros (Lo & Roof & _) (V & C & B & Stack) Gk Mem.
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold active_child;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.

Definition tstore_word bs pl rows n bo arr tx log builder fence first (kb:word 64) a:Prop:=
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) /\
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) /\
~(w2n log<=w2n a<w2n log+journal_bytes) /\
exists b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len /\contained_word b len a.

Lemma tstore_record_word bs pl rows n bo arr tx log builder fence first kb a:
w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n fence ->
contained_word tx 72 a \/contained_word fence (w2n first-w2n fence) a ->
tstore_word bs pl rows n bo arr tx log builder fence first kb a.
Proof.
intros Low B Hi Order Room W.
assert(Bound:w2n tx<=w2n a)by(unfold contained_word in W;lia).
split;[right;lia|split;[right;lia|split;[lia|]]].
destruct W as[T|F].
- exists tx,72;split;[left;right;split;reflexivity|exact T].
- exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|exact F].
Qed.

Example stack_storage_key:forallb(preserves_key (builder_index_name true) 7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem tstore_rows {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r:
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
startup_stack h ev rec ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
Q t /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\startup_stack t ev rec.
Proof.
intros Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(beacon_pair_then h x y bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(startup_stack_data x y ev rec E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj (beacon_pair_frame h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj (fun _ _=>eq_refl) Live))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(beacon_key_buffer x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Pair RM ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_introl Kgap) _ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qqy.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qg9.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ exact(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_then x en z bs pl rows n bo arr tx log builder msg fence first (beacon_pair_frame x en bs pl rows n bo arr tx log builder msg fence first eq_refl) PairEn)).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qa1T.

Module Qckt.
Import Qcb QcJ QaEo Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import panLang.
Import Qhp QdU Qbp QkG QaEs QJf QNK QQn QVw QaOZ QpX QaZl Qa61 Qcks QaFI QbyM QEU Q0z Qan4 Qa1T Qkj Qas QY QT QaW QiE Qap QpF Qaq QaE Qa4 Qeg QQ QcZ Qa7 QO9 QeJ Qto Qab Qai QeL QJ Qde Qag QaLV Qaa QN Qa9 QG Qw3 Qaz Qbv Qad QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem beacon_sload_joint input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\R t /\bank_words h t ev rec /\metered_stack h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=fun y=>G y /\R y).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Gx & Rx).
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2 Post)(conj Bank Meter))). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj Gh Rh) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (Gx & Rx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
split.
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx (arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Dom Byte (conj Gx Rx)).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _).
exact(conj Gz Rz).
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(beacon_sload_get input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & _).
exact(conj Gz Rz).
Qed.
End Qckt.

Module QbyN.
Import QaEo Qar QjM.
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

Import extra.
Import QaRJ QQV QkG QQn QpX QAq QmN Qazx QaII Qckt QbyM QEU Q0z QaTH QaTG QaSO QaTF Qas QY QT Qah QL1 Qij QMI Qazh QaxQ Qap QpF QaU Qaq Qts QaE Q7R Qeg QQ Qto QSy Qab Qai Qcu Qaf QcC QJ QaY Qde Qag Qaa Q0I QN Qa9 QG Qaz Qbv QdJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
End QbyN.

Module Qcku.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QY QT QU Qa2M QaWk Qap QZ Qak Qbb Qbr Qbc QQ Qfl QJ QeG QaN QN Qbrn Qbha QbKh Qbl6 Qbox Qboy Qkf QG Qao Qau Qax Qa6P.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Lemma setup_world_above_floor {F}(s u:state 64 F)high:
mapped s ->guest_arenas s ->allocated_through high(globals s) ->reached code_database_tail s initialized_attempt_tail u ->
exists ws,FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\high<=w2n ws.
Proof.
intros M A Floor Path;rewrite state_setup_shape in Path.
destruct(setup_suffix (panLang.Call(Some(None,None))(strlit "state_init")state_setup_args) after_state_setup s initialized_attempt_tail u eq_refl (proj1 M) eq_refl Path eq_refl)as(z & Init & Rest).
pose proof(setup_tail_state z u (proj1(mapped_preserved _ _ _ _ Init M))Rest)as <-.
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(state_init_witness_cache_at_frontier (set_locals ls(dec_clock s))mid val M A Call)
as(hp & ws & bs & item & _ & _ & _ & _ & _ & In & Cache).
destruct Floor as(ptr & H & Low & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ws))in In.
rewrite In in H;injection H as <-.
exists ws;exact(conj(proj1 Cache)Low).
Qed.

Theorem initialized_payload_world input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists pl ws,has_word u(strlit "pl")pl /\FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\w2n pl+136<=w2n ws.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_withdrawal_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_world_above_floor z u _ Mz Az Fz Rz)as(ws & Wstate & Wfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
exists pl,ws;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[exact Wstate|lia].
Qed.
End Qcku.

Module QaPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfs Qiq Qcku Qah QU Qap Qak QaVn QeK QaDb Qb9H Qbyu QbVk Qa0 Qbq QQ Qab Qai Qc9 Qaf QaON QJ Qboz QN QbVj QG Qek Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import extra.

Definition payload_world {F}(s:state 64 F)(pl:word 64):=
exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ w2n pl+136<=w2n ws.

Lemma header_payload_world input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
payload_world h pl.
Proof.
intros D start Root S Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & At & Path).
destruct(setup_transaction_spans_before_block input ctxt s0 k st D At)as(i & payload & bs & Si & O & P & B & Fl & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data st h payload arr n (path_code _ _ C _ _ At) P Arr Count ltac:(lia) Path)as(_ & Mem & G & _ & _ & Loc).
unfold has_word in S,Si;rewrite Loc,Si in S;injection S as <-;rewrite Mem,O in Obj;injection Obj as <-.
destruct(initialized_payload_world input ctxt s0 k st D At)as(p & ws & Hp & W & End).
unfold has_word in P,Hp;rewrite P in Hp;injection Hp as <-.
exists ws;rewrite G;auto.
Qed.

Theorem returned_payload_world input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start header_binding h ->
QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\has_word h(strlit "si")si /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory fin si=Word pl /\payload_world fin pl.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(At:reached QG.entry_call start payload_header_body en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(initialized_header_transaction_spans input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values & Rows & Gap & Fit & PlOrder & Front & SiOrder & After).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs & Args & Lookup & _);rewrite A in Args;injection Args as <-.
assert(Param:has_word en(strlit "si")si)by(exact(ProofBatch0075.QbVk.header_parameter h _ _ _ _ _ _ si (proj1(path_mapped _ _ _ _ M To)) Fn Lookup)).
destruct(header_transaction_spans_before_block input ctxt s0 k h si pl D To Si Obj)as(bs & Block & Bfloor & FitB & row & cnt & Arow & Lcnt & Small & _ & Ext & _).
rewrite Arr in Arow;injection Arow as <-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(run_keeps_key _ _ (proj1 Qek.block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Obj Other) Front ltac:(lia) SiOrder Prior Saved Run Time)).
- destruct(header_payload_world input ctxt s0 k h si pl D To Si Obj)as(ws & W & End).
exists ws;rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run).
exact(conj W End).
Qed.

Theorem hash_payload_world input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start block_hash_allocation site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\has_word site(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory site si=Word pl /\payload_world site pl.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route (proj1 M) Root)as(h & To & q & b & [= <-] & Bind & q2 & u & [= <-] & Sk & _ & <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as <-.
destruct(installed_binding_edge [seq_second] header_buffer_mark _ _ _ _ _ block_hash_allocation h b header_hash_binding_route (proj1(path_mapped _ _ _ _ M To)) Bind)
as(pc & ls & rt & rv & fin & Act & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
destruct Act as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M To)) Fn Look)as ->.
destruct(returned_payload_world input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To (ex_intro _ vs (conj Args(conj Look Tick))) Run)as(si & pl & hdr & Block & Si & En & Front & Gap & Obj & World).
exists si,pl,hdr;split;[exact Block|].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj World)))].
Qed.
End QaPL.

Module Q8E.
Import QaJN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import extra.
Import HostMemory.
Import Qk6 Qaw Qiq QcA QkG QAq QbyF QbyN Q0z Qik Qas QY QT Qah QL1 Qazh QaxQ Qq6 QpF QaU QaK QoG QaE Qja Q7R QpV Qdh QGJ QQ QjV Qaf QcC QJ Qde Q0I Qbi QaH QN Qam Qar QG Qdn.
Import QaPL.
Open Scope N_scope.

Definition cache_locations (pl bs msg:word 64) item :=
forall c k,instance_segments item c k -> (w2n pl+64<=w2n c /\ w2n c+k<=w2n bs) \/ w2n msg+176<=w2n c.

Definition cache_crossing {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item :=
exists prior L r b len c k,
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
registered_storage_table prior(table_address r) /\lo<=w2n(table_address r) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
List.In r L /\instance_segments r b len /\instance_segments item c k /\
w2n msg+176<=w2n c /\lo<w2n c+k /\~segment_apart b len c k.

Lemma sload_registered_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item :
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+72<=w2n fence -> cache_locations pl bs msg item ->
~cache_crossing s bs pl rows n bo arr tx log buf address msg fence first lo item ->
exists L, floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
storage_cache_gap bs pl bo tx log msg fence L item.
Proof.
intros Live PL BL LT LB BF Loc No.
destruct(registered_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Live)as(L & Rows & Registered).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _).
exists L;split;[exact Rows|].
intros b len c k Own Seg. pose proof(Loc c k Seg)as Where.
destruct Own as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & S)]]]]]]];try solve[unfold segment_apart;lia].
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))as((Base & Width & Wide & Rep) & Away).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S)as(Min & Positive & End).
assert(Early:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early S). unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Where as[EarlyCache|Late];[unfold segment_apart;lia|].
destruct(Registered r I)as(Low & prior & Prev & Reg).
assert(H:w2n(table_address r)<=w2n b).
{ destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & ((Rn & Ro & _) & Rk & _) & _).
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
destruct(classic(segment_apart b len c k))as[Yes|Bad];[exact Yes|].
exfalso;apply No;exists prior,L,r,b,len,c,k.
refine(conj Prev(conj Reg(conj Low(conj Rows(conj I(conj S(conj Seg(conj Late(conj _ Bad))))))))).
unfold segment_apart in Bad;lia.
Qed.

Lemma cache_prefix_initial {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->
witness_cache_after_workspaces start ws ->
(forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall kb,FLOOKUP(globals s)evm_key_name=Some(ValWord kb) -> cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys (hp & old & fresh & warm & Layout) kb At.
specialize(Keys kb At).
pose proof Layout as(H & A & Cap & BT & TF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
assert(Span:forall b len,cache_regions ws item b len ->w2n ws<=w2n b /\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> & _)|S];[lia|].
pose proof Cache as(_ & _ & _ & Gap & Ready).
pose proof(instance_segment_after_header s bs item Ready b len S);lia.
- exact(proj2(proj2(cache_regions_fit s bs ws item Low Cache b len Seg))). }
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(cache_regions_frame s s bs hp ws item Cache ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- split.
+ intros b len S;destruct(Span b len S);pose proof(block_key_above_record bs ltac:(lia));left;lia.
+ split.
* intros b len S;destruct(Span b len S);right;lia.
* exists hp,old,fresh,warm;split.
{ exact(runtime_lookup_layout_frame s s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A (conj(N.le_refl _)Cap) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base & Width & Stride & Rep) & Away).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride c k T)as(B & Min & End).
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.


Lemma initial_cache_locations {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo ws item :
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->
cache_locations pl bs msg item /\~cache_crossing s bs pl rows n bo arr tx log buf address msg fence first lo item.
Proof.
intros Cache Low PW BM.
assert(R:forall b len,instance_segments item b len -> w2n pl+64<=w2n b /\w2n b+len<=w2n bs).
{ intros b len Seg.
pose proof(cache_regions_fit s bs ws item Low Cache b len(or_intror Seg))as(_ & _ & End).
pose proof Cache as(_ & _ & _ & Gap & Ready).
pose proof(instance_segment_after_header s bs item Ready b len Seg);lia. }
split;[intros b len S;left;exact(R b len S)|].
intros(_ & _ & _ & _ & _ & c & k & _ & _ & _ & _ & _ & _ & Seg & Late & _).
specialize(R c k Seg);lia.
Qed.







Local Opaque evaluate guest_table guestAst.
End Q8E.

Module QbhH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qatd QaNQ QbFL QarZ Qln Qawe QaN Qad QZ.

Import QamJ QaG Qs4 QaFs.
Open Scope N_scope.


 
Definition forest_graph {F}(s:state 64 F) ws bs lo hi bound kinds live child :=
memory s(ws+n2w 24)%w=panSem.Word child /\
N.max(w2n ws+40)(w2n bound)<=w2n (bs:word 64) /\
witness_forest s bound lo hi kinds live /\
witness_range_separated 0 (w2n ws+40)kinds live /\
live_child live child /\hi<=w2n ws.




Definition forest_cells (ws:word 64) lo hi kinds live : footprint :=
fun a=>a=(ws+n2w 24)%w \/cells(trie_graph_assertion kinds live)a \/cells(witness_value_slices lo hi kinds live)a.

Lemma forest_graph_frame {F}(s t:state 64 F) ws bs lo hi bound kinds live child:
forest_graph s ws bs lo hi bound kinds live child ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
allocated_through(w2n bs)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->
(forall a,forest_cells ws lo hi kinds live a ->memory t a=memory s a) ->
block_witness_forest t ws bs lo hi.
Proof.
intros(Root & Fit & (Blocks & Graph & Values) & Sep & In & End) B Alloc W Keep.
refine(protect_block_witness_forest t ws bs bound kinds live child lo hi B Alloc W _ Fit _ Sep In End).
- rewrite Keep;[exact Root|now left].
- split;[exact Blocks|split].
+ apply(holds_local _ (memory s) (memory t));[intros a C;apply Keep;right;left;exact C|exact Graph].
+ apply(holds_local _ (memory s) (memory t));[intros a C;apply Keep;right;right;exact C|exact Values].
Qed.

Import QeB QpJ QkM.
Lemma forest_cell_span {F}(s:state 64 F) ws bs lo hi bound kinds live child a:
forest_graph s ws bs lo hi bound kinds live child ->
forest_cells ws lo hi kinds live a ->
w2n a=w2n ws+24 \/ (w2n ws+40<=w2n a /\w2n a+8<=w2n bound).
Proof.
intros(_ & Fit & ((Layout & _) & _) & Sep & _) Cell.
pose proof(w2n_lt bs)as Max.
assert(Lower:forall node,live node ->w2n ws+40<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[trie_block_bytes]in Bad;lia. }
destruct Cell as[->|Fields];[left;apply frame_slot_offset;lia|right].
destruct Fields as[(node & In & [->|Edge])|(node & off & In & At & Either)].
- specialize(Layout node In);specialize(Lower node In);destruct(kinds node);cbn[trie_block_bytes]in Layout;lia.
- specialize(Layout node In);specialize(Lower node In).
destruct(kinds node);cbn[trie_block_bytes]in Layout;try contradiction.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ destruct Edge as(i & Small & ->);unfold slot_address;rewrite frame_slot_offset by lia;lia.
- specialize(Layout node In);specialize(Lower node In).
assert(B:off+16<=trie_block_bytes(kinds node)).
{ destruct(kinds node);cbn[trie_value_offset]in At;try discriminate At;
injection At as <-;cbn[trie_block_bytes];lia. }
destruct Either as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End QbhH.

Module Qdhe.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7 Qoc QiS.
Import QY QaD.
Import QaJ QaFq Qbw Qao Qt7 Qah Qi3 QbU QaA.
Definition world_cache_row:record_table:={|record_offset:=32;record_key_size:=32;record_stride:=32;record_half:=32|}.
Definition allocate_block := Seq(allocate_global_bytes(strlit "bs")80)block_state_fields.
Definition install_world_cache:=DecCall(strlit "t")One(strlit "htab_new")(constructor_operands 32 32)
(Seq(install_field(strlit "ws")world_cache_row) allocate_block).
Example world_cache_initializer:world_state_fields=Seq(Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))install_world_cache.
Proof. reflexivity. Qed.

Theorem returned_world_cache {F}(s t:state 64 F) ws tab ret:
mapped s ->heap_ptr_at s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(install_world_cache,s)=(Some(panSem.Return ret),t) ->
exists block final base,mapped block /\stored_record_table block ws tab base world_cache_row /\
heap_ptr_at block base /\aligned 3 base /\w2n base<=w2n heap_limit /\
evaluate(allocate_block,block)=(Some(panSem.Return ret),final) /\state_frame t=state_frame final.
Proof.
intros M H Al Low Hi Ws Old Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & Args & Look & New & Body & ->).
cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(returned_record_constructor entry mid tab 32 32 32 v M H Low Hi Al ltac:(vm_compute;reflexivity) eq_refl eq_refl New)as(-> & base & Created).
lazymatch type of Body with evaluate(_,?en)=_=>set(st:=en)in * end.
destruct(returning_sequence (install_field(strlit "ws")world_cache_row) allocate_block st last ret eq_refl Body)as(block & Store & Rest).
assert(Name:FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws));rewrite(run_keeps_key _ _ world_state_unchanged_by_tables (function_body guestFn_htab_new,entry)(proj1 M) eq_refl _ _ New);exact Ws. }
destruct(table_field_store st block ws (strlit "ws") tab base 40 world_cache_row Name (bind_same _ _ _) ltac:(reflexivity) Old Created Store)as(Layout & Gl & _).
exists block,last,base;split;[exact(mapped_preserved _ st _ _ Store (mapped_preserved _ entry _ _ New M))|];split;[exact Layout|split;[unfold heap_ptr_at;rewrite Gl;exact(proj1 Created)|]].
split;[exact(proj1(proj2 Created))|split;[exact(proj2(proj1(proj2(proj2 Created))))|auto]].
Qed.

Import QdZ.
Theorem world_cache_at_block_return {F}(s t:state 64 F) ws tab ret:
mapped s ->heap_ptr_at s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(install_world_cache,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) /\stored_record_table t ws tab bs world_cache_row.
Proof.
intros M H Al Low Hi W Old Run.
destruct(returned_world_cache s t ws tab ret M H Al Low Hi W Old Run)as(block & final & bs & Mb & ((D & Slot) & Gap & Empty) & Ptr & A & Cap & Rest & Exit).
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80)block_state_fields block final ret eq_refl Rest)as(b & Alloc & Fields).
destruct(allocate_global_layout block b _ 80 bs (proj1 Mb) Ptr Cap eq_refl Alloc)as(_ & _ & _ & G).
assert(OldWords:forall a,w2n a+8<=w2n bs ->memory t a=memory block a).
{ intros a Range;change(memory(state_frame t)a=memory block a);rewrite Exit.
apply(allocate_field_tail (strlit "bs")80 block_state_fields ltac:(discriminate) eq_refl block_state_fields_preserve_input block final a ret Mb);[exists bs;auto|exact Rest]. }
exists bs;split.
- change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Exit;change(FLOOKUP(globals final)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,b)(proj1(mapped_preserved _ _ _ _ Alloc Mb)) initialized_block_key_frame _ _ Fields);change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs));rewrite G,FLOOKUP_UPDATE;reflexivity.
- split;[rewrite(run_keeps_key _ _ world_state_unchanged_by_tables (install_world_cache,s)(proj1 M) eq_refl _ _ Run);exact W|].
assert(Dom:memaddrs t=memaddrs block).
{ change(memaddrs(state_frame t)=memaddrs block);rewrite Exit;exact(proj1(evaluate_invariants _ _ _ _ Rest)). }
split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite OldWords;[exact Slot|change(w2n(ws+n2w 32)%w+8<=w2n bs);rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia]]|].
split;[exact Gap|apply(empty_header_transport block t bs bs tab _ _ _ Empty (N.le_refl _) Dom)].
intros off Fit;unfold gas_cell;apply OldWords;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Qdhe.

Module QTx.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.

Import panLang.
Import QbV QaA QbhH QT Qah QU QaI QiS QQ QaFt Qa9Z QaN QarZ Qwq Qlf QbKk Qad Qax Qae QbBI Qdhe QbOY QbKj.
Open Scope N_scope.
Local Opaque evaluate.

Definition cache_bounded_forest {F}(s:state 64 F) ws bs lo hi :=
exists tab bound kinds live child,
memory s(ws+n2w 32)%w=panSem.Word tab /\w2n tab+88<=w2n bs /\
w2n bound<=w2n tab /\forest_graph s ws bs lo hi bound kinds live child.

Theorem state_init_places_forest_before_cache {F}(s t:state 64 F)
(ws fp sp db hash descriptors:word 64)n lo hi ret:
mapped s ->arena_pointers s ws fp sp ->ordered_arenas ws fp sp ->
owned_witness_database s db descriptors n lo hi ->
w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->
has_word s(strlit "nodedb")db ->has_word s(strlit "state_root")hash ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\cache_bounded_forest t ws bs lo hi.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(state_init_witness_entry s t ws db hash descriptors n lo hi ret
M (proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)
as(en & decoded & value & post & closed & _ & DB & H & Owned & Decode & Map & Frame &
Room & Ws & DbCell & LocalRoot & MapPost & Mem & G & Finish & FinalMem & FinalG).
set(base:=heap_next ws(n2w 40))in *.
destruct(Frame fp sp Arena Order)as(Old & Ord).
destruct(decoded_witness_root_returns_forest en decoded base fp sp db hash descriptors n lo hi value
Map Old Ord Owned ltac:(lia) ltac:(lia) DB H Decode)
as(bound & kinds & live & root & -> & Alloc & Forest & Sep & In).
assert(W:allocated_through(w2n ws+40)(globals post)).
{ rewrite G.
destruct(public_decoder_heap_floor en decoded base fp sp _ Map Old Ord Decode)as(top & Ptr & Grow & Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:allocated_through(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:has_word post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed & Check).
rewrite(run_keeps_key _ _ Closed (function_body guestFn_decode_witness_to_mpt,en)
(proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:witness_forest post bound lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct(world_fields_install_witness_forest post closed bound ws root (w2n base) lo hi kinds live ret
MapPost A W Where Post Room Graph Sep Finish)as(Stored & FinalForest & Keeps).
assert(Floor:allocated_through(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h & Heap & WH & Limit);destruct A as(h' & OldHeap & Bound & _).
rewrite Heap in OldHeap;injection OldHeap as <-.
exists h;split;[exact Heap|lia]. }
destruct(world_fields_back_allocation_before_block post closed _ ret MapPost Floor Finish)
as(bs & Bs & Older & Backed).
destruct(arena_check_sound _ block_setup_env_sound (function_body guestFn_decode_witness_to_mpt) eq_refl en decoded _ Map
(ex_intro _ _ (ex_intro _ fp(ex_intro _ sp(conj Old Ord)))) Decode Logic.I)
as(tab & f & p & AP & O).
destruct O as(TabLow & TabMax & _ & _ & _ & Al & _).
destruct Floor as(front & HTab & Fit & _);rewrite G,(proj1 AP)in HTab;injection HTab as <-.
rewrite world_cache_initializer in Finish.
destruct(returning_sequence (Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
install_world_cache post closed ret eq_refl Finish)as(store & First & Rest).
destruct(store_keeps_bindings _ _ _ _ First)as(_ & Gl).
destruct(world_cache_at_block_return store closed ws tab ret (mapped_preserved _ _ _ _ First MapPost)
ltac:(unfold heap_ptr_at;rewrite Gl,G;exact(proj1 AP)) Al TabLow TabMax ltac:(rewrite Gl;exact Where) ltac:(lia) Rest)
as(block & B & _ & (_ & Slot) & Gap & _).
rewrite Bs in B;injection B as <-.
exists bs;split;[rewrite FinalG;exact Bs|].
exists tab,bound,kinds,live,root.
split;[rewrite FinalMem;exact Slot|split;[exact Gap|split;[lia|]]].
split;[rewrite FinalMem;exact Stored|split;[exact Older|split]].
- unfold witness_forest;rewrite FinalMem;exact FinalForest.
- split;[|exact(conj In Cap)].
intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
Qed.
End QTx.

Module Qdhf.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QTx Qci QJI QT QU Qa1 QQ QaFt QeG QN Qad Qau Qax Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition witness_root_body:=function_body guestFn_decode_witness_to_mpt.

Theorem setup_cache_bound {F}(s t:state 64 F)
(hp db descriptors:word 64)n lo hi:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->hi<=w2n hp ->
w2n descriptors+16*n<=w2n hp ->has_word s(strlit "nodedb")db ->
owned_witness_database s db descriptors n lo hi ->
evaluate(discard "state_init"state_setup_args,s)=(None,t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\cache_bounded_forest t hp bs lo hi.
Proof.
intros M (base & fp & sp & Arena & Ord) Hp Top Hi Descs Db Owner Run.
assert(base=hp) by (pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
pose proof Args as ActualArgs.
cbn [state_setup_args extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn [option.OPTION_BIND]in Args.
destruct(eval s(header_load(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ H)as(hash & ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
exact(state_init_places_forest_before_cache entry u hp fp sp db hash descriptors n lo hi val
M Arena Ord Owner Descs Hi eq_refl eq_refl Call).
Qed.
End Qdhf.

Module Qdhg.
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

Import QTx Qdhf QamJ QY QU QbKc Qa2M Qba QZ Qbr Qa1 QQ Qcut Qfl QJ QeG Qcus QN Qbha QbKh Qcuw Qa2L Qad QaSz Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma witness_workspace_frontier {F}(s:state 64 F) low st pad out:
database_workspace s low st pad out ->
exists hp,heap_ptr_at s hp /\sourceBase<=w2n hp<=w2n heap_limit /\low<=w2n hp /\w2n hp mod 8=0.
Proof.
intros((hp & fp & sp & (Hp & _) & Base & _ & _ & _ & _ & Al & _) & (q & Q & Floor & Top) & _).
rewrite Hp in Q;injection Q as <-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj (conj Base Top)(conj Floor Al))).
Qed.

Theorem setup_places_cache_after_forest {F}(s u:state 64 F)
(si descriptors st pad out:word 64)n m lo hi high p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 40=panSem.Word descriptors ->gas_cell s si 48=panSem.Word(n2w n) ->
gas_cell s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->
bounded_witness_rows s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high ->
(0<n ->w2n si+96<=w2n descriptors) ->
aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists finish ws bs,reached after_state_setup finish p u /\code finish=guest_table /\
FLOOKUP(globals finish)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals finish)(strlit "ws")=Some(ValWord ws) /\cache_bounded_forest finish ws bs lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab & Tab & TabRange & High & Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG & PadG & OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u (strlit "nodedb")40 _ p (proj1 M)Marker At)
as(pc & ls & rt & val & t & Entry & Run & R1).
destruct(returned_registered_database_call s t si descriptors tab st pad out 40 n lo hi pc ls rt val
M Si Ptr N SmallN ltac:(lia) Rows Tab TabRange Al StG PadG OutG As Ap
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia) Entry Run)as(-> & Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v) in * end.
destruct(database_record_frame s t si 40 n (w2n si) high st pad out(strlit "nodedb")
pc ls rt (ValWord tab) M W Si N SmallN As Ap St Pad Out Entry Run)
as(Mb & Wb & Frame & Locals).
assert(Sib:has_word b(strlit "si")si)by(unfold has_word;rewrite Locals by discriminate;exact Si).
assert(Count:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Frame;[exact Code| |];rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase & Base & CodeRange & CodeHigh & CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB & PadB & OutB).
destruct(setup_database_binding b u (strlit "codedb")56 _ p (proj1 Mb)Marker R1)
as(pc2 & ls2 & rt2 & codevalue & t2 & Entry2 & Run2 & R2).
pose proof(code_database_retains_witness_owner b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2
codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap
ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v) in * end.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Run2 Mb).
pose proof(database_workspace_return b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")
Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp & Hp & HpRange & HpHigh & _).
assert(DbZ:has_word z(strlit "nodedb")tab).
{ apply bind_other;[discriminate|].
unfold has_word;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply bind_same. }
rewrite state_setup_shape in R2.
destruct(setup_suffix (discard "state_init"state_setup_args) after_state_setup z p u
eq_refl (proj1 Mz) eq_refl R2 Marker)as(finish & Init & Rest).
destruct(setup_cache_bound z finish hp tab descriptors n lo hi Mz (proj1 Wz) Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(bs & Bs & Bound).
destruct(returning_setup_witness_decoder z finish hp tab descriptors n lo hi Mz (proj1 Wz) Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en & last & hash & root & _ & _ & _ & _ & _ & _ & block & Forest & _).
destruct(block_witness_forest_at_state finish hp block lo hi Forest)as(_ & _ & _ & _ & Ws & _).
exists finish,hp,bs;exact(conj Rest(conj(proj1(mapped_preserved _ _ _ _ Init Mz))(conj Bs(conj Ws Bound)))).
Qed.
End Qdhg.

Module Qdhh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QTx Qdhg QY Qa2M QaWk Qap QZ Qak Qbb Qbr Qbc QbBF QQ QJ QN Qbrn Qbl6 Qbox Qboy QcvE QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Theorem initialized_cache_placement input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists ws bs lo hi,88<=lo /\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\cache_bounded_forest u ws bs lo hi.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors_above_sponge input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
pose proof(valid_input_witness_rows_frame b db si arr fin count lo ltac:(lia) Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(setup_places_cache_after_forest db u si arr sponge_state_address sponge_pad_address out
count m lo (w2n si) (w2n fin) initialized_attempt_tail
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia) Extent RowOrder
As Ap ltac:(lia) ltac:(lia) ltac:(lia) SiSpan Rdb Mk)
as(finish & ws & bs & Route & Code & Bs & Ws & Bound).
pose proof(setup_tail_state finish u Code Route)as Equal;subst finish.
exists ws,bs,lo,(w2n si);split;[|exact(conj Bs(conj Ws Bound))].
eapply N.le_trans;[|exact Lo];vm_compute;discriminate.
Qed.
End Qdhh.

Module QhR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import QTx QbhH Qdhh Qb7 Qak QeK Qdz Qa0 QQ Qab QaON QJ Qag QarZ Qcc QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Definition cache_placed {F}(s:state 64 F) ws bs :=
exists lo hi,88<=lo /\cache_bounded_forest s ws bs lo hi.

Theorem header_cache_placement input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->
forall ws bs,FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) ->cache_placed h ws bs.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D). }
destruct header_scan_checked as(U & Check & Read).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Route))as(t & Run & Mg).
pose proof(read_only_sound _ (@no_reads_sound _) _ Read _ _ _ (proj1 Ms) Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
intros ws bs W B;rewrite Gl in W,B.
destruct(initialized_cache_placement input ctxt s0 k st D Origin)as(w & b & lo & hi & Low & Name & Ptr & Bound).
rewrite W in Ptr;injection Ptr as <-;rewrite B in Name;injection Name as <-.
exists lo,hi;split;[exact Low|].
unfold cache_bounded_forest,forest_graph,QarZ.witness_forest in *;rewrite Mem;exact Bound.
Qed.
End QhR.

Module Qrp.
Import QaJN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import extra.
Import HostMemory.
Import Qk6 Qaw Qiq QcA QkG QAq QbyF QbyN Q0z Qik Qas QY QT Qah QL1 Qazh QaxQ Qq6 QpF QaU QaK QoG QaE Qja Q7R QpV Qdh QGJ QQ QjV Qaf QcC QJ Qde Q0I Qbi QaH QN Qam Qar QG Qdn.
Import QaPL.
Import Qad Q8E QhR QbhH QamJ.
Open Scope N_scope.

 
Definition storage_layout {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb :=
exists ws item L,witness_cache_after_workspaces start ws /\w2n pl+64<=w2n ws /\
cache_placed s ws bs /\cache_locations pl bs msg item /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L.

Definition storage_operand {F}(s:state 64 F)bs tx (pl:word 64) :=
forall ev,active_child s ev ->exists cm target,
w2n pl<=w2n cm /\w2n cm+40<=scratchStart /\
gas_cell s ev 112=Word cm /\gas_cell s cm 32=Word target /\
(w2n target+20<=w2n bs \/lookup_key s bs tx target).




Lemma storage_layout_seed {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ws item:
witness_storage_cache s bs ws item ->witness_cache_after_workspaces start ws ->
cache_placed s ws bs ->w2n pl+64<=w2n ws ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+72<=w2n fence ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros C W Placed PW K Early Tables Live PL BL LT LB BF.
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & BT & TF & FM & _).
assert(S:sourceBase<=w2n ws)by(eapply N.le_trans;[|exact(proj1 W)];vm_compute;discriminate).
destruct(initial_cache_locations s bs pl rows n bo arr tx log buf address msg fence first lo ws item C S PW ltac:(lia))as(Loc & No).
destruct(sload_registered_gap s bs pl rows n bo arr tx log buf address msg fence first lo item Live PL BL LT LB BF Loc No)as(L & Rows & Gap).
exists ws,item,L;refine(conj W(conj PW(conj Placed(conj Loc(conj _(conj Gap Rows)))))).
refine(cache_prefix_initial start s bs pl rows n bo arr tx log _ msg fence first ws item C S W _ Tables kb K).
intros q E;change(FLOOKUP(globals s)evm_key_name=Some(ValWord q))in E;rewrite K in E;injection E as <-;lia.
Qed.
End Qrp.

Module QM9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpF Qgy.
Import Qaov Qrp Qas Qja Qhr QaJ QyN.
Open Scope N_scope.

Definition remaining_links {F}(s:state 64 F) tx:Prop:=
linked_transaction_field s tx(Build_record_table 24 52 56 32) /\
linked_transaction_field s tx(Build_record_table 56 20 24 8).

Lemma row_transfer_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo L:
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L ->
lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
transaction_fields_after_record s tx ->remaining_links s tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(prior &
(rn & Count & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _ & _ & Hist & _) & _)
(Tables & Cache & Ix) Order (Storage & Created).
destruct Dir as(_ & (_ & Field) & _ & _ & Heap & _ & Log & _ & (Outer & _) & _).
split;[refine(conj Tables(conj Ix(conj Order _)))|exact Log].
destruct Cache as(hc & codeRow & Hc & (_ & Code) & LinkedCode & _).
destruct(proj1 Ix)as(ha & readRow & Ha & (_ & Read) & LinkedRead & _).
intros spec In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
1:exists ha,readRow;exact(conj Ha(conj Read LinkedRead)).
2:exact Storage.
2:exists hp,outer;exact(conj Heap(conj Field Outer)).
2:exists hc,codeRow;exact(conj Hc(conj Code LinkedCode)).
3:exact Created.
all:match goal with |-linked_transaction_field _ _ (Build_record_table ?off _ _ _)=>
destruct(Hist hp rn Heap Count off ltac:(cbn;auto))as(row & Cell & Live & _);
exists hp,row;exact(conj Heap(conj Cell Live)) end.
Qed.

Lemma head_transfer_rows {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
head_orders msg tx s ->remaining_links s tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(ws & item & L & _ & _ & _ & _ & _ & _ & Rows) Ix (_ & Order) Links.
exact(row_transfer_tables s bs pl rows n bo arr tx log buf address msg fence first lo L Rows Ix Order Links).
Qed.
End QM9.

Module Qazy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiG QDk QY QT QU Qaq QaK QaL QQ QRQ Qbz Qty QN Qez Qc0 QhG Qwx Qao QjY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition operand_safe (ev a:word 64):Prop:=
a<>(ev+n2w 16)%w /\ (w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).

Lemma paid_binding_frame {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
binding_reaches s t key f args ->
active_child t ev /\forall a,operand_safe ev a ->memory t a=memory s a.
Proof.
intros Check M Fm Ev (vs & b & ls & sh & rv & z & Args & Look & Run & ->).
assert(Room:w2n ev+280<=dimword 64) by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
unfold operand_binding_price in Check;destruct(bool_decide(f=strlit "stack_pop")) eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as <-.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
set(en:=set_locals ls(dec_clock s)) in *.
destruct(gas_cell en ev 16) as[sp] eqn:S.
assert(R:eval en(frame_slot 16)=Some(ValWord sp)) by(apply(frame_slot_read en ev 16 sp Ev);[apply(scalar_frame_access en ev 16 M Fm);lia|exact S]).
destruct(stack_pop_frame en z ev sp rv Ev R Run) as(G & _ & Other).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a (Diff & _);exact(Other a Diff).
- destruct(bool_decide(f=strlit "to_address_masked")) eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as <-|discriminate Check].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev rv (proj1 M) Ev ltac:(lia) Run) as(G & Mem).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a (_ & Out);apply Mem;lia.
Qed.

Fixpoint paid_chain (n:nat)(p:prog 64):option(prog 64):=
match n,p with
|O,_=>Some p
|S k,DecCall _ _ name _ q=>match operand_binding_price name with
|Some _=>paid_chain k q|None=>None end
|_,_=>None end.

Lemma paid_chain_frame {F} ev name tgt (u:state 64 F) n:
forall p tail s bound,paid_chain n p=Some tail ->caller_path funds_mark tgt u p s ->
mapped s ->frame_record ev ->active_child s ev ->
(bound=true ->has_word s name(ev+n2w 240)%w) ->
exists z,caller_path funds_mark tgt u tail z /\mapped z /\active_child z ev /\
(forall a,operand_safe ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->has_word z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj (fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _ (DecCall ?key ?sh ?f ?args ?q) _=>
destruct(operand_binding_price f)as[cost|]eqn:Price;[|discriminate Cut];
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:binding_reaches s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(paid_binding_frame s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(binding_tracks_to name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y (tracks_to name bound key f) Cut Next (mapped_preserved _ _ _ _ Run M) Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.
End Qazy.

Module Qarr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp Qdv Q5Z QY QT QU QaeK QaXH QZz QPR QaB QdR QJ Qac Qag QN QkK.
Open Scope N_scope.

Definition from_target:exp 64:=panLang.Load One (increment(strlit "msg")(n2w 32)).
Definition to_target:exp 64:=Var Local(strlit "to").

Lemma generic_address_actuals {F}(s:state 64 F) args vs p ls rt:
(List.nth_error args 3=Some from_target \/List.nth_error args 3=Some to_target) ->
List.nth_error args 4=Some to_target ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists sender recipient,FLOOKUP ls(strlit "caller")=Some(ValWord sender) /\
FLOOKUP ls(strlit "to")=Some(ValWord recipient) /\
has_word s(strlit "to")recipient /\
(sender=recipient \/forall msg,has_word s(strlit "msg")msg ->gas_cell s msg 32=panSem.Word sender).
Proof.
intros Third Fourth Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(Qdv.mmap_nth _ _ _ _ _ Eval Fourth)as(rv & [= <-] & To).
split;[exact To|].
destruct Third as[At|At];destruct(Qdv.mmap_nth _ _ _ _ _ Eval At)as(sv & [= <-] & From).
- right;intros msg M.
unfold from_target in From;cbn [eval] in From;rewrite(increment_eval _ _ _ _ M)in From.
cbn[ValWord mem_load mem_load_f]in From.
destruct(classical_dec _)in From;destruct(is_wf_shape _ _)in From;try discriminate From.
injection From as H;exact H.
- left;rewrite To in From;now injection From.
Qed.

Lemma binding_route_keys {F} k sh f args q (s t:state 64 F):
evaluate(DecCall k sh f args q,s)=(None,t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(None,last) /\t=leave_local s last k /\
(forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|split;[reflexivity|]]].
intros key N;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma sat_bind_keys {F} root(start s t:state 64 F) k sh a q:
code s=guest_table ->reached root start(DecCall k sh(strlit "sat_word")a q)s ->evaluate(DecCall k sh(strlit "sat_word")a q,s)=(None,t) ->
exists en last,reached root start q en /\memory_globals en=memory_globals s /\code en=guest_table /\evaluate(q,en)=(None,last) /\t=leave_local s last k /\
(forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
intros C R Run.
destruct(binding_route_keys _ _ _ _ _ _ _ Run)as(en & last & Child & Rq & -> & Slots).
assert(Rd:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
assert(MC:memory_globals en=memory_globals s /\code en=guest_table).
{ inversion Child;subst;[split;[reflexivity|exact C]|].
destruct(reader_keep s u(strlit "sat_word")a body ls _ _ Rd C H7 H8)as(Mz & Gz).
split;[transitivity(memory_globals u);[reflexivity|unfold memory_globals;rewrite Mz,Gz;reflexivity]
|transitivity(code u);[reflexivity|rewrite(evaluate_code_invariant _ _ _ _ H8);exact C]]. }
exists en,last;split;[exact(reached_child _ _ _ _ _ _ R Child)|split;[exact(proj1 MC)|split;[exact(proj2 MC)|split;[exact Rq|exact(conj eq_refl Slots)]]]].
Qed.

Definition paid_addresses {F}(u en:state 64 F):Prop:=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
has_word u(strlit "to")recipient /\
(sender=recipient \/forall msg,has_word u(strlit "msg")msg ->gas_cell u msg 32=panSem.Word sender).

Definition pay_shape (pay:prog 64):Prop:=
pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\
dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")(dc_a(dc_q pay))(dc_q(dc_q pay)) /\
dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\
dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\
dc_q(dc_q(dc_q(dc_q pay)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q pay))))).

Lemma paid_run {F} pay root(start u m:state 64 F):
(pay=cc_pay \/ pay=call_pay) ->code u=guest_table ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
exists en flag mid,reached root start(function_body guestFn_generic_call)en /\memory_globals en=memory_globals u /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\state_frame m=state_frame mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\paid_addresses u en.
Proof.
intros Pay C R Run.
assert(Sh:pay_shape pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1 & E2 & E3 & E4 & E5).
rewrite E1 in R,Run;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C R Run)as(e1 & l1 & R1 & M1 & C1 & Run1 & -> & Slots1).
rewrite E2 in R1,Run1;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2 & l2 & R2 & M2 & C2 & Run2 & -> & Slots2).
rewrite E3 in R2,Run2;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3 & l3 & R3 & M3 & C3 & Run3 & -> & Slots3).
rewrite E4 in R3,Run3;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4 & l4 & R4 & M4 & C4 & Run4 & -> & Slots4).
rewrite E5 in R4,Run4.
destruct(acall_none _ _ _ e4 l4 Run4)as(b & ls & rt & flag & mid & Entry & Body & ->).
pose proof Entry as(vs & _ & Look & _);rewrite C4 in Look;apply generic_body_lookup in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(memory_globals e4=memory_globals u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A3:List.nth_error args 3=Some from_target \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(generic_address_actuals _ _ _ _ _ _ A3 A4 Eval L)as(sender & recipient & From & To & LocalTo & Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold has_word in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold gas_cell;rewrite <-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold has_word;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
rewrite !leave_local_key by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
End Qarr.

Module QbQe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qazy Qarr QDk QY QXq QT QU Qhv QZ Qaq QaK Qjo QaL QQ QmY Qbz QN Qc0 QhG Qwx.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Definition after_message op:=match operand_suffix op with Dec _ _ _ q=>q|p=>p end.
Definition after_target op:=match after_message op with Dec _ _ _ q=>q|p=>p end.

Lemma paid_scan op:(op=241 \/op=242) ->
paid_chain 8(function_body(opcode_decl op))=Some(operand_suffix op) /\
scanned_to(masked_operand_name op)8(function_body(opcode_decl op))false=true /\
operand_suffix op=Dec(strlit "msg")One(frame_slot 112)(after_message op) /\
spine_keeps(strlit "msg")funds_mark(after_message op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma paid_targets:
spine_keeps(strlit "to")funds_mark(after_message 241)=true /\
after_message 242=Dec(strlit "to")One from_target(after_target 242) /\
spine_keeps(strlit "to")funds_mark(after_target 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma message_safe ev:frame_record ev ->operand_safe ev(ev+n2w 112)%w.
Proof.
intros(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia.
- left;rewrite frame_slot_offset by lia;lia.
Qed.

Definition handler_addresses {F}(h u:state 64 F) ev:Prop:=
exists pm to,gas_cell h ev 112=panSem.Word pm /\has_word u(strlit "msg")pm /\
has_word u(strlit "to")to /\
(to=(ev+n2w 240)%w \/(operand_safe ev(pm+n2w 32)%w ->gas_cell h pm 32=panSem.Word to)).

Theorem funds_addresses {F}(h u:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path funds_mark tgt u(function_body(opcode_decl op))h ->
handler_addresses h u ev.
Proof.
intros Op M Fr Ev Path.
destruct(paid_scan op Op)as(Cut & Scan & Sh & KeepMsg).
destruct(paid_chain_frame ev (masked_operand_name op)tgt u 8 _ _ h false Cut Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(gas_cell h ev 112)as[pm]eqn:Ptr.
assert(Cell:gas_cell z ev 112=panSem.Word pm)by(unfold gas_cell;rewrite Keep by exact(message_safe ev Fr);exact Ptr).
rewrite(frame_slot_read z ev 112 pm Ez (scalar_frame_access z ev 112 Mz Fr ltac:(lia) eq_refl) Cell)in Read.
injection Read as <-.
assert(Msg:has_word u(strlit "msg")pm)by(unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepMsg);apply lk_same).
destruct paid_targets as(KeepCall & Code & KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _ (or_introl eq_refl)))).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(rv & ReadTo & Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in *.
assert(Key:has_word x(strlit "msg")pm)by apply lk_same.
unfold from_target in ReadTo;cbn[eval]in ReadTo;rewrite(increment_eval _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as <-.
destruct(gas_cell z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _ (or_intror _)))).
+ unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Tail KeepCode),lk_same.
change(Some(Val(gas_cell z pm 32))=Some(ValWord to));now rewrite At.
+ intro Safe;unfold gas_cell in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End QbQe.

Module QkC.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6j Qzt Qcd QLr Qbb Qbr QdV QaV Qdd Qah QG Qaf QJ QQ QT QN Qaz Qbv QaE QfL Qav Qak QaH Qae Qev QxB Qhr Qrf QY Qik Qa7 QcN.
Open Scope N_scope.
Local Opaque evaluate.

Example prologue_requires_initialization:
before_cut tail_marker ProofBatch0086.Qzt.journal_entry_mark ProofBatch0086.Qzt.before_journal_name prologue=false.
Proof. vm_compute;reflexivity. Qed.







Import QjI.
End QkC.

Module QaDm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Q6j QkC Qik QfL QY QT Qah Qd6 QU Qav QdO Qaq Qbg QaV QaK Qak Q3g Qbb Qrf QaE QLr Qcd Qbr QQ QcZ Qa7 Qp6 Qab Qai Qbz Qdd QeL Qpm Qev QWa QOu QQU Qaf Qan Qzt QJ Qaa QN Qhr QG Qaz Qbv QKU.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.

 
Definition nested_transfer_rows {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
gas_cell en msg 16=panSem.Word sender /\gas_cell en msg 32=panSem.Word recipient /\
separated_block_account_key bs sender /\separated_block_account_key bs recipient.

Theorem nested_transfer_frame input ctxt s0 k lower en r fin ev msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->nested_transfer_rows en msg ->
forall a,scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->transfer_call_frame en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg (bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first
& sender & recipient & Live & Journal & From & To & SR & RR)
a High Cursor.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qzt.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good QkC.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:returning_witness_read_cell move m a).
{ intros u y rv Seen Exit;pose proof(reached_trans _ _ _ _ _ _ Move Seen)as Read.
exact(returning_prologue_witness_separate input ctxt s0 k en u y rv a lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Exit)) Pro Read High Cursor Exit). }
exact(proj2(initialized_indexed_move_high input ctxt s0 k m t v lower a block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0) High Witness)).
Qed.
End QaDm.

Module Qcxw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qar.
Import Qq6 QoG.
Import Qos Qba QaD QiL QY.
 
Definition storage_reference {F}(s:state 64 F)log address p:Prop:=
(exists nodes next i width,leaf_table_slot s address 40 nodes /\leaf_table_slot s address 64 next /\
leaf_table_slot s address 0 width /\0<w2n i<w2n next /\node_link s nodes i 24 (width*n2w 8)%w /\node_link s nodes i 8 p) \/
(exists count i,FLOOKUP(globals s)journal_key=Some(ValWord count) /\w2n i<w2n count /\
(gas_cell s(journal_slot log i)0=Word p \/
(gas_cell s(journal_slot log i)0=Word address /\gas_cell s(journal_slot log i)16<>Word(n2w 0) /\
gas_cell s(journal_slot log i)24=Word p))).

Lemma registry_cut (all:list table_instance)(P:word 64->Prop):
exists selected,forall r,List.In r selected <->List.In r all /\P(table_address r).
Proof.
induction all as[|a rest (xs & Spec)].
- exists [];cbn;tauto.
- destruct(classic(P(table_address a)))as[A|A].
+ exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+ exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] & J);tauto].
Qed.

Lemma trim_registry (rows:list table_instance)(P:word 64->Prop):
exists small,(forall r,List.In r small ->List.In r rows) /\
forall p,registered_storage_table small p <->registered_storage_table rows p /\P p.
Proof.
destruct(registry_cut rows P)as(xs & Spec).
exists xs;split;[intros r I;exact(proj1(proj1(Spec r)I))|].
intro p;split.
- intros(q & I & E & W);apply Spec in I as(J & K);split;[exists q;auto|now rewrite <-E].
- intros((q & I & E & W) & K);exists q;split;[apply Spec;split;[exact I|now rewrite E]|auto].
Qed.

Theorem prune_storage {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
exists small,rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small /\
forall p,registered_storage_table small p <->registered_storage_table prior p /\storage_reference s log address p.
Proof.
intros(rn & L & N & Cap & (hp & outer & registry & Eq & Low & A & Tx & Ret & Keys & Inner) & Hist & Rt & O & Ext & Cv).
destruct(trim_registry registry(storage_reference s log address))as(small & Sub & Spec).
assert(S:forall p,registered_storage_table small p <->registered_storage_table prior p /\storage_reference s log address p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _ (conj _ (conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj (fun _=>iff_refl _) (conj Low(conj A(conj _ (conj _ (conj Keys _)))))).
+ destruct Tx as(Ts & Slot & Base & Al & H & Max & J & C & (Tr & Bound & Good & Apart) & nodes & next & Ns & Nx & Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
* split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
* exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|left].
destruct Tr as((_ & _ & _ & _ & _ & _ & _ & _ & pos & nxt & live & slots & (_ & _ & _ & _ & _ & Width & _) & _) & _).
rewrite <-A;exists nodes,next,i,(n2w(table_bytes outer));auto 9.
+ intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p & P & Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|right]].
exists rn,i;split;[exact N|split;[exact I|right;rewrite <-A;auto]].
+ intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t & k & v & T & K & V & Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|right;right].
apply S;split;[exact H|right;exists rn,i;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End Qcxw.

Module QbQf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qar.
Import Qq6 QoG.
Import Qos Qba QaD QiL QY.
Import Qcxw QbK.
 
Theorem intersect_storage {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other:
rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first other ->
exists small,rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small /\
forall p,registered_storage_table small p <->registered_storage_table prior p /\registered_storage_table other p.
Proof.
intros(rn & L & N & Cap & (hp & outer & registry & Eq & Low & A & Tx & Ret & Keys & Inner) & Hist & Rt & O & Ext & Cv).
intros(rn2 & L2 & N2 & _ & (hp2 & outer2 & registry2 & Eq2 & _ & A2 & Tx2 & Ret2 & _) & Hist2 & _).
rewrite N in N2;injection N2 as <-.
destruct Tx2 as(_ & _ & _ & _ & _ & _ & _ & _ & (Tr2 & _) & nodes2 & next2 & Ns2 & Nx2 & Term2).
pose proof Tx as(_ & _ & _ & _ & _ & _ & _ & _ & (Tr1 & _) & _).
destruct (reusable_address_unique s hp hp2 outer outer2 (proj1 Tr1) (proj1 Tr2) ltac:(congruence)).
destruct(trim_registry registry(registered_storage_table other))as(small & Sub & Spec).
assert(S:forall p,registered_storage_table small p <->registered_storage_table prior p /\registered_storage_table other p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _ (conj _ (conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj (fun _=>iff_refl _) (conj Low(conj A(conj _ (conj _ (conj Keys _)))))).
+ destruct Tx as(Ts & Slot & Base & Al & H & Max & J & C & (Tr & Bound & Good & Apart) & nodes & next & Ns & Nx & Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
* split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
* exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|].
destruct Ns as[_ Ns],Ns2 as[_ Ns2],Nx as[_ Nx],Nx2 as[_ Nx2].
rewrite Ns in Ns2;injection Ns2 as <-.
rewrite Nx in Nx2;injection Nx2 as <-.
apply (proj1(Eq2 p));exact(Term2 i p I Tag Val).
+ intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p & P & Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|]].
destruct(Ret2 i I Target Nonzero)as(q & Q & Reg2).
rewrite P in Q;injection Q as <-;apply Eq2;exact Reg2.
+ intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t & k & v & T & K & V & Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|].
destruct(Hist2 i I)as(q & k2 & v2 & T2 & _ & _ & Known2).
rewrite T in T2;injection T2 as <-.
destruct Known2 as[J|[J|J]];[now left|right;now left|right;right;apply S;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QbQf.

Module QbVV.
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
Import QT QN QU Qaj Qmy QY QaC Qau Qaq QaK Qao QaZ QQ QaF QaO QdD Qa8 Qfi Qi3 Qah QaW Qgz QG1 QaM Qa1 QaI.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import QgT QaT Q2g Qo2 Qji Qaj QG1 Qat Qc0 Qpz.
Import QZ QZ3 Qer Qae Qad.
Import Qcs Qa8e QtN Qpw Qbk.
Import alignment.
Import QbBS Qmc QjJ Qja QaH QdM Qt8 Qcu Qbz.

Import QLQ QbF2 QZl Qci.
Import Qkd QbKG QbPr QJ QaB Qdj QNE.
Import QK4 QgK Qct QNG QaaU QbKF QZ3.
Import QJE Qdh QdD QaG Qar Qf1.
Import Qb14.
Import Qaft Qbmx QaCb Qby Q4Y QpX Qas Qbl Qkz Qfm Qgy QqH.
Definition beacon_return_floor {F}(s:state 64 F) ev (fence:word 64):=
gas_cell s ev 216=Word(n2w 0) \/w2n fence<=w2n(theWord(gas_cell s ev 144)).

Lemma beacon_retdata_frame {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
beacon_return_floor s ev fence ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) /\
beacon_return_floor t ev fence.
Proof.
intros M Fr (Stack & Ix) Valid Run Floor;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Hi & _ & _ & FM & MF & FH & _).
assert(Sep:forall a,w2n a+8<=w2n fence ->forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply scratch_frame_slot_disjoint;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n hp<=scratchStart)in Hi;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(Gl & Keep).
split;[intros a Bound;apply Keep,Sep;lia|rewrite Gl;split;[reflexivity|split;[auto|left;exact(zero_result_capacity s t ev (proj1 M)Ev Len Run)]]].
- destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(Keys & Span & Dst & _ & _ & Keep).
split;[intros a Bound;apply Keep;[left;lia|apply Sep;lia]|].
split;[now rewrite Keys,FLOOKUP_UPDATE|split;[intros [];now rewrite Keys,FLOOKUP_UPDATE|]].
right;rewrite Dst;change(w2n fence<=w2n hp);lia.
+ destruct(valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2 & old2 & fresh2 & warm2 & dst & cap' & Layout & Dst & Cap' & Bound & Disj).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(Ptr2 & _ & Hi2 & _).
unfold heap_ptr_at in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as <-.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len Cap (retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia) Run W)as(_ & Keys & _ & Keep).
assert(Lower:w2n fence<=w2n dst).
{ destruct Floor as[Zero|Ord];[rewrite Capacity in Zero;injection Zero as ->;change(w2n len<=0)in Within;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia|rewrite Dst in Ord;exact Ord]. }
split;[intros a B;apply Keep;[left;lia|apply(Sep a B);cbn;auto]|].
split;[apply Keys|split;[intro;apply Keys|]].
right;unfold gas_cell;rewrite Keep.
* unfold gas_cell in Dst;rewrite Dst;exact Lower.
* right;change(w2n hp<=scratchStart)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate.
Qed.

Import Qaw Qam.
Theorem beacon_retdata {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor s ev fence ->G s ->G t /\beacon_return_floor t ev fence.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor (Inv & (Warm & Fields) & Old).
destruct(beacon_retdata_frame s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)
as(Early & Accounts & Names & FT).
destruct(retdata_lookup_frame s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(_ & (hp & old & fresh & warm & Lay & LK)).
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(hs & top & Hs & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1 Lay)as(H & _ & _ & _ & Tx & _ & MF & _).
assert(hs=hp)by(unfold heap_ptr_at in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split;[|exact FT].
split.
- exact(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv (proj1 Lay) Hst Al Span BG TG Accounts Names D B Early LK).
- pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <- (Old a E);apply Early.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[L _]];try rewrite frame_slot_offset by lia;lia.
Qed.


Import Qw3 Qny QsD QbC Qwe QqX Qlj.
Theorem beacon_message_result {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor s ev fence ->G s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(beacon_retdata head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU & _).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
apply(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t Mu D B);[| |exact Low|exact GU].
- intros k In;apply Keys;apply in_or_app;now right.
- exact(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 8)(message_result_push p)
ltac:(destruct Q as[->| ->];vm_compute;reflexivity) u t _ (proj1 Mu)Push).
Qed.
End QbVV.

Module QbVW.
Import Qaw.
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
Import QT QN QU Qaj Qmy QY QaC Qau Qaq QaK Qao QaZ QQ QaF QaO QdD Qa8 Qfi Qi3 Qah QaW Qgz QG1 QaM Qa1 QaI.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import QgT QaT Q2g Qo2 Qji Qaj QG1 Qat Qc0 Qpz.
Import QZ QZ3 Qer Qae Qad.
Import Qcs Qa8e QtN Qpw Qbk.
Import alignment.
Import QbBS Qmc QjJ Qja QaH QdM Qt8 Qcu Qbz.

Import QLQ QbF2 QZl Qci.
Import Qkd QbKG QbPr QJ QaB Qdj QNE.
Import QK4 QgK Qct QNG QaaU QbKF QZ3.
Import QJE Qdh QdD QaG Qar Qf1.
Import Qb14.
Import Qaft Qbmx QaCb Qby Q4Y QpX Qas Qbl Qkz Qfm Qgy QqH.

Import QpV QPC QbVV QbVx Qny QsD QbC Qf7 Qc6 QP9 Qwe QqX Qb0.
Theorem beacon_failed_arm {F}(head s u t:state 64 F) child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor u parent fence ->G u ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor (Inv & Ord) Run Flow.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:beacon_return_floor c parent fence).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold beacon_return_floor;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(beacon_rollback_call head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) bound x y
M Name (fun _ _ W=>or_introl W) Inv Ord Ru (child_message_links_frame s u child msg Mem Links) Fc Roll)
as(Ta & Oa & _).
pose proof(beacon_failed_accounting head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
exact(beacon_message_result head c t failed_message_result parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(or_introl eq_refl) Mc Fr Ic Vc Pl Bo FC GC End Flow).
Qed.
End QbVW.

Module Qckv.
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
Import QN QU Qaq QQ QJ QZ QaK QaG QbG Qny Qc6 QpV Qmc Qct QaW QqX QK9 Qb5 Qbo QbVW QpX QrZ Qlj Qby Qas.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_failed_suspended {F}(head s u t:state 64 F) child parent previous rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G u ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Run Flow.
pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(beacon_failed_arm head s u t child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Ch Fr Low Gap Parent M Name Active Buf (suspended_output_valid u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)
View Pl Bo (or_introl(proj1 Su)) Gu Run Flow).
Qed.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma beacon_copy(s t:state 64 F) hi:
mapped s ->hi+32<dimword 64 ->selected_output_range s scratchStart hi ->
evaluate(cleanup_copy,s)=(None,t) ->G s ->G t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart hi(proj1 M) End Range Run)as K.
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ Kk) s t _ (proj1 M) Run). }
eapply beacon_heap_transfer;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma beacon_release(s t:state 64 F) (ev:word 64) r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(cleanup_release,s)=(r,t) ->G s ->G t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

eapply beacon_heap_transfer;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply HK;lia|exact Gi].
Qed.
End Suffix.

Import QlX QEv Qnu Qcs QtN QsD Qug QbC Qah Qcm Ql7 QaK.
Import QbVV Qwe Qy7 Q1c QY.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma beacon_before_release root(start s t:state 64 F) kind r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(beacon_copy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t hi
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.


Theorem beacon_message_dispatch root(start s t:state 64 F) kind ev r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record ev ->active_child s ev ->hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>beacon_before_release root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u ev).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(beacon_release head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t ev _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.



 
Theorem beacon_suspended_dispatch root(start s u t:state 64 F) kind child parent previous rec r hi:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->active_child u parent ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
has_word u(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch u ->
hi+32<dimword 64 ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->reached root start p u ->
evaluate(p,u)=(None,v) ->selected_output_range v scratchStart hi) ->
(forall c,reached root start incorporate_success_call u ->evaluate(incorporate_success_call,u)=(None,c) ->
Good c /\indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first /\
parent_fields u c parent) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Merge Flow Run.
apply(beacon_message_dispatch root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- exact(beacon_failed_suspended head s u v child parent previous rec o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Arm OK).
- unfold returned_message_arm in Arm,Site.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Arm OK)as(c & Succ & End).
destruct(Merge c (reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) Succ)as(Gc & Ic & Fields).
injection View as Mem Dom Be.
assert(Zero:gas_cell c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold success_parent_fields;cbn;tauto).
unfold gas_cell;rewrite Mem;exact(proj1 SO). }
exact(beacon_message_result head c v cleanup_result parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ M) Fr Ic (or_introl Zero) Pl Bo (or_introl Zero) Gc End OK).
Qed.
End Dispatch.
End Qckv.

Module Q42.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN QT QQ QaJ QU QZ QY Qmc QaK Qdh QaG Qaq QJE Qa5M QasJ QEP Qnu Q1c Qa26 Q4f QtK QKt QaW Qbmx Qby QpX Qas Qkz Qgy QqH Qy7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
 
Definition beacon_success_cells bs tx msg items parent (fence:word 64):footprint:=
fun a=>parent_log_cells bs tx msg items parent a \/w2n a+8<=w2n fence.

Local Example success_builder_keys:forallb(fun k=>call_global_check k(preserves_key k 12)incorporate_success_call)
[strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem beacon_success_merge {F}(head s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->
(forall hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log s parent P /\repayment_union_sites s P) ->
evaluate(incorporate_success_call,s)=(None,t) ->
G t /\indexed_stack_state t parent previous bs pl rows n bo arr tx log builder msg fence first /\parent_fields s t parent.
Proof.
intros builder G M Fr Gap Ch (Stack & Handles) Pl Bo (Inv & (Warm & Fields0) & Old) Sites E.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(success_heap_growth s t hp M Ptr Al Limit E)as(top & P & A & Span).
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B|B];[exact(parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(success_call_owned_log_frame s t parent child hp R M Fr Gap (proj1 Stack) Ch Ptr Limit Band (or_introl(or_intror eq_refl)) Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,success_layout_cells bs tx msg ((old++fresh)++warm) parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i success_parent_fields ->gas_cell t parent i=gas_cell s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>success_layout_key s t None key I (proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).

assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
assert(KB:forall k,List.In k [strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 12) _ ((proj1(forallb_forall _ _))success_builder_keys _ I) s t _ (proj1 M) E). }
assert(New:indexed_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ apply(indexed_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P A Span);try assumption;apply Keys;cbn;auto. }
split.
- split.
+ eapply(beacon_lookup_transfer s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top old fresh warm M Inv Layout P A Span);
try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|apply KB;now left|intro b;apply KB;destruct b;cbn;auto].
+ pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
* split.
-- apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
-- apply(transaction_field_floor_frame s t tx Fields0);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
* intros a D;rewrite <- (Old a D);apply Early.
destruct D as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
- split;[split;[|exact(proj2 New)]|exact Fields].
destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & stackTop & Facts).
split;[unfold active_child;rewrite(Keys (strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys (strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys (strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,stackTop;rewrite (Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys (strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys (strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
Qed.

Import Qckv Qny QJ QpV Qc6 Qct QrZ QaG QlX QK9 QsD QbC.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem beacon_owned_dispatch root(start s u t:state 64 F) kind child parent previous rec r hi:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->active_child u parent ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
has_word u(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch u ->
hi+32<dimword 64 ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->reached root start p u ->
evaluate(p,u)=(None,v) ->selected_output_range v scratchStart hi) ->

w2n child+280<=w2n parent ->
(forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log u parent P /\repayment_union_sites u P) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run.
exact(beacon_suspended_dispatch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
root start s u t kind child parent previous rec r hi Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View
Pl Bo Gu K NC At High Range
(fun c _ Succ=>beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Above Name Active Pl Bo Gu Sites Succ) Flow Run).
Qed.
End Dispatch.
End Q42.

Module Q2z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN QQ QU QZ QY Qmc Qdh Qaq QJE Q1c QtK QKt.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QanR QTk Qo6 QYl Qqb QagE QahW Q21 QMO Q4Z Qw8 QUY Q22 Qdh Qbs.
Import Q42 QbE Qab Qhl QiZ QtT QMx Qip.
Definition log_above {F}(u:state 64 F)parent(fence:word 64):=
forall l data,gas_cell u parent 88=panSem.Word l ->gas_cell u l 0=panSem.Word data ->w2n fence<=w2n data.

Theorem protected_success_sites {F}(u:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall Extra P:word 64 ->Prop,
(forall a,P a ->beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence a \/Extra a) ->
(forall a,Extra a ->w2n a+8<=w2n hp) ->
(forall l data cap,gas_cell u parent 88=panSem.Word l ->gas_cell u l 0=panSem.Word data ->
gas_cell u l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->
forall a,Extra a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
(forall b len,relocated_segment u parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a) ->
owned_merge_log u parent P /\repayment_union_sites u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L Extra P Sub BoundX LogX RelX.
pose proof(proj1 L)as(Ptr & _ & Limit & _ & _ & FM & MF & FH & _).
assert(High:w2n hp<=scratchStart)by exact Limit.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
split.
- destruct(Logs u eq_refl hp old fresh warm L)as(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & Apart).
pose proof(Floor l data Slot(proj1 Vec))as Bound.
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a Pa B;destruct(Sub a Pa)as[[A|A]|X];[exact(Apart a A B)| |].
2:{ specialize(BoundX a X);destruct B as[(i & J & ->)|Span].
- rewrite frame_slot_offset in BoundX by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- destruct(LogX l data cap Slot (proj1 Vec)(proj2(proj2 Vec)) ltac:(pose proof(w2n_lt l);lia)ltac:(lia)a X);lia. }
destruct B as[(i & J & ->)|Span];[rewrite frame_slot_offset in A by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia)|];lia.
- pose proof(pair_owned u parent previous(full_pair u parent previous Pk))as Own0.
destruct Pk as(tab & kk & nn & oo & cc & sz & st & Htab & _).
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
set(Q:=fun a=>lookup_layout_cell bs tx msg((old++fresh)++warm)a \/(w2n a+8<=w2n fence \/Extra a)).
assert(Below:forall a,Q a ->w2n a+8<=w2n hp).
{ intros a [A|[A|A]];[exact(lookup_layout_below u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 L)a A)|lia|exact(BoundX a A)]. }
assert(Incl:forall a,P a ->Q a \/w2n parent<=w2n a).
{ intros a Pa;destruct(Sub a Pa)as[[[[Read|(i & J & ->)]| ->]|Early]|X];[left;now left| | |left;right;now left|left;right;now right];right.
- assert(i<=232)by(unfold success_parent_fields in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Arr:forall keys nodes ord cap size stride,deletion_ready u tab keys nodes ord cap size stride ->
forall ns,gas_cell u tab 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,Q a ->deletion_arrays_clear u tab stride a).
{ intros keys nodes ord cap size stride Ready ns N40 Heap a [A|A].
- exact(pop_reserved_clear u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride Ready ns N40 Heap a A).
- refine(heap_ready_clear u tab keys nodes ord cap size stride a Ready _ ns N40 Heap).
intros k o c K O Cap Small KO.
assert(Seg:relocated_segment u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact Htab|split;[exact K|split;[exact N40|split;[exact O|split;[exact Cap|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct A as[A|X];[|destruct(RelX _ _ Seg a X);[left|right];lia].
destruct C as(owns & Rt & Res);destruct(Res parent previous In _ _ Seg);left;lia. }
assert(D0:QagE.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(owned_sites_from_loop u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(owned_packet_parts u u parent Own0 eq_refl eq_refl (fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(refund_obligation2 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A;exact(Arr keys nodes ord cap size stride R ns Ns Lo a(or_introl A)). }
intros en dst src At D S;right;left.
destruct(deletion_destination u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(union_entry_floor u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab keys nodes ord cap size stride).
{ refine(bounded_deletion_frame u en tab keys nodes ord cap size stride R(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
assert(Fields:forall i,i<88 ->gas_cell en tab i=gas_cell u tab i).
{ destruct Order as(_ & _ & _ & _ & Top).
intros i Off;unfold gas_cell;rewrite Mem2;apply Keep;left;rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia);lia. }
apply(setters_from_preservation en tab _ _ Incl).
refine(deletion_setters_banded en tab keys nodes ord cap size stride parent Q(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+ intros a A;specialize(Below a A);lia.
+ refine(low_setter_from_arrays en tab keys nodes ord cap size stride Q(path_mapped _ _ _ _ Mu At)D Re _ _).
* intros a A;specialize(Below a A);exists stop;split;[exact Ptr'|lia].
* intros x Hit a A;specialize(Below a A).
refine(union_setter_arrays en x tab keys nodes ord cap size stride a(path_mapped _ _ _ _ Mu At)D Re _ _ Hit).
-- exists stop;split;[exact Ptr'|lia].
-- apply(initial_deletion_arrays en tab keys nodes ord cap size stride parent a Re Order);[lia|].
intros ns N LowNode ks nd os c K32 N40 O48 C80 SmallCap.
rewrite Fields in N,K32,N40,O48,C80 by lia.
exact(Arr keys nodes ord cap size stride R ns N LowNode a A ks nd os c K32 N40 O48 C80 SmallCap).
Qed.

Theorem beacon_success_sites {F}(u:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log u parent P /\repayment_union_sites u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L P.
refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L (fun _=>False) P _ _ _ _).
- intros a A;now left.
- intros a [].
- intros l d c S D K Sm H a [].
- intros b len Seg a [].
Qed.
End Q2z.

Module QF5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN QZ QY Qaq Q1c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QMO.
Import Qhl Qip.
Import Q2z QaQ Qar QbK Qa2 Qfu Q4f QaH.
Lemma equal_memory_rows {F}(s t:state 64 F)hp top base specs xs ys:
memory t=memory s ->
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row t base)specs ys ->
(forall r,List.In r xs ->reusable_instance_ready s hp r) ->(forall r,List.In r ys ->reusable_instance_ready t top r) ->xs=ys.
Proof.
intros Mem X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
lazymatch goal with Other:represents_block_row t base spec ?peer|-_=>
assert(E:r=peer)by(
assert(A:table_address r=table_address peer)by(
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);unfold gas_cell in A,B;rewrite Mem in B;congruence);
rewrite <-(read_reusable_instance s hp r (Rx r (or_introl eq_refl))),
<-(read_reusable_instance t top peer (Ry peer (or_introl eq_refl))),A;
unfold read_table_instance,read_table_word,gas_cell;now rewrite Mem);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Definition reserved_log {F}(s:state 64 F)bs tx msg fence first parent:=
forall l data cap,gas_cell s parent 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->
w2n msg+176<=w2n data /\exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap).

Lemma reserved_log_facts {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent previous:
frame_record parent ->full_packet s parent previous ->w2n fence<=w2n msg ->w2n fence<=scratchStart ->
reserved_log s bs tx msg fence first parent ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first /\log_above s parent fence.
Proof.
intros Fr(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _) FM FS Res.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Res l data cap Slot (proj1 Vec) (proj2(proj2 Vec)) Small).
split.
2:{ intros l' data' S D;rewrite Slot in S;injection S as <-;rewrite(proj1 Vec)in D;injection D as <-.
destruct(N.lt_ge_cases(w2n data)scratchStart);[destruct(Res ltac:(lia))|];lia. }
intros u Mem hp old fresh warm Lay.
exists l,data,count,cap;split;[unfold gas_cell;rewrite Mem;exact Slot|split;[unfold vector_words,gas_cell;rewrite Mem;exact Vec|]].
refine(conj Low(conj Top(conj Pos(conj Fit(conj Gap _))))).
pose proof(proj1 Lay)as(Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd).
assert(Lim:w2n hp<=scratchStart)by exact Hi.
intros a A D.
pose proof(parent_log_band u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent(proj1 Lay)Fr a A)as Band.
destruct D as[(i & J & ->)|Span].
- rewrite frame_slot_offset in Band by(cbn in J;pose proof(w2n_lt parent);intuition lia).
cbn in J;intuition lia.
- assert(Ha:w2n a+8<=w2n hp)by lia.
destruct(Res ltac:(lia))as(Above & owns & Rt & O).
destruct(reserved_lookup_apart s bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows u s hp h bs _ _ _ (eq_sym Mem) L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows u s hp h tx _ _ _ (eq_sym Mem) L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows u s hp h msg _ _ _ (eq_sym Mem) L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
pose proof Fr as(Pf & Roof & _).
destruct A as[[Read|(i & J & ->)]| ->].
+ specialize(Apart a Read);lia.
+ assert(i<=232)by(unfold success_parent_fields in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite frame_slot_offset in Ha by(pose proof(w2n_lt parent);change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite frame_slot_offset in Ha by(change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QF5.

Module Qdhi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QT.
Open Scope N_scope.
Import Qad.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Import QiL QaE.
Import Qq6.
Import Qdh Qaw.
Import QaH.
Import QpF Qbi QEg QnM Qae.
Theorem floored_merge_frame {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,lookup_layout_cell bs tx msg (L++(old++fresh)++warm) a \/w2n a+8<=w2n fence ->memory t a=memory s a) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Lay Pt Al Span After Dom Byt Keys Keep.
pose proof Lay as(_ & _ & _ & _ & TxF & _).
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span
(Keys _ ltac:(do 4 right;now left))(Keys _ ltac:(do 3 right;now left)) Dom Byt).
intros a A;apply Keep;left;destruct A as[A|[A|[A|(r & b & len & I & Sg & C)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|auto]. }
refine(floored_cold_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Live Lay Layt(proj1 Span)After Dom Byt Keys _ _ _).
- intros a [A B];apply Keep;right;lia.
- intros a [A B];apply Keep;right;lia.
- intro Ext;destruct(Ext hp old fresh warm Lay)as(Gr & Ne);split.
2:{ intros r I b len a Sg C;apply Keep;left;right;right;right;exists r,b,len;split;[|auto].
apply in_app_or in I;apply in_or_app;destruct I;[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End Qdhi.

Module QcPs.
Import Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN QT QQ QU QZ QaK Qdh QaG Qaq QasJ QEP Qnu Qa26 QtK QKt QaW.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QpF Qdhi QqI Qac Qad Qq6 QaE QJ.
Definition merge_protected bs tx msg items (parent fence:word 64):footprint:=
fun a=>(lookup_layout_cell bs tx msg items a \/ w2n a+8<=w2n fence) \/a=(parent+n2w 88)%w.

Theorem floored_success_body {F}(caller s t:state 64 F) child parent rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
let R:=merge_protected bs tx msg (L++(old++fresh)++warm)parent fence in
mapped caller ->state_frame s=state_frame caller ->
reached incorporate_success_call caller(function_body guestFn_incorporate_child_on_success)s ->
frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
owned_merge_log s parent R ->repayment_union_sites caller R ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros R M Same Visit Fr Gap Ev Ch After Live Lay Own Union E.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof Lay as(Ptr & Al & Limit & Bs & Tx & FM & MF & FH & _).
pose proof Live as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
assert(Low:forall a,lookup_layout_cell bs tx msg (L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->w2n a+8<=w2n hp).
{ intros a [[[A B]|[[A B]|[[A B]|(r & b & len & I & Sg & A & B)]]]|C];try lia.
pose proof(ready_segments_below s hp r b len(proj1(proj1 Gr r I))Sg);lia. }
pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B| ->];[left;now apply Low|right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [B| ->].
2:{ split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
specialize(Low a B).
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
assert(Gl:globals s=globals caller)by exact(f_equal (@globals 64 F)Same).
assert(Evc:active_child caller parent)by(unfold active_child;now rewrite <-Gl).
assert(Pc:heap_ptr_at caller hp)by(unfold heap_ptr_at;now rewrite <-Gl).
pose proof(success_body_owned_log_frame caller s t parent child hp rv R M Visit Fr Gap Evc Ev Ch Pc Limit Band (or_intror eq_refl) Away Own Union E)as All.
destruct(checked_success_heap_growth (function_body guestFn_incorporate_child_on_success) s t hp _
ltac:(vm_compute;reflexivity) Ms Ptr Al Limit E Logic.I)as(top & Pt & At & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byt & _).
refine(floored_merge_frame s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp top old fresh warm L
Live Lay Pt At Span After Dom Byt _ (fun a B=>All a(or_introl B))).
intros k I;exact(full_globals_sound k _ (preserves_key_sound k 12)(function_body guestFn_incorporate_child_on_success)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 Ms) E).
Qed.
End QcPs.

Module QyY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN QQ QU QY Qmc Qdh Qaq QJE QtK QKt.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qdh.
Import Qhl QiZ Qip.
Import Q2z QF5 QpF QcPs Qar Qam QqI Qfu Qac Qad.
 
Definition packet_allocations {F}(x:state 64 F)parent b len:=
relocated_segment x parent b len \/
exists l cap,gas_cell x parent 88=panSem.Word l /\gas_cell x l 0=panSem.Word b /\
gas_cell x l 16=panSem.Word(n2w cap) /\cap<dimword 64 /\w2n b<scratchStart /\len=8*cap.

Theorem packet_merge_sites {F}(x s:state 64 F) child parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
mapped x ->state_frame s=state_frame x ->
frame_record parent ->w2n child+280<=w2n parent ->has_word x(strlit "child")child ->
indexed_stack_state x parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain x bs tx msg fence first [(parent,previous)] ->full_packet x parent previous ->
reserved_log x bs tx msg fence first parent ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->apart_from(packet_allocations x parent)r) ->
exists hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
let R:=merge_protected bs tx msg (L++(old++fresh)++warm)parent fence in
owned_merge_log s parent R /\repayment_union_sites x R.
Proof.
intros M Same Fr Gap Ch I C Full Logs (prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _) Apart.
destruct(lookup_layout_exists x _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
assert(High:w2n hp<=scratchStart)by exact Limit.
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent previous Fr Full FM ltac:(lia) Logs)as(Own & Floor).
assert(Mem:memory s=memory x)by exact(f_equal (@memory 64 F)Same).
assert(Gl:globals s=globals x)by exact(f_equal (@globals 64 F)Same).
assert(New:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame x s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm (proj1 Lay)
_ Al (conj(N.le_refl _)Limit) _ _ (f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same) _).
- unfold heap_ptr_at;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem. }
exists hp,old,fresh,warm;split;[exact New|].
set(Extra:=fun a=>exists r b len,List.In r L /\instance_segments r b len /\contained_word b len a).
assert(Clear:forall b len,packet_allocations x parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
{ intros b len Seg a(r & c & k & J & Sg & A & B);destruct(Apart r J b len c k Seg Sg);lia. }
set(R:=merge_protected bs tx msg (L++(old++fresh)++warm)parent fence).
enough(Both:owned_merge_log x parent R /\repayment_union_sites x R).
{ split;[unfold owned_merge_log,vector_words,gas_cell;rewrite Mem;exact(proj1 Both)|exact(proj2 Both)]. }
refine(protected_success_sites x child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
C (or_introl eq_refl) Full M Fr Gap Ch I Own Floor hp old fresh warm Lay Extra R _ _ _ _).
- intros a [[B|B]|B];[|left;now right|left;left;now right].
destruct B as[B|[B|[B|(r & b & len & J & Sg & A)]]].
+ left;left;left;left;now left.
+ left;left;left;left;right;now left.
+ left;left;left;left;right;right;now left.
+ apply in_app_or in J as[J|J];[right;exists r,b,len;auto|].
left;left;left;left;right;right;right;exists r,b,len;auto.
- intros a(r & b & len & J & Sg & A & B).
pose proof(proj1(Ext hp old fresh warm New))as Gr.
pose proof(ready_segments_below s hp r b len(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Sg);lia.
- intros l d cap Slot D K Sm H;apply Clear;right;exists l,cap;auto 8.
- intros b len Seg;apply Clear;now left.
Qed.
End QyY.

Module QaTI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QY QyY QZ Qaq Qip QbO Qo6 Qhl QN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.


Import ListNotations.

Import QaK.

Definition log_capacity_ok {F}(s:state 64 F):Prop:=
forall ev,active_child s ev ->forall l data,gas_cell s ev 88=panSem.Word l ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 16<>panSem.Word(n2w 1).

Lemma capacity_headers {F}(a out:state 64 F) ev rec:
active_child a ev ->(forall e,active_child out e ->e=ev) ->
log_capacity_ok a ->frame_record ev ->full_packet a ev rec ->
(forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
log_capacity_ok out.
Proof.
intros Active Unique Big (Pf & Roof & _) Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply frame_slot_offset;lia).
intros e E q b P D Z;rewrite(Unique e E)in P.
unfold gas_cell in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold gas_cell in Slot;rewrite Slot in P;injection P as <-.
assert(Header:forall i,List.In i [0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exact(Big ev Active v b Slot D Z).
Qed.
End QaTI.

Module QOU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfs Qa0 Q1F.
Import Qfz Qb1 QdW.
Import Qc4 QdN Qac.
Import QcV Qau.

 
Definition system_call_entry {F}args(b en:state 64 F):=
exists vs body ls rt,extra.OPT_MMAP(eval b)args=Some vs /\lookup_code(code b)(strlit "process_unchecked_system_transaction")vs=Some(body,(ls,rt)) /\en=set_locals ls(dec_clock b).
Lemma system_call_entry_unique {F}args(b e1 e2:state 64 F):system_call_entry args b e1 ->system_call_entry args b e2 ->e1=e2.
Proof. intros(v1 & b1 & l1 & r1 & A1 & L1 & ->)(v2 & b2 & l2 & r2 & A2 & L2 & ->);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as <- <- <-;reflexivity. Qed.

Theorem direct_system_entry_canon {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en /\state_frame en=state_frame b /\system_call_entry args b en /\(en=sys \/after_system_return args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)]].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached (Seq call q) b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|]].
right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]].
Qed.

Import Qc4 QaP Qb1.
 
End QOU.

Module QgQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Import Qvv.
Import QB3 Qk4.
Import Quq Qok QsI.
Import QrZ QbS QaC QfH Qcm Qlu Qcu QwD Qca Qbz.
Import Qnw QCT Qfr Qc5 Qa6.
Import QHM Qv7 QnN.
Import Qi0 Qnk Qdo QqU Qj4 QbD QcW Qjy Qff QEw QFx.
Import QhB Qqi Qij Qdy Qai QeD Qb3 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.
Import QxI Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdM Qnw Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import asm.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.
Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgR QaM QfG.
Import alignment.


Import QlX Qcm.
Import QwA QjA QlA QbG Qnd.
Import Qc1.

Import QId QI0 QdM Qt8 QjJ QaK QeO.
Import QED QNX Qvv Q3d QMM Qmt QjL QiW Qbf Qfr.
Import QqX Qg1 Qd8 Qcs Qel QdU QbC QaB Qba Qmc Qyn.
Import QK9.
Import QNE QtN QsD Qny Q3U Ql7.
Import QIL Qbo Qnu QZl.
Import Q5N QK4 Q5p QP9 QLQ Qwe QMT Q5w Qvg Qug Qm1.
Import QgK QRE.
Import QpV QPC Q5x Qf1 QZy.

Import QEv.
Import Qm8 Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau Qfn QrD.
Import Qll Qr1 Qb7 Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwx QEC.
Import QJl QGX.
Import QIa Qic.
Import QW9.

Import QJp.

Import QkF Quz Qct.
Open Scope N_scope.

 
Fixpoint parked_buffers (m:QFr.repair_memory)(upper:word 64)(fs:list(word 64*word 64)):bool:=
match fs with
|(c,rc)::rest=>
match rest with
|(p,rp)::_=>let mark:=load_table m rc 56 in
(scratchStart<=?w2n(load_table m p 24)) && (w2n(load_table m p 32)<=?w2n(load_table m p 40)) &&
(w2n(load_table m p 24)+w2n(load_table m p 40)<=?w2n mark) && (w2n mark<=?w2n upper) &&
parked_buffers m mark rest
|[]=>true
end
|[]=>true
end.

Lemma parked_buffers_mono m u u' fs:parked_buffers m u fs=true ->w2n u<=w2n u' ->parked_buffers m u' fs=true.
Proof.
destruct fs as[|(c,rc)rest];[auto|];cbn[parked_buffers].
destruct rest as[|(p,rp)rest'];[auto|].
rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A & B) & C) & D) & E)Le;repeat split;try assumption;lia.
Qed.

 
Fixpoint parked_buffer_cells(fs:list(word 64*word 64))(a:word 64):Prop:=
match fs with
|(c,rc)::rest=>
match rest with
|(p,rp)::_=>a=(rc+n2w 56)%w \/a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells rest a
|[]=>False
end
|[]=>False
end.

Lemma parked_buffers_frame(m m':QFr.repair_memory)u fs:
(forall a,parked_buffer_cells fs a ->m' a=m a) ->parked_buffers m u fs=true ->parked_buffers m' u fs=true.
Proof.
revert u;induction fs as[|(c,rc)rest IH];intros u Keep;[auto|].
destruct rest as[|(p,rp)rest'];[auto|].
cbn[parked_buffers].
unfold load_table in *;rewrite !Keep by(cbn;tauto).
rewrite !Bool.andb_true_iff;intros(H & Rest);split;[exact H|].
apply IH;[intros a A;apply Keep;cbn;tauto|exact Rest].
Qed.

 
Lemma parked_buffers_pop m u c rc p rp rest:
parked_buffers m u((c,rc)::(p,rp)::rest)=true ->
let mark:=load_table m rc 56 in
scratchStart<=w2n(load_table m p 24) /\w2n(load_table m p 32)<=w2n(load_table m p 40) /\
w2n(load_table m p 24)+w2n(load_table m p 40)<=w2n mark /\w2n mark<=w2n u /\parked_buffers m mark((p,rp)::rest)=true.
Proof.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A & B) & C) & D) & E);auto.
Qed.

 
Definition banked_buffer_head {F}(start s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\nested_frames root stack((ev,rec)::tail) /\
spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack /\parked_banks(memory s)tail=true /\
placed_frame_buffer s ev /\
exists fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory s)fp((ev,rec)::tail)=true.

Lemma banked_buffer_launch {F}(start s:state 64 F):banked_buffer_head start s ->banked_launch_head start s.
Proof. intros(ev & rec & tail & root & stack & S & N & C & L & B & _);exists ev,rec,tail,root,stack;auto. Qed.

 
Lemma parked_parent_placed {F}(s:state 64 F)fp c rc p rp rest:
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->placed_frame_buffer s p.
Proof.
intros Fp Chk;destruct(parked_buffers_pop _ _ _ _ _ _ _ Chk)as(A & B & C & D & _).
exists fp;split;[exact Fp|split;[exact A|split;[exact B|lia]]].
Qed.

 
Lemma parked_parent_restored {F}(s t:state 64 F)fp c rc p rp rest:
parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory s)rc 56)) ->
(forall a,a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells((p,rp)::rest)a ->memory t a=memory s a) ->
placed_frame_buffer t p /\
exists fp',FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\parked_buffers(memory t)fp'((p,rp)::rest)=true.
Proof.
intros Chk Fp Keep;destruct(parked_buffers_pop _ _ _ _ _ _ _ Chk)as(A & B & C & D & E).
assert(L:forall i,i=24 \/i=32 \/i=40 ->load_table(memory t)p i=load_table(memory s)p i).
{ intros i I;unfold load_table;rewrite Keep;[reflexivity|destruct I as[->|[->| ->]];tauto]. }
split.
- exists(load_table(memory s)rc 56);split;[exact Fp|];rewrite !L by tauto;split;[exact A|split;[exact B|exact C]].
- exists(load_table(memory s)rc 56);split;[exact Fp|].
apply(parked_buffers_frame(memory s)(memory t));[intros a Ca;apply Keep;tauto|exact E].
Qed.

 



 



Import QcY QP5 Qk1 QJj Qzn.
Import Qg8.
Import QaB.
Import QSV Qj8 QLO.

Import QUn QaN.
Import QT QN QU QY QSa Qat QK8 QIX QT1 QaC QaI Qkc Qaj QQ Qa6 Qaq QZ.
Import QHe QUO QTh QbL QbV Qca QQh QP6 Qd6 ProtectedGlobal QaW Qac.
Import QB6 QCN Qsz.
Import QQu QtT.
Import ffi.
Import QvA Qb5 QrM.
Import Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QpO Qc0.
Import QvS.
Import QvT.
Import QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH.
Import Qdm QQ QBL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac.
Import QpP QoA.
Import QaS Qco Qau QeW Qbs Qaf QG.
Import Qak Qao.
Import Qah Qcm Qbo QbG Qbt Qan Qa4.
Import QeS QrK Qoe Qck Qx7 QmT.
Import QoU QRP QFs.
Import QaC QcY QhG Qca QbL QbS QTU.
Import QB6 QCN QUx QK8 Qkc.
Import QVg Qax QaN Qlp.
Import QQu QUZ Qw8 QtT Qsz QRF QbE.
Import QVu QTk QQj QFC QLO Qwk QtK QFH QaG Qfu Qad.
Import Qo6 QTl Qqb.
Import Qa6.
Import Qk4 Qj6.
Import Qeg QID QKh Qcu.
Import QmQ QgU.
Import QrZ Qnw QMR QM8.
Import QKs QNd QKk QnN QuQ Qv7.
Import QqU Qks QjF QcW QrS QbD Qff Qbz.
Import QwD Qj4 QbM.
Import Ql3 Qi0 QhB Qnk.

Lemma parked_buffer_cells_shape fs a:parked_buffer_cells fs a ->
(exists c rc,List.In(c,rc)fs /\a=(rc+n2w 56)%w) \/(exists p r i,List.In(p,r)(List.tl fs) /\(i=24 \/i=32 \/i=40) /\a=(p+n2w i)%w).
Proof.
induction fs as[|(c,rc)rest IH];[intros[]|].
destruct rest as[|(p,r)rest'];[intros[]|].
intros[A|[A|[A|[A|More]]]].
- left;exists c,rc;split;[left;reflexivity|exact A].
- right;exists p,r,24;split;[left;reflexivity|split;[left;reflexivity|exact A]].
- right;exists p,r,32;split;[left;reflexivity|split;[right;left;reflexivity|exact A]].
- right;exists p,r,40;split;[left;reflexivity|split;[right;right;reflexivity|exact A]].
- destruct(IH More)as[(c' & rc' & I & E)|(p' & r' & i & I & Ii & E)];[left;exists c',rc';split;[right;exact I|exact E]|].
right;exists p',r',i;split;[|exact(conj Ii E)].
cbn[List.tl]in I|-*;destruct rest' as[|q rest''];[destruct I|right;exact I].
Qed.

 
Lemma parked_buffer_cells_observed root stack ev rec tail a:
nested_frames root stack((ev,rec)::tail) ->parked_buffer_cells((ev,rec)::tail)a ->observed_link ev rec a.
Proof.
intros N C;destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Tail:forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r /\w2n r+104<=w2n p /\w2n p+280<=2965299200).
{ intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Hr & Fp).
pose proof Fp as(_ & Rp & _);change scratchEnd with 2965299200 in Rp.
assert(G:w2n r+104<=w2n p).
{ clear -N I;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E I.
induction N as[ev0 root0 Frame0 Gap0|root0 stack0 parent prev tail0 child rec0 Old IH Frame0 Below Gap0];intros ev rec tail E I;
injection E as E1 E2 E3;subst;[destruct I|].
destruct I as[Eq|In];[injection Eq as <- <-;destruct(nested_frame_geometry _ _ _ Old)as((_ & Pg & _) & _);exact Pg|exact(IH parent prev tail0 eq_refl In)]. }
lia. }
assert(Off:forall b i,w2n b+i<dimword 64 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i B;apply frame_slot_offset;exact B).
destruct(parked_buffer_cells_shape _ _ C)as[(c & rc & [E|I] & ->)|(p & r & i & I & Ii & ->)].
- injection E as <- <-;split;[left;exists 56;split;[lia|reflexivity]|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail c rc I)as(H1 & H2 & H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail p r I)as(H1 & H2 & H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia.
Qed.

 
Lemma parked_buffers_observed {F}(s t:state 64 F)root stack ev rec tail u u':
nested_frames root stack((ev,rec)::tail) ->observed_equal s t ev rec ->w2n u<=w2n u' ->
parked_buffers(memory s)u((ev,rec)::tail)=true ->parked_buffers(memory t)u'((ev,rec)::tail)=true.
Proof.
intros N Obs Le Chk;apply(parked_buffers_mono _ u);[|exact Le].
apply(parked_buffers_frame(memory s));[|exact Chk].
intros a A;exact(Obs a(parked_buffer_cells_observed root stack ev rec tail a N A)).
Qed.
End QgQ.

Module QFI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Import Qvv.
Import QB3 Qk4.
Import Quq Qok QsI.
Import QrZ QbS QaC QfH Qcm Qlu Qcu QwD Qca Qbz.
Import Qnw QCT Qfr Qc5 Qa6.
Import QHM Qv7 QnN.
Import Qi0 Qnk Qdo QqU Qj4 QbD QcW Qjy Qff QEw QFx.
Import QhB Qqi Qij Qdy Qai QeD Qb3 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.
Import QxI Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdM Qnw Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import asm.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.
Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgR QaM QfG.
Import alignment.


Import QlX Qcm.
Import QwA QjA QlA QbG Qnd.
Import Qc1.

Import QId QI0 QdM Qt8 QjJ QeO.
Import QED QNX Qvv Q3d QMM QjL Qfr.
Import QqX Qg1 Qcs Qel QbC Qba Qmc Qyn.
Import QK9.
Import QNE QtN QsD Qny Q3U Ql7.
Import QIL Qbo Qnu QZl.
Import Q5N QK4 Q5p QP9 QLQ Qwe QMT Q5w Qvg Qug Qm1.
Import QgK QRE.
Import QpV QPC Q5x Qf1 QZy.

Import QEv.

Import Qqj Qg0 Qa1.
Import QhG Qc0 QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qfn QrD.
Import Qll Qr1 Qb7 Qcc QuJ Qk1 Qa5 Qbs Qat QeC Qcv Qem QlT.
Import Qth.
Import Qu7 Qvu QvH QbE QdT Qft Qak Qg8 Qjn Qqe.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qbi Qbg QqE Qvl Qv6 Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp.
Import QrT.

Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qbt.
Import Qwx QEC.
Import QJl QGX.
Import QIa Qic.
Import QW9.

Import QJp.

Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import QDQ Qmt Qeg QgU QDn Qok Qrk QpI Qcu QaH.
Import Qkr.
Import Qx9 Qm8 QJ1 Qaj.
Import QB4 QT3.
Import QUd Qae.
Import QNF.
Import QeD Qai Qan Qax QdL.
Import QCU QJB.
Import QvL QWy Quz Qj4 QE5 QbM QeS QkF QBy QYu Qdy Qdm Qec QNT Q2G QPq Qxx Qv4 QRY Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxI Qks.
Import QTo Q2m Qss QbS Q63 Q6x Q6S QLS Q6T Q64.
Import QH1 QE1 Qql QiE.
Import Q0N Qxu QJi Qct.
Import QNh Qtw QaP.

Import QgQ QMU Qb3.

Open Scope N_scope.

 
Definition bb_live {F}(start x:state 64 F):=banked_buffer_head start x /\active_buffered_frame(dec_clock x).

 
Theorem bb_prefix_induction {F}(start head:state 64 F) cut:
bb_live start(QdL.initial_frames head) ->
(forall x y,Qb3.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->
bb_live start x ->bb_live start y) ->
forall x,Qb3.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->bb_live start x.
Proof.
intros Seed Step x Past;induction Past as[|x y Past IH On Run];intros Active Time;[exact Seed|].
pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock x))with(clock x-1)in Cl.
exact(Step x y Past On Run Active Time(IH On ltac:(lia))).
Qed.

Lemma bb_banked {F}(start x:state 64 F):bb_live start x ->banked_launch_head start x.
Proof. intros(B & _);exact(banked_buffer_launch start x B). Qed.



Import QiE.
Import QkF QxI Qi0.

 
Lemma bb_same_step {F}(start s t:state 64 F) k:
mapped s ->banked_buffer_head start s ->guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
(forall ev,active_child t ev ->placed_frame_buffer t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
(unplaced_iteration s t k ->banked_buffer_head start t) ->banked_buffer_head start t.
Proof.
intros M(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks & Buf & fp & Fp & Chk)Arena Run Work BufT Mono Rest.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(placed_step_observations s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)];[exact(Rest Other)|].
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(parked_banks_observed s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt.
pose proof Bt as(fp' & Fp' & _).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(parked_buffers_observed s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.

Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi QaB QY.
Import Qda Qaq QEL Qao.
Import QrH Qhb Qag QbS.
Import list.
Import QQ QyZ QGI QbL.
Import Qc1.
Import QlX QcY Qbo QbG Qnd.
Import Qxm Qsd.
Import Qj4 QKF QjA QwA.
Import QeW Qbc Qaa QbM Qbf QoA.
Import QmT Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QoZ QG QT QQ Qax QS8 Qxl QE4 QzI QKW.
Import QGP QwY Qb4 QEJ QtM QWv QJz QN.
Import QHV QrV Qr4 QHW.
Import QuY QA7.
Import QXA QRX QSm QzC Qph.
Import QYE Qyj.
Import QZw Q0g QJy QPy Qao.
Import QgF QZC Q0E QOy QIW.
Import QbM Qbf QpO QrM QY QcG QaF QdG QJ QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeP Qob QL9 QKQ.
Import Qdm Qf4 Qxp QIs QtW.
Import Qx7 QmT Q0h.
Import QeS QhB.

 
Lemma bb_live_of_head {F}(start x:state 64 F):banked_buffer_head start x ->bb_live start x.
Proof.
intros H;split;[exact H|].
destruct H as(ev & rec & tail & root & stack & Live & Nest & _ & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Live)|exact Buf]]].
Qed.

 
Lemma singleton_buffered {F}(start s:state 64 F):root_structure s ->allocated_launch_head start s ->
(forall ev,active_child s ev ->placed_frame_buffer s ev) ->banked_buffer_head start s.
Proof.
intros(p & r & E & R & Tag)(ev & rec & tail & root & stack & S & Nest & Ch & Launch)Buf.
destruct(proj1 S)as(Ev & Cur & _);unfold active_child in Ev;rewrite E in Ev;injection Ev as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
pose proof(Buf p E)as Bp;pose proof Bp as(fp & Fp & _).
exists p,r,[],root,stack;split;[exact S|split;[exact Nest|split;[exact Ch|split;[exact Launch|split;[reflexivity|split;[exact Bp|]]]]]].
exists fp;split;[exact Fp|reflexivity].
Qed.

Import QhK QRV Qqi QkF QH1 QuN QBy QcW QeS Qak Qav QhB Qxu QcZ QaP Qpk.
Import Q8B QOO.
Import QNh.

 
Definition bb_steps {F}(start:state 64 F) lower:=forall head x y j,
reached QG.entry_call start driver head ->driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->banked_buffer_head start y.

 
End QFI.

Module Q17.
Import QqI.
Import Qb1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK Qai QaS QN QT QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qak Qab.
Import QOU QaWr Qkv Qc4 QaP QFI Qpk QkF QdL QgQ Qct Qv4.
Import panLang.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Lemma canonical_driver_meter input ctxt s0 k b sys fin lower rv head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->system_call_entry beacon_args b sys ->
reached QG.entry_call start body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys driver head ->
exists n,reflected_potential 1 head=Some n /\ n<=30000002.
Proof.
intros D start Site Entry At U P Cut Run H.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(first_beacon_driver_entries input ctxt s0 k sys fin rv lower D At Run Cut U P)
as(b' & first & frame & rec & fee & n & B & R & Order & _ & _ & Entries).
assert(b'=b)by exact(unique_beacon_call_state start b' b (proj1 M) B Site);subst b'.
assert(first=sys).
{ destruct Order as[E|Before];[exact E|exfalso].
destruct beacon_call_shape as(S & A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")beacon_args)after_beacon)b body first)
by(rewrite <-A,<-S;exact R).
destruct(direct_system_entry_canon beacon_args after_beacon b first (path_mapped _ _ _ _ M Site) R')as(en & _ & _ & E & W).
assert(en=sys)by exact(system_call_entry_unique _ _ _ _ E Entry);subst en.
destruct W as[<-|(v & mid & t & Ev & _ & Cl & _ & Rs)];[lia|].
pose proof(path_clock_bound _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev);lia. }
subst first;destruct(Entries head H)as(_ & _ & Meter & Max & _);exists n;split;[exact Meter|lia].
Qed.

Lemma beacon_seed_buffer {F}(start head:state 64 F):
(exists n,reflected_potential 1 head=Some n /\ n<=30000002) ->
(forall ev,active_child head ev ->placed_frame_buffer head ev) ->
banked_launch_head start(initial_frames head) ->banked_buffer_head start(initial_frames head).
Proof.
intros(n & Pot & _) Buf B.
apply(singleton_buffered start(initial_frames head)(singleton_meter_structure head n Pot)(banked_head_allocated _ _ B)).
exact Buf.
Qed.

Import QIe Qip QaQ QY Qqi QMJ Quc Qhl QbD QZq Qo6 Qac Qaa.

 
Definition beacon_packet_fields {F}(head:state 64 F):=
forall ev rec,active_child head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
exists l,full_packet head ev rec /\bank_placement head ev rec l /\gas_cell head ev 88=panSem.Word l /\
(forall a,owned_packet_cell head ev a ->scratchStart<=w2n a) /\
gas_cell head l 16=panSem.Word(n2w 4) /\
(forall data,gas_cell head l 0=panSem.Word data ->scratchStart<=w2n data).

Theorem beacon_packet_seed input ctxt s0 k lower head bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->lower<=clock head ->
(exists n,reflected_potential 1 head=Some n /\ n<=30000002) ->
root_operand_placement head ->runtime_tables_owning head bs tx msg fence first owns ->
beacon_packet_fields head ->reserved_full_head start(initial_frames head) bs tx msg fence first.
Proof.
intros D start U P At Time (n & Credit & _) Place Rt Fields.
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(singleton_meter_structure head n Credit)as Root.
pose proof(singleton_banked start(initial_frames head)Root
(allocated_root_seed input ctxt s0 k lower head D Un Pn At ltac:(lia) Root Place))as B.
split.
- apply(root_full_head start(initial_frames head)Root B).
intros ev rec Ev Cur.
destruct B as(ev0 & rec0 & tail & root & stack & S & N & Ch & L & Pk).
pose proof S as((A0 & C0 & _) & _).
unfold active_child in A0,Ev;rewrite Ev in A0;injection A0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Fields ev rec Ev Cur)as(l & Ph & Pl & L88 & _).
assert(Mi:mapped(initial_frames head))by exact Mh.
destruct(packet_mg_transfer head(initial_frames head)ev rec eq_refl Mh Mi Ph)as(Pi & _).
exists l;split;[exact S|split;[split;[exact Pi|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Pl|exact L88]]].
- intros ev rec tail(E' & R' & Ch).
pose proof Root as(p & r & E & R & Tag).
assert(E2:FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))by exact E'.
assert(R2:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec))by exact R'.
rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
pose proof(chain_determined(initial_frames head)p r _ Ch _(spill_root(initial_frames head)p r Tag))as Eq;injection Eq as ->.
assert(Ri:runtime_tables_owning(initial_frames head)bs tx msg fence first owns).
{ apply(runtime_tables_heap_frame head(initial_frames head)bs tx msg fence first owns Rt eq_refl eq_refl);
intros;reflexivity. }
apply(reserved_scratch_frame (initial_frames head) bs tx msg fence first owns p r Ri).
destruct(Fields p r E R)as(l & _ & _ & _ & Scr & _);exact Scr.
Qed.
End Q17.

Module QbdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QN QbQf QbyF Qq6 QpF QoG Qar QbK QvM.
Open Scope N_scope.
Local Opaque guest_table evaluate.

 
Theorem floored_rows_meet {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R:
let Rows:=floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
Rows L ->Rows R ->
exists keep,Rows keep /\forall q,List.In q keep ->List.In q L /\List.In q R.
Proof.
intros Rows (prior & (rn & A) & Floor) (other & (rn' & B) & _).
destruct(intersect_storage s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L A)) (ex_intro _ rn'(ex_intro _ R B)))as(small & Meet & Spec).
destruct Meet as(m & all & Key & Cap & Dir & Hist & RM & OH & _).
destruct A as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct B as(_ & _ & _ & _ & _ & _ & Ext' & Cv').
destruct(registered_sublist small L)as(keep & I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj1(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+ intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
* intros q Hit;exact(Each q(Sub q Hit)).
* intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
* intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+ intros p Reg;destruct(Cv _ (proj1(proj1(Spec p)Reg)))as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;apply I in Hit as(J & Reg);split;[exact J|].
destruct(Cv' _ (proj2(proj1(Spec _)Reg)))as(r & K & Eq).
destruct RM as(hp & old & fresh & warm & Lay).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(proj1(proj1(Ext' hp old fresh warm Lay))r(in_or_app _ _ _(or_introl K))))as T.
now rewrite <-(reusable_address_unique s hp hp r q T Q Eq).
Qed.
End QbdM.
