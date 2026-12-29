From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0021 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0059 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0023 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0010 ProofBatch0045 ProofBatch0058 ProofBatch0034 ProofBatch0005 ProofBatch0032 ProofBatch0063 ProofBatch0040 ProofBatch0073 ProofBatch0019 ProofBatch0074 ProofBatch0065 ProofBatch0064 ProofBatch0072 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0029 ProofBatch0039 ProofBatch0068 ProofBatch0046 ProofBatch0042 ProofBatch0009 ProofBatch0020 ProofBatch0053 ProofBatch0001 ProofBatch0026 ProofBatch0049 ProofBatch0030 ProofBatch0043 ProofBatch0069 ProofBatch0051 ProofBatch0070 ProofBatch0061 ProofBatch0044 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0071 ProofBatch0067 ProofBatch0062 ProofBatch0060 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qb0E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW QaeV QsE QqL QdZ Qhw QaB Qsc Qa3.
Local Opaque Yi guestAst evaluate dispatcher.
 


 




Definition Yedg {F}(s:state 64 F)(hp:word 64):=exists stop,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord stop) /\
aligned 3 stop/\w2n hp<=w2n stop/\w2n stop<=w2n Yz.
 


Import Qaq QrX QaC QkU QaI Qxw QazM QGX Qd5 Qbj Qad.
 






 
End Qb0E.

Module Qb0F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QGX QQz Qxw QazM QOX Qe8 QcR QdP Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Local Opaque Yi guestAst evaluate.
Section Create.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Ms:mapped start.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Example create_facts:YeH(strlit "alloc")=true/\YeH(strlit "memcpy")=true/\
FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
 


 


End Create.






Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
 


Import QtB.
 










 


 






 
End Qb0F.

Module Qb0G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun Qvz QB8 QnW QvB Qci Qmy QZ Qar QgD QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QEE Qac QaA QbG Qcl Qbs Qbj QaR Qb9.

Import QJG Qbo QfV QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI.

Import QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML Qpq QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QQy Qjh Qzu QNw.
Import QQm Qcp QeP QajC QiH QFX QOy QgO FirstDirectRows Qb0D Qb0F Qxw QazO QLV Qas Qaq Qd5 Qb0C QIN Qb08 QaxI QCF QED QDy Qw2 QtN QiX QaI Qe8 QcR QdP Qbg Qe2 Qbw QaU QQ QkU QaC QrX QaH.
Local Opaque Yi guestAst evaluate.
 


 


Section Commit.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 














 


End Commit.
End Qb0G.

Module Qb0H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE.
Local Opaque Yi guestAst evaluate.
 




Import QazO QazN QOX Qas Qcp.
 


Import Qb03 Qkk QzD QeP QRu Qxw Qb0G Qb0D QaxI QiH QajC.
Example jdel_bs_keeps:forallb(Qah.entry_ok(strlit "bs")YeZl)(functions guestAst) &&Qah.keeps_key(strlit "bs")YeZl(Yh guestFn_jdel)=true.
Proof. vm_compute;reflexivity. Qed.
 
End Qb0H.

Module Qb0I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QtN Qac Qd5 QaA QbG Qcl Qbs Qbj QaR Qb9 QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QjI Qth QAZ QsF QKv QaO QK4 QFp QHU QpK Qpq.

Import QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE QazO QazN QOX Qas Qcp Qb03 Qkk QzD QeP QRu Qxw Qb0G Qb0D QaxI QiH QajC Qb0H QFX QP0 QoX QlP.
Local Opaque Yi guestAst evaluate.
 
Lemma Yedh {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f16 f24 f32 f48 f64,List.In f16 fresh/\List.In f24 fresh/\List.In f32 fresh/\List.In f48 fresh/\List.In f64 fresh/\
Yj s tx 16=Word(Yx f16) /\Yj s tx 24=Word(Yx f24) /\Yj s tx 32=Word(Yx f32) /\
Yj s tx 48=Word(Yx f48) /\Yj s tx 64=Word(Yx f64) /\
List.NoDup[Yx f16;Yx f24;Yx f32;Yx f48;Yx f64].
Proof.
intros Lay;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tl&_&_&ND&_).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YOz _ _ ND)as(ND1&_);destruct(YOz _ _ ND1)as(_&Nf).
cbn[List.map]in Nf.
exists y1,y2,y3,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R2))|split;[exact(proj2(proj1 R3))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]]]].
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst;
inversion Nf6 as[|a6 l6 N6 Nf7];subst.
repeat constructor;cbn;intro H;repeat destruct H as[H|H];try contradiction;
first[solve[apply N1;rewrite<-H;cbn;tauto]|solve[apply N2;rewrite<-H;cbn;tauto]|solve[apply N3;rewrite<-H;cbn;tauto]|solve[apply N5;rewrite<-H;cbn;tauto]].
Qed.
 
Lemma Yedi {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
Ygl w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In off[16;24;32;48;64] ->Yj w tx off=Word(Yx r0) ->Ybe w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_).
destruct(Yedh w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16&f24&f32&f48&f64&I16&I24&I32&I48&I64&S16&S24&S32&S48&S64&_).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];
[rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S24 in S;pose proof(Fi f24 I24)as If|rewrite S32 in S;pose proof(Fi f32 I32)as If
|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];
injection S as E;rewrite(Ya7 w hp hp r0 _ Rd(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
 
Theorem Yedj {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YtQ s tx log ->mapped s ->Yo s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n nj<YbE ->
(exists top z fin,evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yo z top/\
(forall outer,YaP s hp outer ->YkS s log(w2n nj)hp outer ->YkS z log(w2n nj+1)top outer) /\
Yxi s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\
code z=Yi/\Ya z(strlit "t")tab/\Ya z(strlit "key")key) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,w2n nj<YbE ->Yxi s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,Yo en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->YtQ en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After Ncap(top&z&fin&Ev&Frame&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&Cz&Tz&Kz)QEq DelStep.
pose proof Rs as(hq&_&_&_&Hq&Al&Lim&_&TxF&FM&MF&FH&_).
pose proof(Yc0 s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeXG s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YKV in Ev.
destruct(YaD(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1&A1&Rest).
destruct(YeZo z z1 nj Nz A1)as(Fz1&Lz1&Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m&Em&Er).
destruct(YbC _ _ z1 m None Em Logic.I)as(vs&p&ls&rt&v&u&Args&Lk&Run2&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz;rewrite Tz,Kz in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YeZp in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "t",One);(strlit "key",One)],[ValWord tab;ValWord key]))(dec_clock z1))in*.
assert(FrEn:Yl en=Yl(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YJ<=w2n tx)by exact After.
assert(OHen:YtQ en tx log).
{ refine(YeZk s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yl en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(YeZq en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:Yxi s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yo en top0/\aligned 3 top0/\w2n hp<=w2n top0<=w2n Yz).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yl en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(DelStep en u v Ncap OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Run2 Cu)as Qu.
destruct(YeYx _ _ _ _ Er)as(Mu&Gu&Du&Bu&_).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem Yedk {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
mapped start ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YtQ s tx log ->Yo s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->Q s ->
(forall(en u:state 64 F)v,w2n nj<YbE ->Yxi s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,Yo en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->YtQ en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K At Run Before After QEq Qs DelStep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Yc0 s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeZx root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as[Same|(top&z&fin&Site&Ev&Frame&Ncap&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&PA)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exact(QEq s t(f_equal fst Same)(f_equal snd Same)Dt Bt Qs).
- apply(Yedj Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret Rs OH Ms Hs Cn Fit Before After Ncap);[|exact QEq|exact DelStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in*;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)).
exact(conj T K).
Qed.
Import Qb03 Qkk QzD QeP QRu Qxw Qb0G Qb0D QaxI QiH QajC QazO QazN Qcp.
Lemma w2n_add_small(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intros B;rewrite<-(n2w_w2n a)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;exact B. Qed.
 
End Qb0I.

Module Qb0J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QazO QazN QLV Qaq Qd5 Qbj Qcp QiH QrX QaI QkU QaC QQ Qnw QazP Qb0I QP5 QQm QOX Qxw Qas QajC QeP Qoh.
Local Opaque Yi guestAst evaluate.
 
Definition Yedl {F}(s:state 64 F)(tx:word 64):=forall hp,Yo s hp ->exists r,Yj s tx 24=Word(Yx r) /\YaP s hp r.






 
Theorem marks_keep {F}(s t:state 64 F)tx hp stop:Yedl s tx ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->w2n tx+72<dimword 64 ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->
(forall r b len a,Yj s tx 24=Word(Yx r) ->YaP s hp r ->YZ r b len ->YB b len a ->memory t a=memory s a) ->
Yedl t tx.
Proof.
intros Mr H Pt Le D B Fit Ktx Kr hq Hq.
pose proof(Yc0 t stop hq Pt Hq)as Eq;subst hq.
destruct(Mr hp H)as(r&S&Tr);exists r;split.
- unfold Yj in*;rewrite Ktx;[exact S|].
unfold YB;rewrite(w2n_add_small tx 24 ltac:(lia));lia.
- apply(YWL t hp stop r);[|exact Le].
apply(Yep s t hp r Tr D B);intros b len cell Sg C;exact(Kr r b len cell S Tr Sg C).
Qed.
 


 


 
End Qb0J.

Module Qly.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QazO QazN QLV Qaq Qd5 Qbj Qcp QiH QrX QaI QkU QaC QQ Qnw QazP Qb0I QP5 QQm QOX Qxw Qas QajC QeP Qoh Qb0J.
Local Opaque Yi guestAst evaluate.
 
Definition YjK {F}(s:state 64 F)(base:word 64)(off:N):=forall hp,Yo s hp ->exists r,Yj s base off=Word(Yx r) /\YaP s hp r.
Definition Yedm {F}(s:state 64 F)(bs tx msg:word 64):=YjK s bs 72/\YjK s tx 24/\YjK s msg 152/\YjK s msg 160.


Lemma Yedn {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yj s bs 72=Word(Yx r0) ->Ybe s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&_&_&Gr&_).
unfold block_rows in Bl.
inversion Bl as[|a0 y0 l0 m0 R0 B1];subst;inversion B1 as[|a1 y1 l1 m1 R1 B2];subst;inversion B2 as[|a2 y2 l2 m2 R2 B3];subst;
inversion B3 as[|a3 y3 l3 m3 R3 B4];subst;inversion B4 as[|a4 y4 l4 m4 R4 B5];subst;inversion B5 as[|a5 y5 l5 m5 R5 B6];subst;
inversion B6 as[|a6 y6 l6 m6 R6 B7];subst;inversion B7;subst.
assert(I6:List.In y6((y0::y1::y2::y3::y4::y5::[y6]++fresh)++warm))by(cbn;tauto).
pose proof(proj2(proj1 R6))as S6;change(Yj s bs 72=Word(Yx y6))in S6;rewrite S6 in S;injection S as E0.
rewrite(Ya7 s hp hp r0 y6 Rd(proj1(proj1 Gr y6 I6))(eq_sym E0));exact I6.
Qed.
Lemma Yedo {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[152;160] ->
Yj s msg off=Word(Yx r0) ->Ybe s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay Io S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Wl&Gr&_).
unfold message_access_rows in Wl.
inversion Wl as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
assert(I0:List.In y0((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
assert(I1:List.In y1((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
cbn[List.In]in Io;destruct Io as[<-|[<-|[]]].
- pose proof(proj2(proj1 R0))as S0;change(Yj s msg 152=Word(Yx y0))in S0;rewrite S0 in S;injection S as E0.
rewrite(Ya7 s hp hp r0 y0 Rd(proj1(proj1 Gr y0 I0))(eq_sym E0));exact I0.
- pose proof(proj2(proj1 R1))as S1;change(Yj s msg 160=Word(Yx y1))in S1;rewrite S1 in S;injection S as E0.
rewrite(Ya7 s hp hp r0 y1 Rd(proj1(proj1 Gr y1 I1))(eq_sym E0));exact I1.
Qed.
 
Definition Yedp(bs tx msg:word 64):list(word 64*N*N):=[(bs,72,80);(tx,24,72);(msg,152,176);(msg,160,176)].
Lemma Yedq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm base off len r0:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In(base,off,len)(Yedp bs tx msg) ->
Yj s base off=Word(Yx r0) ->Ybe s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;cbn[Yedp List.In]in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as<- <- <-.
- exact(Yedn s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0 Lay S Rd).
- exact(Yedi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 24 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(Yedo s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 152 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(Yedo s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 160 r0 Lay ltac:(cbn;tauto)S Rd).
Qed.


 
Theorem Yedr {F}(s t:state 64 F)base off len hp stop:YjK s base off ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->off+8<=len ->w2n base+len<dimword 64 ->
(forall a,YB base len a ->memory t a=memory s a) ->
(forall r b l a,Yj s base off=Word(Yx r) ->YaP s hp r ->YZ r b l ->YB b l a ->memory t a=memory s a) ->
YjK t base off.
Proof.
intros Ls H Pt Le D B Lo Fit Kb Kr hq Hq.
pose proof(Yc0 t stop hq Pt Hq)as Eq;subst hq.
destruct(Ls hp H)as(r&S&Tr);exists r;split.
- unfold Yj in*;rewrite Kb;[exact S|].
unfold YB;rewrite(w2n_add_small base off ltac:(lia));lia.
- apply(YWL t hp stop r);[|exact Le].
apply(Yep s t hp r Tr D B);intros b l cell Sg C;exact(Kr r b l cell S Tr Sg C).
Qed.
 


 
End Qly.

Module Q5r.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN Q6H Qayz QazF.
Open Scope N_scope.
Import Qad QazG QCb QcC QbQ QcN QaH QZ Qbp.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
 
Theorem Yeds input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper tx log buf address fence first ak hpP,
reached body sys Ybf wrapper/\reached Ybf wrapper Ych process/\
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) /\lower<=clock mid/\
Ya process(strlit "msg")msg/\YgX process msg te/\
YaZ process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YMi process tx log address/\
Yan process msg 152 first/\Yan process msg 160 ak/\
Yd6 process first/\Yd6 process ak/\
Yo process hpP/\w2n msg+176<=w2n first/\w2n first+88<=w2n ak/\w2n ak+88<=w2n hpP.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yebu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&Fields) &JournalName&
CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YH7 start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Y8s input ctxt s0 k call msg lower D Full U P Time Msg)
as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd7t input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeN _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(Ye9 val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YebL wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(Yz5 call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)
as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y49 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YBY wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YOx wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y0h wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YgX process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
destruct(YczO input ctxt s0 k call msg lower D Full U P Time Msg)as(tab&ak&stop&S152&S160&WBase&WLow&WGap&Old&New).
assert(Etab:tab=first).
{ destruct S152 as(_&C1);destruct First as(_&C2);rewrite C1 in C2;injection C2 as E0;exact E0. }
subst tab.
destruct Old as(ks&ns&ord&half&_&_&EmptyAa&_).
destruct New as(Hstop&_& (AkLo&AkHi) & (ks2&ns2&ord2&half2&_&_&EmptyAk&_)).
destruct Prefix as[Hb Ha _ Sp _ _ Dom _ Keep].
assert(Ep:packet=stop).
{ change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Hb.
unfold Yo in Hstop;rewrite Hb in Hstop;injection Hstop as E0;exact E0. }
subst stop.
assert(Cell:forall off,off+8<=176 ->Yj process msg off=Yj call msg off).
{ intros off Lo0;unfold Yj;rewrite Keep;[reflexivity|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(Root:forall t,w2n t+88<=w2n packet ->Yd6 call t ->Yd6 process t).
{ intros t Fit0 E0;unfold Yd6,Yj in*;rewrite Keep;[exact E0|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
exists process,mid,frame,msg,te,wrapper,tx,log,buf,address,fence,first,ak,top.
split;[exact E|split;[exact Process|split;[exact Body|split;[|split;[exact Name|split;[exact Empty|split;[exact Pg|split;[exact W|split;[exact Preserved|]]]]]]]]].
- pose proof(YaO _ _ _ _ Process)as T0;rewrite R,Body in T0;cbn[snd]in T0.
rewrite system_tail_shape in Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(evaluate_clock _ _ _ _ Tail)as L0;change(clock last<=clock returned)in L0;lia.
- split;[exact FirstAtProcess|split;[split;[rewrite Dom;exact(proj1 S160)|unfold Yj in*;rewrite(Cell 160 ltac:(lia));exact(proj2 S160)]|]].
split;[exact(Root first ltac:(lia)EmptyAa)|split;[exact(Root ak ltac:(lia)EmptyAk)|]].
split;[exact Ha|split;[exact WLow|split;[exact WGap|lia]]].
Qed.
Import QazH Qfc QaA.
 


Import Qae Qdk Qa2 QaK QaL QgH Qb7 Qi3 Qg7 QaO Qak QbX QaB Qan8 Qag Qay QJ Qaa QcI QbD QaG.
Example child_tail_shapes:Yax=Seq panLang.Skip(Seq preparation prepared) /\
prepared=Seq panLang.Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq Yrz Ycg)) /\
FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)).
Proof. repeat split;vm_compute;reflexivity. Qed.
 
Theorem Yedt {F}(after t:state 64 F)ret rec:
code after=Yi ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Yax,after)=(Some(panSem.Return ret),t) ->
(exists r u,evaluate(preparation,after)=(Some r,u)) \/
exists t1 launch last,evaluate(preparation,after)=(None,t1) /\
reached Yax after Ycg launch/\evaluate(Ycg,launch)=(Some(panSem.Return ret),last) /\
(forall a,a<>(rec+n2w 24)%w ->memory launch a=memory t1 a) /\globals launch=globals t1/\memaddrs launch=memaddrs t1/\be launch=be t1.
Proof.
intros C Cur Run.
destruct child_tail_shapes as(Sh1&Sh2&Fsnap).
pose proof(eq_rect _(fun q=>reached Yax after q after)(reached_root Yax after)_ Sh1)as R0.
rewrite Sh1 in Run.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Run)as(a0&Skip0&Run1).
pose proof(reached_child _ _ _ _ _ _ R0(seq_right_run _ _ _ _ Skip0))as R1.
rewrite evaluate_eqn in Skip0;injection Skip0 as<-.
rewrite evaluate_eqn in Run1;cbn[evaluate_body]in Run1;rewrite fix_clock_evaluate in Run1.
destruct(evaluate(preparation,after))as[[r|]t1]eqn:Prep;[left;exists r,t1;reflexivity|right].
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Prep))as R2.
assert(Ct1:code t1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Prep)C).
assert(Cur1:FLOOKUP(globals t1)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(YMw after t1 C Prep _(or_intror eq_refl));exact Cur).
rewrite Sh2 in Run1;pose proof(eq_rect _(fun q=>reached Yax after q t1)R2 _ Sh2)as R2'.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Run1)as(a1&Skip1&Run2).
pose proof(reached_child _ _ _ _ _ _ R2'(seq_right_run _ _ _ _ Skip1))as R3.
rewrite evaluate_eqn in Skip1;injection Skip1 as<-.
destruct(Ydt2 _ _ _ _ _ t1 t ret Run2)as(b&ls&rt&v&mid&last&En&G&Edge&Tail&Et).
pose proof(reached_child _ _ _ _ _ _ R3(Yvb _ _ _ _ Edge))as R4.
destruct En as(vs&Args&L&_).
pose proof(Yo1 _ _ _ _ t1 t ret vs b ls rt v mid Run2 Args L G)as Shp.
destruct(Ye9 v Shp)as(w0&Ev0).
unfold lookup_code in L;rewrite Ct1,Fsnap in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals(FEMPTY|++ [])(dec_clock t1))mid _ Ct1 G)as Dm.
destruct(evaluate_invariants _ _ _ _ G)as(Dd&_&Bb&_).
lazymatch type of Tail with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Gn1:globals n1=globals t1)by exact(f_equal snd Dm).
assert(Mn1:memory n1=memory t1)by exact(f_equal fst Dm).
pose proof(fun Hf=>YaD _ _ n1 last ret Hf Tail)as RS;destruct(RS eq_refl)as(launch&St&Rest).
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ St))as R5.
assert(Ea:eval n1(Yfn(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydx;rewrite Gn1;exact Cur1).
assert(Ew:eval n1(Var Local(strlit "snapshot"))=Some(ValWord w0)).
{ unfold n1;cbn[eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[rewrite Ev0;reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(YbH _ _ _ _ _ _ Ea Ew St)as(_&_&Keep).
destruct(Ybj _ _ _ _ St)as(_&Gs).
destruct(evaluate_invariants _ _ _ _ St)as(Ds&_&Bs&_).
exists t1,launch,last;split;[reflexivity|split;[exact R5|split;[exact Rest|split;[|split;[|split]]]]].
- intros a Na;rewrite(Keep a Na),Mn1;reflexivity.
- rewrite Gs;exact Gn1.
- rewrite Ds;exact Dd.
- rewrite Bs;exact Bb.
Qed.

 
End Q5r.

Module Qb0K.
Import Qio Qbt Qb2 QY QdM QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC QgD QfZ Qb9 QcW Qas Qaq QaI Qbb QaA Qa5 QBa Qdj QfK.
Local Opaque Yi guestAst evaluate.
 
Definition YSo {F}(s t:state 64 F)(r:table_instance):=forall b len x,YZ r b len ->YB b len x ->memory t x=memory s x.
Lemma Yedu {F}(s:state 64 F)hp r:YaB s hp r ->YBH s(Yx r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_&_&_&Min&_&_&_&_&Shape).
assert(LH:exists pos next,YdE s tab ks ns ord pos size(8*lanes)(2*half) /\Ydf s tab(n2w 0)next(2*half)(8*lanes)).
{ destruct Shape as[(Lay&Head&_)|(pos&next& ((Lay&Head) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Head). }
destruct LH as(pos&next&Lay&Head).
destruct Lay as((HR&NR&OR) &KL&KN&P&W& (_&Len) & (_&Str) & (_&Keys) & (_&Nodes) &_& (_&Order)).
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YBH,YNP;cbn[Yx];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yz)with 2952790016 in OR.
assert(Bounds:size<dimword 64/\8*lanes<dimword 64/\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma Yedv {F}(s:state 64 F)hp h q r:YaB s hp q ->Ybe s h r ->Yx q=Yx r ->q=r.
Proof. intros A B E;rewrite<-(Yedu s hp q A),<-(YqK s h r B);now rewrite E. Qed.
 
Definition warm_member {F}(s:state 64 F)(msg:word 64)(r:table_instance):=exists off,(off=152 \/off=160) /\Yj s msg off=Word(Yx r).
 



 
Lemma Yedw(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small k)by lia;apply N.mod_small;exact H. Qed.
Lemma nodup_app_apart {A}(l1 l2:list A)a:List.NoDup(l1++l2) ->List.In a l1 ->List.In a l2 ->False.
Proof.
induction l1 as[|x l IH];cbn;[tauto|].
intros N I J;apply NoDup_cons_iff in N as[Nx Nl];destruct I as[<-|I];[apply Nx;apply in_or_app;right;exact J|exact(IH Nl I J)].
Qed.
Definition tracked {F}(s:state 64 F)msg r:=warm_member s msg r/\YBH s(Yx r)=r/\
w2n(Yx r)+88<=w2n(array_keys(table_arrays_at r)).
Lemma Yedx {F}(s:state 64 F)msg hp owns L warm r:
List.Forall2(YaR s msg)message_access_rows warm ->YdP s hp owns L ->(forall q,List.In q warm ->List.In q L) ->
tracked s msg r ->List.In r warm.
Proof.
intros Warm Group Sub((off&Off&Wslot) &Rd&_).
assert(Wm:exists q,List.In q warm/\Yx q=Yx r).
{ unfold message_access_rows in Warm.
inversion Warm as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
destruct Off as[->| ->].
- exists y0;split;[cbn;tauto|].
pose proof(proj2(proj1 R0))as S0;change(Yj s msg 152=Word(Yx y0))in S0;rewrite S0 in Wslot;injection Wslot as E0;exact E0.
- exists y1;split;[cbn;tauto|].
pose proof(proj2(proj1 R1))as S1;change(Yj s msg 160=Word(Yx y1))in S1;rewrite S1 in Wslot;injection Wslot as E0;exact E0. }
destruct Wm as(q&Iq&Eq).
pose proof(Yedu s hp q(proj1(proj1 Group q(Sub q Iq))))as Rq.
rewrite Eq,Rd in Rq;rewrite Rq;exact Iq.
Qed.
Lemma Yedy {F}(s t:state 64 F)msg r:
tracked s msg r ->YSo s t r ->(forall off,off=152 \/off=160 ->Yj t msg off=Yj s msg off) ->tracked t msg r.
Proof.
intros((off&Off&W) &Rd&Lo)Kept Msg.
split;[exists off;split;[exact Off|rewrite(Msg off Off);exact W]|split;[|exact Lo]].
assert(Cell:forall o,o+8<=88 ->Yj t(Yx r)o=Yj s(Yx r)o).
{ intros o Ho;unfold Yj;apply(Kept(Yx r)88);[unfold YZ,YJQ,YtE;left;split;reflexivity|].
pose proof(w2n_lt(array_keys(table_arrays_at r))).
unfold YB;rewrite Yedw by lia;lia. }
rewrite<-Rd at 2;unfold YBH,YNP;rewrite !Cell by lia;reflexivity.
Qed.
 
Theorem Yedz {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret r:
YaU s bs tx msg fence first owns ->List.In row(owner_rows o) ->o<>warm_fields ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
tracked s msg r ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YSo s t r.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)
Member NotWarm Slot M T K V Fit Query Tr Run.
pose proof(Yedx s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\List.In item(old++fresh) /\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |exfalso;exact(NotWarm eq_refl)].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|split;[apply in_or_app;left;apply in_or_app;right;left;reflexivity|exact Binding]].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|split;[apply in_or_app;right;apply in_or_app;right;left;reflexivity|exact Binding]]. }
destruct Sel as(pre&item&post&ListEq&Iitem& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Nw:Yx r<>Yx item).
{ intros E;rewrite map_app in Unique;apply(nodup_app_apart _ _(Yx r)Unique);[rewrite E;apply in_map;exact Iitem|apply in_map;exact Iw]. }
assert(IqG:List.In r(pre++item::post))by(rewrite<-ListEq;apply in_or_app;right;exact Iw).
rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(YczL s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Ir:List.In r(pre++post)).
{ apply in_app_or in IqG as[I|[E0|I]];[apply in_or_app;left;exact I|exfalso;apply Nw;rewrite E0;reflexivity|apply in_or_app;right;exact I]. }
intros b len x Sg C;apply(Keep b len x);[right;exists r;exact(conj Ir Sg)|exact C].
Qed.
End Qb0K.

Module Qb0L.
Import Qar Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2.
Import alignment.
Import Qcl QfZ Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK.

Import QeT Qfj QfK Qgf Qgb Qg0 Qdj Qi9 QBI QdM QcN Qgj QaG Qqr QpF Qlt QfB Qbo Qfl QvH Qve Qfk QiB QzI Qdn Qbf Q0d QLu Qbg QdI Qu0 QcI QbD QgB QMt QkZ Q85 QP4 QDZ Qvp Q5k Q8e Qa8 QIl QPZ QFb Qsm QiL QOg QacH QiW Qf8 QCr QYc QAn QMe Qxj QBs Qx1 QSJ Q7m Q5P QAI QacS.

Import Qaam Qb9 Qas QcW QgD Qeb Qno QbA Qbt QgG Qbc Qb0K.

 
Lemma Yee0 {F}(s t:state 64 F)msg r:memory t=memory s ->tracked s msg r ->tracked t msg r.
Proof. intros E;unfold tracked,warm_member,YBH,YNP,Yj;rewrite E;exact(fun T=>T). Qed.
Lemma Yee1 {F}(s:state 64 F)bs tx msg fence first owns r:
YaU s bs tx msg fence first owns ->tracked s msg r ->
exists hp,Yo s hp/\YaB s hp r/\Yav owns r.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Tr.
pose proof(Yedx s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
exists hp;split;[exact H|exact(proj1 Group r(in_or_app _ _ _(or_intror Iw)))].
Qed.
Lemma Yee2 {F}(s t:state 64 F)bs tx msg fence first owns r b0 len0:
YaU s bs tx msg fence first owns ->tracked s msg r ->owns b0 len0 ->
(forall a,w2n a+8<=w2n b0 \/w2n b0+len0<=w2n a ->memory t a=memory s a) ->YSo s t r.
Proof.
intros G Tr O Out;destruct(Yee1 s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;apply Out;destruct(Ap b0 len0 b len O Sg)as[L|L];unfold YB in C;[right|left];lia.
Qed.
Lemma Yee3 {F}(s t:state 64 F)bs tx msg fence first owns r:
YaU s bs tx msg fence first owns ->tracked s msg r ->owns(n2w 88)(w2n bs+80-88) ->
(forall hp,Yo s hp ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->YSo s t r.
Proof.
intros G Tr O Low;destruct(Yee1 s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Yda s hp r b len Rd Sg)as(Lo&Hi).
pose proof(proj1 Rd)as Base;unfold sourceBase in Base.
unfold YB in C;apply(Low hp H);destruct(Ap _ _ b len O Sg)as[L|L];change(w2n(n2w 88:word 64))with 88 in L;lia.
Qed.
Lemma Yee4 {F}(s t:state 64 F)msg r:
tracked s msg r ->YSo s t r ->w2n msg+176<=dimword 64 ->(forall a,YB msg 176 a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros Tr K Fit Msg;apply(Yedy s t msg r Tr K);intros off Off;destruct Off as[->| ->];unfold Yj;apply Msg;
unfold YB;rewrite Yedw by lia;lia.
Qed.
Lemma Yee5 {F}(s:state 64 F)bs tx msg fence first owns:
YaU s bs tx msg fence first owns ->w2n msg+176<=dimword 64/\w2n tx+72<=w2n msg.
Proof. intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&_);pose proof(w2n_lt first);lia. Qed.

Lemma Yee6 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)row key name r:
mapped s ->YaU s bs tx msg fence first owns ->
List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
tracked s msg r ->evaluate(YdX(record_offset row)name,s)=(None,t) ->YSo s t r.
Proof.
intros M G Member Key Fit Query Tr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row)name tx(Yx item)key(proj1 M)Ts Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaU en bs tx msg fence first owns)
by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(Yedz en fin bs tx msg fence first owns transaction_fields row(Yx item)key(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma Yee7 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)addr ret r:
mapped s ->YaU s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,Ycy addr 20 a ->exists b len,owns b len/\YB b len a) ->Ya s(strlit "addr")addr ->
tracked s msg r ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YSo s t r.
Proof.
intros M G Fit Query Addr Tr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaU en bs tx msg fence first owns)
by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(Yedz en fin bs tx msg fence first owns block_fields row(Yx item)addr(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma Yee8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:
mapped s ->YaU s bs tx msg fence first owns ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->tracked s msg r ->evaluate(YdX 40 "k",s)=(None,t) ->YSo s t r.
Proof.
intros M G addr Fit Key Tr Run;set(row:=Build_record_table 40 52 56 8).
refine(Yee6 s t bs tx msg fence first owns row addr "k" r M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Tr Run).
intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
Theorem Yee9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret r:
let buf:=YE bs in mapped s ->YaU s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
tracked s msg r ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YSo s t r.
Proof.
intros buf M G Buf Lo Floor Tr Run.
pose proof(Yee5 s bs tx msg fence first owns G)as(MsgFit&MsgAbove).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- intros b len x _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd5K s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(f_equal fst Before:memory en=memory s)as MemEn.
pose proof(Yee0 s en msg r MemEn Tr)as Te.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);
pose proof(Yd5J entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;
assert(Kz:YSo entry z r)by(apply(Yee2 entry z bs tx msg fence first owns r buf 64 Ge0 Te ltac:(apply Cover;left;apply active_key_region));
intros a Hor;apply Around;destruct Hor;[left|right];lia);
assert(Tz:tracked z msg r)by(apply(Yee4 entry z msg r Te Kz MsgFit);intros a C;apply Around;right;unfold YB in C;lia)
end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
assert(Tu:tracked u msg r)by exact Tz.
pose proof(Yee8 u mid bs pl rows n bo arr tx log builder msg fence first owns Cover r Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Tu Write)as Km.
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem.
intros b0 len x Sg C;rewrite Mem,(Km b0 len x Sg C);change(memory z x=memory s x);rewrite(Kz b0 len x Sg C);exact(f_equal(fun m=>m x)MemEn).
Qed.
Lemma YeeA input ctxt s0 k sys en last lower bs tx msg fence first(owns:word 64->N->Prop)rv h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU en bs tx msg fence first owns ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yo en h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory last x=memory en x.
Proof.
intros D start Sys Site U P G Floor Run Time Hh x L Hx;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yo in Hh,Hp;rewrite Hh in Hp;injection Hp as<-.
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last h nib x lower rv D At Hh Hi Hx Nib);try assumption;lia.
Qed.
Theorem YeeB input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU en bs tx msg fence first owns ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
tracked en msg r ->YSo en last r.
Proof.
intros D start Sys Site U P G Floor Run Time Tr.
apply(Yee3 en last bs tx msg fence first owns r G Tr);[apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto|].
intros h Hh;exact(YeeA input ctxt s0 k sys en last lower bs tx msg fence first owns rv h D Sys Site U P G Floor Run Time Hh).
Qed.
Lemma YeeC {F}(s t:state 64 F)bs tx msg fence first owns r:
YaU s bs tx msg fence first owns ->tracked s msg r ->
(forall hp,Yo s hp ->forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->YSo s t r.
Proof.
intros G Tr Low;destruct(Yee1 s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Yda s hp r b len Rd Sg)as(Lo&Hi).
unfold YB in C;apply(Low hp H);lia.
Qed.
Lemma YeeD {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)r:
YaU s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
tracked s msg r ->YSo s t r ->(forall a,YHb owns a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros G Reg Tr K W;apply(Yee4 s t msg r Tr K(proj1(Yee5 s bs tx msg fence first owns G)));intros a C.
apply W;exact(proj1(message_external_region s bs tx msg fence first owns a G Reg(or_introl C))).
Qed.
Theorem YeeE input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU st bs tx msg fence first owns ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
tracked st msg r ->YSo st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- intros b len x _ _;change(memory(Yl last)x=memory st x);now rewrite Eq.
- assert(MarkG:YaU en bs tx msg fence first owns)by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(Yee7 en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(Yd5G en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YeeD en fin bs tx msg fence first owns r MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:YaU before bs tx msg fence first owns)by(change(YaU(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(Yl before)msg r);rewrite Next;exact Tf).
pose proof(Yn _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaO _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(YeeB input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia)Tb)as K2.
intros b len x Sg C;change(memory(Yl last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(Yl before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(Yl en)x=memory st x);now rewrite Entry.
Qed.
Theorem YeeF input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaU ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
tracked ex msg r ->YSo ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _(or_intror(conj eq_refl eq_refl)))as Reg.
destruct(Yd96 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaU mark bs tx msg fence first owns)by(change(YaU(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(Yl mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yee6 mark after bs tx msg fence first owns row target "addr" r Mm Gm(or_introl eq_refl)Addr Fit Query Tm Mark)as K1.
destruct(Y96 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
pose proof(YeeD mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ykt dispatch msg a \/YNC start bs a).
assert(Obs:forall a,protected a ->YHb owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _(or_intror(conj eq_refl eq_refl))) (YRJ _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd8w _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaU result bs tx msg fence first owns/\(forall a,protected a ->memory result a=memory after a) /\YSo after result r).
{ destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|split;[intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(Yl result)x=memory after x);now rewrite Hit]].
change(YaU(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaU m bs tx msg fence first owns)by(change(YaU(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(Yl m)msg r);rewrite Fm;exact Ta).
pose proof(Yee6 m z bs tx msg fence first owns row target "addr" r M2 G2(or_introl eq_refl)A Fit Query T2 W)as K2.
destruct(Y96 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
pose proof(YeeD m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(YeeE input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(Yd93 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaU(Yl result)bs tx msg fence first owns);rewrite Final;exact End|split].
+intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm.
+intros b len x Sg C;change(memory(Yl result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(Yl m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr&Wr&K5).
assert(Tr5:tracked result msg r).
{ apply(Yee4 after result msg r Ta K5(proj1(Yee5 _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(K6:YSo result lookup r).
{ apply(YeeC result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(Yee4 result lookup msg r Tr5 K6(proj1(Yee5 _ _ _ _ _ _ _ Gr)));intros a C;unfold YB in C;exact(Old a ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(Ymz input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaU lookup bs tx msg fence first owns).
{ apply(YHg result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yee9 lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Tl Code)as K7.
intros b len x Sg C;change(memory(Yl ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(Yl mark)x=memory ex x);now rewrite Entry.
Qed.
End Qb0L.

Module Q1O.
Import Base.
Import words alignment.
Import panSem.
Import Qb2 Qaib QBI Qaic Ql2 Qio QJI Qaq Qas Qa5 QfL.

Open Scope N_scope.

Theorem YeeG hp row key lanes:
aligned 3 key ->Yau row<=8*lanes ->w2n key+8*lanes<=w2n hp ->
Yav(fun b len=>b=key/\len=8*lanes)row ->
let a:=table_arrays_at row in
YoP(Yx row)hp(array_keys a)(array_nodes a)(array_order a)
(YcZ a)(table_stride row)key(Yau row).
Proof.
intros Align Size Bound Apart.
assert(Width:w2n key+Yau row<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply aligned_iff in Align;change(w2n key mod 8=0)in Align.
assert(Packet:forall a,Ycy key(Yau row)a ->w2n key<=w2n a/\w2n a+8<=w2n key+8*lanes).
{ intros a(j&J& ->);rewrite(Yns key(Yau row)j Width J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate))as KeyDiv.
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate))as SumDiv.
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate))as Rest.
lia. }
assert(Away:forall b len a,YZ row b len ->Ycy key(Yau row)a ->YvA a b len).
{ intros b len a Seg Contains.
pose proof(Packet a Contains)as(Low&High).
pose proof(Apart key(8*lanes)b len(conj eq_refl eq_refl)Seg)as Sep.
unfold YU in Sep;unfold YvA;lia. }
split.
- intros a WordAt;split;[pose proof(Packet a WordAt);lia|].
exact(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt).
- split;[lia|].
split.
+pose proof(Apart key(8*lanes) (array_keys(table_arrays_at row))
((YcZ(table_arrays_at row)+1)*table_stride row)
(conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))as Sep.
unfold YU in Sep;lia.
+intros a WordAt.
exact(conj(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt)
(conj(Away _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))WordAt)
(conj(Away _ _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))WordAt)
(Away _ _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))WordAt)))).
Qed.
End Q1O.

Module QHu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly.
Local Opaque Yi guestAst evaluate.
Example warm_address_facts:
Yh guestFn_warm_address=Seq(panLang.Call(Some(None,None))(strlit "htab_set")
[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]);Var Local(strlit "addr");Const(n2w 1)])(panLang.Return(Const(n2w 0))) /\
FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma YeeH {F}(x:state 64 F)g base off tab:FLOOKUP(globals x)g=Some(ValWord base) ->
eval x(panLang.Load One(Op asm.Add[Var Global g;Const(n2w off)]))=Some(ValWord tab) ->Yj x base off=Word tab.
Proof.
intros G E;cbn[eval extra.OPT_MMAP lookup_kvar]in E;rewrite G in E;cbn in E.
destruct(classical_dec _);[|discriminate E];injection E as E;rewrite word_add_n2w,N.add_0_r in E;exact E.
Qed.
 
Theorem YeeI {F}(s t:state 64 F)child r hp a ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yx r) ->
Ya s(strlit "addr")a ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yav(fun b len=>b=a/\len=24)r ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop r',Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx r'=Yx r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaP t stop r' /\
(forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)r ->
YB base bytes cell ->memory t cell=memory s cell) /\
memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaD _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydh s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Ydh s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw&_&Ek&Hk).
destruct(Ydh s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yx r).
{ pose proof(YeeH s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaP e2 hp r)by exact(YhG s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yo e2 hp)by exact H.
pose proof(YeeG hp r a 3 Aa ltac:(lia)Ka Ap)as RQ;cbv zeta in RQ.
destruct(Yec1 e2 z r hp a vw v Tr2 H2 Al Lim RQ Me2 Ht Hk Hv Body)as(stop&r' &Pt&At' &Span&Ea&Eb&Es&Tr' &ApT).
pose proof(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists stop,r';split;[unfold Yo;rewrite Gt;exact Pt|split;[exact At'|split;[exact Span|split;[exact Ea|split;[exact Eb|split;[exact Es|]]]]]].
split;[apply(YhG z t stop r');[exact Mt|rewrite Dmt,Dz;reflexivity|rewrite Bmt,Bz;reflexivity|exact Tr']|].
split;[exact ApT|split;[|split;[exact Dmt|exact Bmt]]].
intros base bytes cell B1 B2 B3 ApX C.
rewrite Mt.
exact(Ykj e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body base bytes cell B1 B2 B3
(proj1(Yfg _ _)ApX base bytes(conj eq_refl eq_refl))C).
Qed.
Example warm_address_lookup:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YeeJ {F}(x y:state 64 F)(arg:exp 64)child r hp a:
mapped x ->eval x arg=Some(ValWord a) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yj x child 168=Word(Yx r) ->
YaP x hp r ->Yo x hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yav(fun b len=>b=a/\len=24)r ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->
exists stop r',Yo y stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx r'=Yx r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaP y stop r' /\
(forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)r ->
YB base bytes cell ->memory y cell=memory x cell) /\
memaddrs y=memaddrs x/\be y=be x/\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr H Al Lim Bytes Aa Ka Ap Call.
destruct(call_none _ _ x y Call)as(b&ls&rt&v&z&En&Body& ->).
destruct(Ydh x(strlit "warm_address")_ b ls rt _ _ _ 0%nat(strlit "addr")arg(proj1 M)En warm_address_lookup eq_refl eq_refl)
as(a' & -> &Ea' &Ha).
rewrite Ea in Ea';injection Ea' as<-.
set(e:=set_locals ls(dec_clock x))in*.
destruct(YeeI e z child r hp a v M Ev Slot Ha(YhG x e hp r eq_refl eq_refl eq_refl Tr)H Al Lim Bytes Aa Ka Ap Body)
as(stop&r' &Pt&At&Span&E1&E2&E3&Tr' &ApT&Keep&Dm&Bm).
exists stop,r';split;[exact Pt|split;[exact At|split;[exact Span|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
split;[exact(YhG z(set_locals(locals x)z)stop r' eq_refl eq_refl eq_refl Tr')|].
split;[exact ApT|split;[exact Keep|split;[exact Dm|split;[exact Bm|reflexivity]]]].
Qed.
Import QiH QjI QeP.
 
Lemma YeeK {F}(s:state 64 F)h0 r a:YaP s h0 r ->w2n h0<=w2n a ->Yav(fun b len=>b=a/\len=24)r.
Proof. intros Tr Le b len c k[-> ->]Sg;pose proof(YiI s h0 r c k Tr Sg);unfold YU;lia. Qed.
 
Theorem YeeL {F}(x y:state 64 F)(arg:exp 64)child r h0 h1:
mapped x ->eval x arg=Some(ValWord h0) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yj x child 168=Word(Yx r) ->
YaP x h0 r ->aligned 3 h0 ->Yo x h1 ->aligned 3 h1 ->w2n h0+24<=w2n h1 ->w2n h1<=w2n Yz ->Yau r<=24 ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->
exists stop r',Yo y stop/\aligned 3 stop/\w2n h1<=w2n stop<=w2n Yz/\
Yx r'=Yx r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaP y stop r' /\
(forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n h1) ->Yav X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n h1 ->Yav(fun c k=>c=base/\k=bytes)r ->
YB base bytes cell ->memory y cell=memory x cell) /\
memaddrs y=memaddrs x/\be y=be x/\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr A0 H A1 Fit Lim Bytes Call.
exact(YeeJ x y arg child r h1 h0 M Ea Ev Slot(Yqr x h0 h1 r ltac:(lia)Tr)H A1 Lim Bytes A0 Fit
(YeeK x h0 r h0 Tr(N.le_refl _))Call).
Qed.
 
End QHu.

Module Qb0M.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qac8 Qabz Qf8 QE7 Qbn Qks Qac9 Q5q QacC QacE QacF QbZ Qap Qjs QZX QKg QmA Qky QYB QaO QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qjn QZl Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP QbX QaF Q0e Qb7 Q5p Qjq QnO QaX QdG Qe3 Qdk QbI Qrq QT1 Q41 QSU QPJ QrA QTh QTk Q15 Qfu.
Import asm.
Import Qaab QbD Qc0 QaZ QL8 Qn4 QiB QgB QO8 QtT Qa0 Qo0 Qbc QdI Qabv QcN Qii Qbg QeT Qqr Qlt QhR Q63 Qac5 Qac7.
Import ffi.
Import Qvf QBu QbU Qfa Qwr Qd9 Qsg QxS Qb4 QaJ Qep Qbm Qat QaD QGE QiN QcZ Qta Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye Qa3 Qdh QF9 QFR Qgn Qf4 Qd3 Qi8 QbY QGx Qnu QbF QIs QzB Qxi QeZ Qt7 QqN QcP QqR QdO Qbi Qce Qbu Qbw QaU Qcy QwJ QDY QnV QjH QgN QI2 Qmp QMH QVz Qdd QaA7 QgI Q8L QdP QAv QcD QaA5 Qbq QaG QaK QPY QaAA QjD QaP QaAB Q0D QUx Qow QAN QI3 QI9 QQj QwF Qy9 Qjp QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaEv QaEw QiW QaMt Qabu.

Import QbL QacB QKQ Q6U QacD QaEx QaAc Qkw Qa5u QYN QSJ QCr QacG Q5X QBA Q8W Qnk Qcp QeP QjI QiH Qb9 QbA Qdj Qft QfO Qcq QaS QbG QHu Qb0K Qb0L.

 
Import QavG.
Lemma YeeM {F}(s:state 64 F)h r msg off:(off=152 \/off=160) ->YaP s h r ->Yj s msg off=Word(Yx r) ->tracked s msg r.
Proof.
intros Off Tr W;split;[exists off;exact(conj Off W)|split;[exact(YqK s h r(proj1 Tr))|]].
destruct r as[tab size lanes[ks ns ord half]];destruct Tr as((_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&_)) &_).
cbn[Yx table_arrays_at array_keys];exact(proj1(proj2 Lay)).
Qed.

Lemma YeeN {F}(s:state 64 F)msg items rest aa ak:
List.Forall2(YaR s msg)message_access_rows items ->
List.NoDup(map Yx(rest++items)) ->
Yj s msg 152=Word aa ->Yj s msg 160=Word ak ->ak<>aa.
Proof.
intros Rows ND A K;unfold message_access_rows in Rows.
inversion Rows as[|a x l xs R0 R1];subst;inversion R1 as[|b y m ys R2 R3];subst;inversion R3;subst.
pose proof(proj2(proj1 R0))as X;pose proof(proj2(proj1 R2))as Y.
change(Yj s msg 152=Word(Yx x))in X;change(Yj s msg 160=Word(Yx y))in Y.
rewrite X in A;rewrite Y in K;injection A as<-;injection K as<-.
rewrite map_app in ND;idtac.
assert(N:List.NoDup(map Yx[x;y])).
{ clear - ND;induction(map Yx rest);[exact ND|inversion ND;auto]. }
inversion N as[|v vs Apart _];subst;cbn in Apart;tauto.
Qed.
Theorem YeeO {F}(s t:state 64 F)child tab key bs tx msg fence first owns h r:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->YaU s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(delegated_warm,s)=(None,t) ->YaP s h r ->Yj s msg 160=Word(Yx r) ->
YaP t h r/\Yj t msg 160=Word(Yx r) /\YaU t bs tx msg fence first owns.
Proof.
intros M K Ev Frame AA G Bs Tx Reg Fit Query Run Tr AK.
destruct(YeGd s t child tab key bs tx msg fence first owns M K Ev Frame AA G Run)
as(hp&old&fresh&warm&H&Block&Fresh&Warm&Gr&ND&Peer).
assert(Sub:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
pose proof(YeeM s h r msg 160(or_intror eq_refl)Tr AK)as Track.
pose proof(Yedx s msg hp owns _ warm r Warm Gr Sub Track)as In.
pose proof(YeeN s msg warm(old++fresh)tab(Yx r)Warm ND AA AK)as Ne.
destruct(Yd8H s t child tab key bs tx msg fence first owns M K Ev Frame AA G Bs Tx Reg Fit Query Run)
as(_&Gt&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yep s t h r Tr Dom Byte(fun b len a=>Peer r b len a(Sub r In)Ne))|split;[|exact Gt]].
pose proof(Yee5 s bs tx msg fence first owns G)as(Mf&_).
pose proof G as(h0&old0&fresh0&warm0&H0&A&Limit&BsF&TxF&Fence&Top&Further&_).
unfold Yj;rewrite(Keep fence(w2n first-w2n fence)_ Reg);[exact AK|].
unfold YB;rewrite Yq by lia;lia.
Qed.
End Qb0M.

Module Q6m.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qac8 Qabz Qf8 QE7 Qbn Qks Qac9 Q5q QacC QacE QacF QbZ Qap Qjs QZX QKg QmA Qky QYB QaO QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qjn QZl Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP QbX QaF Q0e Qb7 Q5p Qjq QnO QaX QdG Qe3 Qdk QbI Qrq QT1 Q41 QSU QPJ QrA QTh QTk Q15 Qfu.
Import asm.
Import Qaab QbD Qc0 QaZ QL8 Qn4 QiB QgB QO8 QtT Qa0 Qo0 Qbc QdI Qabv QcN Qii Qbg QeT Qqr Qlt QhR Q63 Qac5 Qac7.
Import ffi.
Import Qvf QBu QbU Qfa Qwr Qd9 Qsg QxS Qb4 QaJ Qep Qbm Qat QaD QGE QiN QcZ Qta Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye Qa3 Qdh QF9 QFR Qgn Qf4 Qd3 Qi8 QbY QGx Qnu QbF QIs QzB Qxi QeZ Qt7 QqN QcP QqR QdO Qbi Qce Qbu Qbw QaU Qcy QwJ QDY QnV QjH QgN QI2 Qmp QMH QVz Qdd QaA7 QgI Q8L QdP QAv QcD QaA5 Qbq QaG QaK QPY QaAA QjD QaP QaAB Q0D QUx Qow QAN QI3 QI9 QQj QwF Qy9 Qjp QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaEv QaEw QiW QaMt Qabu.

Import QbL QacB QKQ Q6U QacD QaEx QaAc Qkw Qa5u QYN QSJ QCr QacG Q5X QBA Q8W Qnk Qcp QeP QjI QiH Qb9 QbA Qdj Qft QfO Qcq QaS QbG QHu Qb0K Qb0L.

 
Import Qb0M.
Section SelectedAccessTable.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
Lemma YeeP {F}(s:state 64 F)h r msg:YaP s h r ->Yj s msg selected=Word(Yx r) ->tracked s msg r.
Proof. exact(YeeM s h r msg selected selected_access). Qed.
Lemma YGc {F} p q(s t:state 64 F):reached p s q t ->be t=be s.
Proof.
intros At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
Lemma YeeQ(msg:word 64)off:w2n msg+176<=dimword 64 ->List.In off[104;112;120;168] ->(msg+n2w selected)%w<>(msg+n2w off)%w.
Proof.
intros Fit In E;apply(f_equal w2n)in E;assert(selected=152 \/selected=160)by exact selected_access;rewrite !Yedw in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YeeR {F}(s t:state 64 F)bs tx msg fence first owns r:
YaU s bs tx msg fence first owns ->tracked s msg r ->owns fence(w2n first-w2n fence) ->
(forall hp,Yo s hp ->forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YSo s t r.
Proof.
intros G Tr Reg Low;pose proof(Yee5 s bs tx msg fence first owns G)as(Fit&_).
pose proof G as(h0&o&f&w&H0&Al&Lim&BsFit&TxFit&Fence&Top&First&_).
destruct(Yee1 s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Yda s hp r b len Rd Sg)as(Lo&Hi).
unfold YB in C;apply(Low hp H);[lia|].
intros off In E;apply(f_equal w2n)in E;rewrite Yedw in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(Ap _ _ b len Reg Sg)as[L|L];destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YeeS {F}(s t:state 64 F)bs tx msg fence first owns hp:
YaU s bs tx msg fence first owns ->Yo s hp ->
(forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
Yj t msg selected=Yj s msg selected.
Proof.
intros G H Obl;pose proof(Yee5 s bs tx msg fence first owns G)as(Fit&_).
pose proof G as(h0&o&f&w&H0&Al&Lim&BsFit&TxFit&Fence&Top&First&_).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-.
unfold Yj;apply Obl;[rewrite Yedw by lia;lia|intros off In;exact(YeeQ msg off Fit In)].
Qed.
Theorem YeeT {F}(en s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop)r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=Word msg ->reached YaI en Yn2 s ->
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->
evaluate(Yn2,s)=(None,t) ->tracked s msg r ->
YSo s t r/\Yj t msg selected=Yj s msg selected/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M Ev Cells Fr Link At Reg G Run Tr;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbG k _(Ybx k 0)Yn2 Checks s t _(YP _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I). }
split;[apply(YeeR s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yo in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(YeeS s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Theorem YeeU {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv r:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=Word msg ->reached YaI en Yfz s ->
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->tracked s msg r ->
YSo s t r/\Yj t msg selected=Yj s msg selected/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Tr.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbG k _(Ybx k 6)Yfz Checks s t _(YP _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:YdW Yfz s(Ymt a(memory s a))Yfz).
{ refine(Yyl _ _ _(YwX a(memory s a))Y0P _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y0P in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YwX _ _ _ _(Ydk _(@Yg5 _)p Pure u z o(YP _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ymt in*;rewrite(Yd8A en u z child msg a _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I). }
split;[apply(YeeR s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yo in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(YeeS s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Lemma YeeV {F}(u v:state 64 F)child fee:YH child ->mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(Yd8F fee,u)=(None,v) ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) /\globals v=globals u.
Proof.
intros Fr Mu Eu Fee;destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&Gl&Keep);split;[|exact Gl].
intros a Low;pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YeeW {F}(copied last:state 64 F)child tab(key stop:word 64)bs tx msg fence first(owns:word 64->N->Prop)(h:word 64)r:
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaU copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
owns key(w2n stop-w2n key) ->aligned 3 key ->w2n key+24<=w2n stop ->
YaP copied h r ->Yj copied msg selected=Word(Yx r) ->w2n h<=w2n key ->(selected=152 ->Yau r<=24) ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\
exists top r',YaP warmed top r' /\Yx r'=Yx r/\Yau r'=Yau r/\
Yj warmed msg selected=Word(Yx r) /\forall hp,Yo warmed hp ->w2n top<=w2n hp.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Room Ak Gap Tr W Hk Bytes Run.
set(before:=fun s:state 64 F=>YaP s h r/\Yj s msg selected=Word(Yx r) /\forall hp,Yo s hp ->w2n h<=w2n hp).
set(after:=fun s:state 64 F=>exists top r',YaP s top r' /\Yx r'=Yx r/\Yau r'=Yau r/\
Yj s msg selected=Word(Yx r) /\forall hp,Yo s hp ->w2n top<=w2n hp).
assert(Heap0:forall hp,Yo copied hp ->w2n h<=w2n hp).
{ intros hp Hp;pose proof G as(h1&o&f&w&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Hp,H1;rewrite Hp in H1;injection H1 as<-;pose proof(Bounds _ _ Room);lia. }
refine(Yd8b copied last child tab key bs tx msg fence first owns before after M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ _ Run).
- intros s Mem Gl Dom Byte;split;[exact(Yep copied s h r Tr Dom Byte(fun b len c _ _=>f_equal(fun m=>m c)Mem))|split].
+unfold Yj;rewrite Mem;exact W.
+intros hp Hp;apply Heap0;unfold Yo in*;rewrite<-Gl;exact Hp.
- intros s t fee Ms Es Gs Fee(Trs&Ws&Hs).
destruct(YeeV s t child fee Fr Ms Es Fee)as(Low&Gl).
pose proof(evaluate_invariants _ _ _ _ Fee)as(Dom&_&Byte&_).
pose proof Gs as(h1&o&f&w&H1&_&L1&_&_&_&Top&First&_).
pose proof(Hs h1 H1)as Hh;change(w2n Yz)with scratchStart in L1.
split;[|split].
+apply(Yep s t h r Trs Dom Byte);intros b len c Sg C;apply Low.
pose proof(YiI s h r b len Trs Sg);unfold YB in C;lia.
+unfold Yj;rewrite Low;[exact Ws|].
pose proof(Yee5 s bs tx msg fence first owns Gs)as(MF&_);rewrite Yedw by lia;lia.
+intros hp Hp;apply Hs;unfold Yo in*;rewrite<-Gl;exact Hp.
- intros s t Ms Ks Es Ss Vs Gs Warm(Trs&Ws&Hs).
destruct selected_access as[Chosen|Chosen].
+unfold after;rewrite Chosen in*.
rewrite Vs in Ws;injection Ws as Et.
pose proof Gs as(h1&o&f&w&H1&A1&L1&BsFit&TxFit&Fence&Top&First&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds _ _ Room)as(_&_&KeyTop).
pose proof(Yqr s h key r Hk Trs)as Trk.
assert(Ea:eval s(Var Local(strlit "daddr"))=Some(ValWord key))by exact Ks.
assert(S168:Yj s child 168=Word(Yx r))by(rewrite<-Et;exact(proj2 Ss)).
destruct(YeeL s t(Var Local(strlit "daddr"))child r key h1 Ms Ea Es S168 Trk Ak H1 A1 ltac:(lia)L1(Bytes eq_refl)Warm)
as(top&r' &Pt&_&_&E1&E2&_&Tr' &_&Frame&_&_&_).
exists top,r';split;[exact Tr'|split;[exact E1|split;[exact E2|split]]].
*assert(Trk2:tracked s msg r)by(apply(YeeM s h r msg 152(or_introl eq_refl)Trs);rewrite<-Et;exact Vs).
destruct(Yee1 s bs tx msg fence first owns r Gs Trk2)as(hp&_&_&Ap).
pose proof(Bounds _ _ Reg)as(Fb&Fl&Ft).
pose proof(Yee5 s bs tx msg fence first owns Gs)as(MF&_).
unfold Yj;rewrite(Frame fence(w2n first-w2n fence)(msg+n2w 152)%w Fb Fl ltac:(lia)).
-- rewrite<-Et;exact Vs.
-- intros b n0 c k0(-> & ->)Sg;exact(Ap _ _ c k0 Reg Sg).
-- unfold YB;rewrite Yedw by lia;lia.
*intros hp Hp;unfold Yo in Hp,Pt;rewrite Hp in Pt;injection Pt as ->;lia.
+unfold after;rewrite Chosen in*.
destruct(YeeO s t child tab key bs tx msg fence first owns h r Ms Ks Es Ss Vs Gs
Bs Tx Reg Fit Query Warm Trs Ws)as(Tt&SlotT&Gt).
exists h,r;split;[exact Tt|split;[reflexivity|split;[reflexivity|split;[exact SlotT|]]]].
intros hp H;destruct Gt as(top&o&f&w&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
unfold Yo in H,Pt;rewrite H in Pt;injection Pt as<-;pose proof(Limits _ _ Room);lia.
- intros s(Trs&Ws&Hs);exists h,r;exact(conj Trs(conj eq_refl(conj eq_refl(conj Ws Hs)))).
Qed.
Lemma YeeX:YjS[] (Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma YeeY:YhI(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma YxU:excludes_site YlQ Yl2(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Theorem YeeZ input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yah base key stop in
YaU warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjd,warmed)=(None,fin) ->
tracked warmed msg r ->
exists post last,reached Yjd warmed Yn2 post/\evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\
YaU post bs tx msg fence first owns/\YSo warmed post r/\Yj post msg selected=Yj warmed msg selected/\
(forall low,YaJ low(globals warmed) ->YaJ low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(Yn _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mw.
pose proof(Yee5 warmed bs tx msg fence first owns G)as(MF&_).
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>
pose proof(YeeF input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)r D Sys Active(Yn _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Call Tr)as Ks;
destruct(Yd9P input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(Yn _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Call)as(Ge&Wd&_);
assert(Floor':forall low,YaJ low(globals ex) ->YaJ low(globals ef))by(intros low L;exact(Yho _ ex ef low val(proj1 Mw)YeeX YeeY YxU L Call))
end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold Yj;apply Wd;left;unfold YB;rewrite Yedw by lia;lia.
Qed.
Theorem Yeea input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
Ydc gate child msg ->evaluate(Yfh,gate)=(Ydt false rv,ended) ->
YaP gate h r ->Yj gate msg selected=Word(Yx r) ->(forall hp,Yo gate hp ->w2n h<=w2n hp) ->(selected=152 ->Yau r<=24) ->
exists top r',YaP ended top r' /\Yx r'=Yx r/\Yau r'=Yau r/\
Yj ended msg selected=Word(Yx r) /\forall hp,Yo ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
YaU u bs tx msg fence first base ->YaP u top r' ->Yx r'=Yx r ->Yau r'=Yau r ->
Yj u msg selected=Word(Yx r) ->(forall hp,Yo u hp ->w2n top<=w2n hp) ->
exists top r',YaP ended top r' /\Yx r'=Yx r/\Yau r'=Yau r/\
Yj ended msg selected=Word(Yx r) /\forall hp,Yo ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply(YeeP u top r' msg Tu);rewrite E1;exact Wu).
destruct(YeeU start en u ended lower child bs tx msg fence first base rv r' M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks&W152&Hp&Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(YQ _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(Yep u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold Yo in*;rewrite<-Hp;exact H. }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Finish gate h r(Yn _ _ _ _ _ _ At Visit)End G Trg eq_refl eq_refl Wg Hg).
- change(reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey&Gcop&Around).
destruct(YKv gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg&o&f&w&Hgp&Alg&Lg&BsFit&TxFit&Fence&Top&First&_).
unfold Yo in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as<-.
pose proof(Yee5 gate bs tx msg fence first base G)as(MF&_).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(YGc _ _ _ _ Where)as Bc.
assert(Trc:YaP copied h r).
{ apply(Yep gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(YiI gate h r b len Trg Sg);unfold YB in C;lia. }
assert(Wc2:Yj copied msg selected=Word(Yx r)).
{ unfold Yj;rewrite Around;[exact Wg|left;rewrite Yedw by lia;lia]. }
destruct(YeeW copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap) (or_intror(conj eq_refl eq_refl))Al Gap Trc Wc2 Hk Bytes Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw&top&r1&Tr1&E1&E2&W1&H1).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply(YeeP warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(YeeZ input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)
as(post&z&Stores&Done&Back&Gz&Kz&Wz&Hz&Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(YQ _ _ _ _ Done Mp)as Mz.
assert(Trp:YaP post top r1)by(apply(Yep warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity)Bz Kz)).
assert(Wp:Yj post msg selected=Word(Yx r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,Yo post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw&_&_&_&Hw&_&Lw&_).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' &Hp' &Lo&_).
intros hp Hh;unfold Yo in Hh;rewrite Hh in Hp';injection Hp' as<-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply(YeeP post top r1 msg Trp);rewrite E1;exact Wp).
destruct(YeeT en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link(Yn _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done Tp)as(Kr&Wr&Hr&Br).
assert(Trz:YaP z top r1)by(apply(Yep post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity)Br Kr)).
assert(Wz2:Yj z msg selected=Word(Yx r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,Yo z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold Yo in*;rewrite<-Hr;exact Hh).
pose proof(Yd8m en post z child bs tx msg fence first owns Me Ev Cells Fr Link(Yn _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
assert(Ge:YaU end_arm bs tx msg fence first base).
{ change(YaU(Yl end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YAL z bs tx msg fence first owns base(fun b l O=>or_introl O)Good). }
assert(SF:Yl end_arm=Yl z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:YaP end_arm top r1).
{ apply(Yep z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:Yj end_arm msg selected=Word(Yx r))by(change(Yj(Yl end_arm)msg selected=Word(Yx r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,Yo end_arm hp ->w2n top<=w2n hp)by(intros hp;change(Yo(Yl end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1(Yn _ _ _ _ _ _ At Next)End Ge Tre E1 E2 We He).
Qed.
 
Theorem Yeeb input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
evaluate(YaI,en)=(Ydt false rv,ended) ->
YaP en h r ->Yj en msg selected=Word(Yx r) ->Yo en h ->(selected=152 ->Yau r<=24) ->
exists top r',YaP ended top r' /\Yx r'=Yx r/\Yau r'=Yau r/\
Yj ended msg selected=Word(Yx r) /\forall hp,Yo ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&Hp0&_&Hlim&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxr bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:Yl ex=Yl en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:YaP ex h r).
{ apply(Yep en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply(YeeP ex h r msg Trx);change(Yj(Yl ex)msg selected=Word(Yx r));rewrite SFx;exact W).
pose proof(YeeF input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Tx)as Ks.
destruct(Yd9Q input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Trf:YaP ef h r)by exact(Yep ex ef h r Trx Dom Byte Ks).
assert(Hx:YaJ(w2n h)(globals ex)).
{ change(YaJ(w2n h)(globals(Yl ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold Yo in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as<-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(Yho _ ex ef(w2n h)val(proj1 Mx)YeeX YeeY YxU Hx Call)as Hf.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfh gate/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ destruct(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(SFg:Yl gate=Yl ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split;[rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:YaP gate h r).
{ apply(Yep ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:Yj gate msg selected=Word(Yx r)).
{ unfold Yj;rewrite Obs;[exact W|left;unfold YB;rewrite Yedw by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,Yo gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(Yo(Yl gate)hq)in Hq;rewrite SFg in Hq;change(Yo ef hq)in Hq.
destruct Hf as(hq' &Hq' &Lo&_);unfold Yo in Hq;rewrite Hq in Hq';injection Hq' as<-;exact Lo. }
destruct(Yeea input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R Trg Wg Hg Bytes)
as(top&r' &Trz&E1&E2&Wz&Hz).
assert(SFe:Yl ended=Yl z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(Yep z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(Yj(Yl ended)msg selected=Word(Yx r));rewrite SFe;exact Wz.
- intros hq Hq;change(Yo(Yl ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTable.
End Q6m.

Module Q8E.
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 Qap QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qb7 Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 QbF Qeh Qxk QFn QazL QvT Qyh Qfi QbZ Qcp QeP QjI QiH Qly Qayn Q5r Qb0K Qb0L Q6m.

 
Lemma Yeec {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:
YcV s bs pl rows n bo arr tx log builder msg fence first ->Yj s msg 152=Word tab ->Yd6 s tab ->
exists hp q,Yo s hp/\YaP s hp q/\Yx q=tab/\Yau q<=24.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Slot Empty.
unfold message_access_rows in Warm.
destruct warm as[|y0 l0];[inversion Warm|].
inversion Warm as[|a0 b0 l1 l2 R0 W1];subst.
destruct R0 as((_&S0) &Size&_);change(Yj s msg 152=Word(Yx y0))in S0;rewrite S0 in Slot;injection Slot as E0.
assert(Iy:List.In y0((old++fresh)++y0::l0))by(apply in_or_app;right;left;reflexivity).
destruct(proj1(proj1 Group y0 Iy))as(Base&W&St&C).
exists hp,y0;split;[exact H|split;[split;[exact(conj Base(conj W(conj St(YJg _ _ _ _ _ _ C))))|left;rewrite E0;exact Empty]|split;[exact E0|]]].
rewrite Size;cbn;lia.
Qed.
Lemma Yeed {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:
YcV s bs pl rows n bo arr tx log builder msg fence first ->Yj s msg 160=Word tab ->Yd6 s tab ->
exists hp q,Yo s hp/\YaP s hp q/\Yx q=tab.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Slot Empty.
destruct(Ybl s msg message_access_rows warm(Build_record_table 160 52 56 4)Warm(or_intror(or_introl eq_refl)))
as(pre&item&post&Formula& (Cell&Width&Stride)).
destruct Cell as(_&W);change(Yj s msg 160=Word(Yx item))in W;rewrite W in Slot;injection Slot as Eq.
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Formula;apply in_or_app;right;now left).
destruct(proj1(proj1 Group item Member))as(Base&Wide&St&C).
exists hp,item;split;[exact H|split;[split;[exact(conj Base(conj Wide(conj St(YJg _ _ _ _ _ _ C))))|left;now rewrite Eq]|exact Eq]].
Qed.
Import QAn.
Theorem Yeee selected(Off:selected=152 \/selected=160)input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first(h:word 64)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->YgX s msg te ->
YfV s msg bs ->YcV s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ydc s child msg ->
YaP s h r ->Yj s msg selected=Word(Yx r) ->Yo s h ->(selected=152 ->Yau r<=24) ->
evaluate(preparation,s)=(None,t1) ->
YcV t1 bs pl rows n bo arr tx log builder msg fence first/\
exists top r' hp,YaP t1 top r' /\Yx r'=Yx r/\Yau r'=Yau r/\
Yj t1 msg selected=Word(Yx r) /\Yo t1 hp/\w2n top<=w2n hp/\w2n hp<=w2n Yz.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YQ _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1&_&Byte1&_).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
unfold Yo in Hs,H;rewrite Hs in H;injection H as<-.
destruct(YaN YI preparation s)as(j&Wk).
destruct(YBd s t1 j(proj1 M)Prep Wk)as[(Same&_)|(depth&finish&value&i&Cde&Eq&PrepRun&_&End&_&Dd&Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(Yd4q s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);
first[exact Al|lia|exact Dom1|exact Byte1|unfold Yo;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(Yep s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold Yj;rewrite Mem;exact W|split;[unfold Yo;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(Yec0 s)as PrepR.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:YgX depth msg te)by(unfold YgX,Yj in*;now rewrite Mem).
assert(Args:YfV depth msg bs)by(unfold YfV,Yj in*;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yo;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(YGc _ _ _ _(Yn _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(YBY s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(Ycf depth child 112 Md Rec);[lia|reflexivity]).
destruct(YPf false depth finish child msg te value(proj1 Md)Ev DomC K Te Zero PrepRun)
as(dispatch&ended&val&At&Frame&Eval&EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:YfV dispatch msg bs)by(change(YfV(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcV dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydc dispatch child msg).
{ change(Ydc(Yl dispatch)child msg);rewrite Frame;change(Ydc depth child msg);unfold Ydc,Yj in*;now rewrite Mem,Gl. }
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 Me);apply(Ycf dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YD QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YC QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaO _ _ _ _ Child)as EndTime.
destruct(evaluate(Yax,s))as[res eof]eqn:Whole in EndTime;cbn[snd]in EndTime.
pose proof(evaluate_clock _ _ _ _ Whole)as T.
assert(Ord:Ygb dispatch(child+n2w 168)%w)by(apply(Yt4 start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root PrepR)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:YaP dispatch h r).
{ apply(Yep s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(YGc _ _ _ _(Yn _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:Yj dispatch msg selected=Word(Yx r))by(unfold Yj;rewrite SFd;exact W).
assert(Hd:Yo dispatch h)by(unfold Yo;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ PrepR(Yn _ _ _ _ _ _ Visit At)))as SysD.
destruct(Yeeb selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)
as(top&r' &Tre&E1&E2&We&He).
pose proof(Yd9R input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he&_&_&_&He' &Ale&Hie&_).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_&_&ByteE&_).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(YGc _ _ _ _(Yn _ _ _ _ _ _ PrepR Visit))). }
pose proof(YQ _ _ _ _ Eval Me)as Mend.
split.
{ apply(Yd4q ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');
first[exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold Yo;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(Yep ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold Yj;rewrite MemT,MF;exact We|]]].
assert(Ht:Yo t1 he)by(unfold Yo in*;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.












 
End Q8E.

Module Qb0N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qayn Qjy QbI Qbn QbZ QbF Qeh Qxk QY QcL QG Qaj QQ Qab QaL Qb7 QT QN Qay QFn Qag Qac Qcn QJ Qau Qde QaB.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
 
Theorem Yeef {F}(x y:state 64 F)child rec:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdS child ->Ybh x ->
(YjL x child \/exists m,Yj x child 112=Word m/\YdFO y x m) ->
evaluate(start_call,x)=(None,y) ->Yeag x y.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Flow Call.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
rewrite(proj1 Mx),Yap3 in L;injection L as<- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in*.
assert(Men:mapped en)by exact Mx.
assert(Same:Yy y=Yy z)by(rewrite Ey;reflexivity).
assert(Low:(forall a,w2n a+8<=scratchStart ->memory z a=memory en a) /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr")).
{ destruct Flow as[Q|(m&Ptr&C)].
- exact(Yeaf en z child rec ret Men Empty Ev Cur Rs Ord Cells Q Body).
- pose proof(YdFP y en z child m ret Men Ev Ptr C Same Body)as E0.
split;[intros a _;exact(f_equal(fun q=>fst q a)E0)|exact(f_equal(fun q=>FLOOKUP(snd q)(strlit "heap_ptr"))E0)]. }
destruct Low as(Lm&Lh).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byt&_).
rewrite Ey;split;[|split;[|split;[|split]]].
- exact Lm.
- exact Lh.
- exact(Yeac en z _(proj1 Men)Body).
- exact Dom.
- exact Byt.
Qed.
 


 


 
Lemma Yeeg {F}(launch t:state 64 F)ret:
evaluate(Ycg,launch)=(Some(panSem.Return ret),t) ->exists y,evaluate(start_call,launch)=(None,y) /\evaluate(Yu8,y)=(Some(panSem.Return ret),t).
Proof. intros Run;exact(YaD start_call Yu8 launch t ret eq_refl Run). Qed.
End Qb0N.

Module Q8P.
Import QdQ QaL Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QU.
Import Parameters.
Import QG QbE Qag.
Import SourceSemantics.
Import lemmas.
Import QY.
Import alignment.
Import QbD Qdn Qmb Qfc Qe3 Qks Qb7.
Import extra.
Import option.
Import QgH.
Import asm.
Import list.
Import alist.
Import Q5r Qfa QlR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QY Qag QaL QJ Qfc QbD.
Import alist.
Import Qaf Qb7 QG QgH Qfa QbE QlR.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qai QdQ Qbz Qks QCW QbE QlR Qdn Qe3 Qmb Q6k Qfa.


 
Lemma Yeeh {F}(o:state 64 F)body ls rt:code o=Yi ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]body ls rt ->
body=Yfs/\exists msg,Ya o(strlit "msg")msg.
Proof.
intros C(vs&A&L&_).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals o)(strlit "msg"))as[v|]eqn:V in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yfs,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- _ _|discriminate L].
split;[reflexivity|].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye9 v(eq_sym Sh))as(w& ->);exists w;exact V.
Qed.


 
End Q8P.

Module Qb0O.
Import QaL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QU.
Import Parameters.
Import QG Qag QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Qck Qfa Qfk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qao Qck Qb7 QaL QG Qag.
Import asm.
Import QbD QU QaT Qfa.


Import Qdn Qfk QaY Qck Qa7 Q8P.
Local Opaque Yi guestAst.

 
Theorem Yeei {F} mark fn body arg sites(start en:state 64 F):
YbRp mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->
exists p s m,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yy en=Yy s.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Yf8 _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRl in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc5 _ _ _ _ _ C At Marked)as Member;change(List.In p(YTH fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye9 v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|reflexivity]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
 
End Qb0O.

Module Qb0P.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QcE QHj Qaj Qau QP4 QaNi QaY6 QaYL QaYM.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4U QjY.
Theorem Yeej input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhe wrapper ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yla ready/\follows_route YF9 Yla ready Yhe wrapper/\Yl ready=Yl codefin/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\
Yo st cur/\aligned 3 cur/\w2n cur<=w2n Yz/\
Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yo sys owner/\clock wrapper<=clock sys/\Ysn st owner ct ce/\YPL st owner tab cur ct ce/\
(forall h,Yo fin h ->w2n h<=w2n Yz ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(Ysn fin owner ct ce ->Ysn lookup owner ct ce) /\
(forall h lim bs bt,Yo fin h ->w2n h<=w2n Yz ->w2n lim<=w2n h ->YED fin lim bs bt ->
exists next,Yo lookup next/\w2n h<=w2n next<=w2n Yz/\YED lookup lim bs bt) /\
forall h,Yo fin h ->w2n cur<=w2n h<=w2n Yz ->YPL fin owner tab cur ct ce ->exists next,Yo lookup next/\w2n h<=w2n next<=w2n Yz/\YPL lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(YcvG start wrapper(proj1 M)Site)as(sys&mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
destruct(ProofBatch0049.Qu0.YcaM start sys mid mark after target M B Root New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yl mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YP _ _(proj1 M)_ _ Root). }
destruct(Ycvs _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yo second hp)by(change(Yo(Yl second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YMo _ _ _ _ _ Path).
destruct(Ycw3 start sys mid mark after second done_ target lower owner hp M B Root New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YAq done_ owner ct ce cr).
{ apply(YcaK second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold Yky;lia|cbv[cr record_offset];lia|change(Yan(Yl second)owner 8 src);rewrite Frame;exact Slot|change(YHe(Yl second)frontier src 20 24);rewrite Frame;exact Live|change(YAq(Yl second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcPc start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(Ycvw start sys mid mark after target M B Root New E Key Mark)as Globals.
unfold Yo in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc1.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yo in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(YcwI input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yan second base 8 src)by(change(Yan(Yl second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YHe second h src 20 24).
{ change(YHe(Yl second)h src 20 24);rewrite Frame;change(YHe after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(YcwJ second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YHe second frontier src 20 24)by(change(YHe(Yl second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcTP second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yo in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists sys,done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(Yn _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YA5 _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Yc1 second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yo fin f ->w2n f<=w2n Yz ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result f)by(change(Yo(Yl result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yl fin) /\be lookup=be(Yl fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yl fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yo(Yl ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(Ysn(Yl result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yo(Yl result)f);rewrite FinalFrame;exact Hf.
++change(YED(Yl result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YQ _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result floorp)by(change(Yo(Yl result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YPL result base src cur ct ce)by(change(YPL(Yl result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(YcwG result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.

Theorem Yeek input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhe wrapper ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yla ready/\follows_route YF9 Yla ready Yhe wrapper/\Yl ready=Yl codefin/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\
Yo st cur/\aligned 3 cur/\w2n cur<=w2n Yz/\
Ya st(strlit "addr")target/\Yo sys owner/\clock wrapper<=clock sys/\Ysn st owner ct ce/\YPL st owner tab cur ct ce/\
(forall limit,w2n limit<=w2n owner ->Ycz sys limit ->Ycz st limit) /\
(Ysn fin owner ct ce ->Ysn lookup owner ct ce) /\
(forall h lim bs bt,Yo fin h ->w2n h<=w2n Yz ->w2n lim<=w2n h ->YED fin lim bs bt ->
exists next,Yo lookup next/\w2n h<=w2n next<=w2n Yz/\YED lookup lim bs bt) /\
forall h,Yo fin h ->w2n cur<=w2n h<=w2n Yz ->YPL fin owner tab cur ct ce ->exists next,Yo lookup next/\w2n h<=w2n next<=w2n Yz/\YPL lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
destruct(Yeej input ctxt s0 k wrapper lower D Site U P Cut)as(sys&st&fin&rv&lookup&codefin&cv&ready&target&owner&tab&ct&ce&cur&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&TargetSys&Target&Base&SysTime&Cr&Ar&FinFrame&Prefix&Rest).
exists sys,st,fin,rv,lookup,codefin,cv,ready,target,owner,tab,ct,ce,cur.
do 17(split;[assumption|]). split;[|exact Rest].
intros limit Cut' Prior;apply(sponge_prefix_frame sys st limit owner);try assumption.
apply Prefix;destruct Prior as(bs&bt&_&_&Low&Gap&Fit&_);assert(112<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End Qb0P.

Module Qb0Q.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QHj Qau Qaj Qaf QaV Q1w.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QZ QaZC Qgg Qj0 QQl Q7D QcE Qno QP4 Qf7 Qvp.
Theorem Yeel input ctxt s0 k sys st t addr rv lower limit owner tab hp ct ce:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycz st limit ->w2n limit<=w2n owner ->YPL st owner tab hp ct ce ->
Yo st hp ->w2n hp<=w2n Yz ->YPL t owner tab hp ct ce.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit R Ptr Hi.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs&block&B&Slot&Low&Gap&Fit&All).
assert(Empty:Yzt st limit block 20 24 YzV)by(first[exact All|exact(proj1 All)]).
destruct(Yph block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en&fin&before&last&v&ReadAt&Fr&Actual&Read&Next&_&AfterAt&End&Eq)].
- change(YPL(Yl t)owner tab hp ct ce);rewrite Eq;exact R.
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yan en bs 72 block)by(change(Yan(Yl en)bs 72 block);rewrite Fr;exact Slot).
assert(Te:Yzt en limit block 20 24 YzV)by(change(Yzt(Yl en)limit block 20 24 YzV);rewrite Fr;exact Empty).
destruct(YcTD en fin limit bs block v Me Be Se Low Gap Fit Te Read)as(G&_).
assert(Re:YPL en owner tab hp ct ce)by(change(YPL(Yl en)owner tab hp ct ce);rewrite Fr;exact R).
destruct(YcPa en fin bs block limit 20 24 v Me Be Se Te Read)as(_&_&Keep).
assert(Rf:YPL fin owner tab hp ct ce)by(apply(YcwG en fin owner tab hp ct ce Re);[now rewrite G|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Read))))|intros;apply Keep;lia]).
assert(Rb:YPL before owner tab hp ct ce)by(change(YPL(Yl before)owner tab hp ct ce);rewrite Next;exact Rf).
assert(H:Yo before hp)by(change(Yo(Yl before)hp);rewrite Next;change(Yo fin hp);unfold Yo;rewrite G;change(Yo(Yl en)hp);rewrite Fr;exact Ptr).
assert(Bb:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl before))(strlit "bs")=Some(ValWord bs));rewrite Next;change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite G;exact Be).
pose proof(Yn _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(Yn _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaO _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(Ycwx input ctxt s0 k sys after_block_read before D Root Sub)as(b&nib&Bo&Nib&Older);rewrite Bb in Bo;injection Bo as<-.
pose proof(YP _ _(proj1 M)_ _ Visit)as C.
change(YPL(Yl t)owner tab hp ct ce);rewrite Eq;change(YPL last owner tab hp ct ce).
destruct(evaluate_invariants _ _ _ _ End)as(Dom&_&Byte&_).
apply(YcwG before last owner tab hp ct ce Rb);[|exact Dom|exact Byte|].
+exact(Yap _ _(proj1 message_transaction_pointer) (after_block_read,before)C eq_refl _ _ End).
+intros a Lo Room _;apply(YjQ before last a rv C);[|exact End].
apply(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Visit H Hi Room Nib);try assumption;lia.
Qed.
End Qb0Q.

Module Qb0R.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QHj Qau Qaj Qaf QaV Q1w.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QZ QaZC Qgg Qj0 QQl Q7D QcE.
Theorem Yeem input ctxt s0 k sys st t addr rv lower limit owner ct ce hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycz st limit ->w2n limit<=w2n(owner:word 64) ->w2n owner+72<=w2n(ct:word 64) ->w2n(ce:word 64)<=w2n(hp:word 64) ->
Ysn st owner ct ce ->YaJ(w2n hp)(globals st) ->
Ysn t owner ct ce/\exists bs tab cur,Yo t cur/\w2n hp<=w2n cur<=w2n Yz/\YED t limit bs tab.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit Gap CodeEnd R(base&Ptr&Floor&Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs&tab&B&Slot&Low&Before&Fit&All).
assert(Empty:Yzt st limit tab 20 24 YzV)by(first[exact All|exact(proj1 All)]).
pose proof(proj1(proj2(proj2 R)))as CFit.
assert(L:YED st limit bs tab)by(exact(conj B(conj Slot(conj Low(conj Before(conj Fit(or_introl Empty))))))).
destruct(Yph block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en&fin&before&last&v&ReadAt&Fr&Actual&Read&Next&_&AfterAt&End&Eq)].
- split;[change(Ysn(Yl t)owner ct ce);rewrite Eq;exact R|].
exists bs,tab,base;split;[change(Yo(Yl t)base);rewrite Eq;exact Ptr|split;[lia|change(YED(Yl t)limit bs tab);rewrite Eq;exact L]].
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yan en bs 72 tab)by(change(Yan(Yl en)bs 72 tab);rewrite Fr;exact Slot).
assert(Te:Yzt en limit tab 20 24 YzV)by(change(Yzt(Yl en)limit tab 20 24 YzV);rewrite Fr;exact Empty).
destruct(YcTD en fin limit bs tab v Me Be Se Low Before Fit Te Read)as(G&Lt).
assert(Re:Ysn en owner ct ce)by(change(Ysn(Yl en)owner ct ce);rewrite Fr;exact R).
assert(O:YcRX en owner ct).
{ exists bs,tab,limit;split;[exact Be|split;[exact Se|split;[exact Te|split;[rewrite Yq by(pose proof(w2n_lt ct);lia);lia|lia]]]]. }
pose proof(YcRY en fin owner ct ce v Me Re O Read)as Rf.
assert(Rb:Ysn before owner ct ce)by(change(Ysn(Yl before)owner ct ce);rewrite Next;exact Rf).
assert(Lb:YED before limit bs tab)by(change(YED(Yl before)limit bs tab);rewrite Next;exact Lt).
assert(H:Yo before base)by(change(Yo(Yl before)base);rewrite Next;change(Yo fin base);unfold Yo;rewrite G;change(Yo(Yl en)base);rewrite Fr;exact Ptr).
pose proof(Yn _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(Yn _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaO _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(Ycwx input ctxt s0 k sys after_block_read before D Root Sub)as(b&nib&Bo&Nib&Older).
rewrite(proj1 Lb)in Bo;injection Bo as<-.
pose proof(Ycx0 input ctxt s0 k before last base nib owner ct ce lower rv D Visit Rb H Hi ltac:(lia)ltac:(lia)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Prev Saved End ltac:(lia))as Rlast.
destruct(Ycyu input ctxt s0 k sys before last base limit bs tab lower rv D Root Sub H Hi ltac:(lia)Lb Prev Saved End ltac:(lia))as(h&Hp&Bounds&Final).
split;[change(Ysn(Yl t)owner ct ce);rewrite Eq;exact Rlast|exists bs,tab,h;split;[change(Yo(Yl t)h);rewrite Eq;exact Hp|split;[lia|change(YED(Yl t)limit bs tab);rewrite Eq;exact Final]]].
Qed.
End Qb0R.

Module Qb0S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qio Qlb QkH Qc1 QdS Qaf Qav QHj QcE Qbc QdI Qan QkZ Q85 Q4K.
Lemma Yeen {F}(s:state 64 F)tab ks ns ord pos size stride cap(hp:word 64) (owns:word 64->N->Prop):
YdE s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->
(forall b len,owns b len ->w2n hp<=w2n b) ->YvH owns tab stride ks ns ord cap.
Proof.
intros((_&Nend&_) &Gap&Kend&_)End Above b len Own;specialize(Above _ _ Own).
unfold YnB;repeat split;right;lia.
Qed.
Lemma Yeeo {F}(s:state 64 F)hp bs tab(owns:word 64->N->Prop):
YED s hp bs tab ->(forall b n,owns b n ->w2n hp<=w2n b) ->Yx4 s hp bs tab owns.
Proof.
intros(B&S&Low&Gap&Fit&Shape)Above;split;[exact B|split;[exact S|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n Own;right;specialize(Above _ _ Own);lia.
- destruct Shape as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_)|(ks&ns&ord&half&pos&next&Ready&Props)].
+left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exact(Yeen s _ _ _ _ _ _ _ _ hp owns Lay End Above).
+right;exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready Props)].
destruct Props as(_&_&_&_&_&_&End);exact(Yeen s _ _ _ _ _ _ _ _ hp owns(proj1(proj1 Ready))End Above).
Qed.
Theorem Yeep {F}(s t:state 64 F)hp owner tab stop buf ret bs bt limit:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ysn s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
YED s limit bs bt ->w2n limit<=w2n buf ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YED t limit bs bt.
Proof.
intros M H Hi Row Low Gap Stop K End Layout Before Run.
set(owns:=fun b:word 64=>fun n:N=>w2n limit<=w2n b).
apply(YcTM t limit bs bt owns).
exact(YcwO s t hp owner tab stop buf ret bs bt owns limit M H Hi Row Low Gap Stop K End
(Yeeo s limit bs bt owns Layout(fun b n A=>A))Before ltac:(unfold owns;lia)Run).
Qed.
End Qb0S.

Module QZn.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qdn Qcw QHj Q1w Qaz Qca QLu QeK QaYA QiB Qi2 Qcq QaYD QrW Qac Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt.
Theorem Yeeq input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhe wrapper ->lower<=clock wrapper ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists sys ready,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yla ready/\follows_route YF9 Yla ready Yhe wrapper/\
((exists bs bt buf owner addr ct ce limit next,Yo ready next/\w2n next<=w2n Yz/\w2n limit<=w2n next/\(w2n buf+64<=w2n owner/\FLOOKUP(globals wrapper)(strlit "sk_buf")=Some(ValWord buf)) /\
YED ready buf bs bt/\YPL ready owner addr limit ct ce/\(Ysn ready owner ct ce \/YcaN ready owner ct ce)) \/exists first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first/\YcvI first sys).
Proof.
intros D start Site Cut U P.
destruct(Yeek input ctxt s0 k wrapper lower D Site U P Cut)as(sys&st&fin&rv&lookup&codefin&cv&ready&target&owner&addr&ct&ce&limit&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&Target&Base&SysTime&Cr&Ar&Prefix&Carry&Slice&AM).
exists sys,ready;split;[exact Root|split;[exact Ready|split;[exact Route|]]].
destruct(Ycvj input ctxt s0 k sys lower D Root ltac:(lia)U P)as(first&buf&Visit&Key&Shape&Cases).
destruct Cases as[->|Past];[left|right;exists first;auto].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ycvi start sys M(Yae _ _ _ D)Root)as(key&base&H&Gap&Stable).
unfold Yo in H,Base;rewrite Base in H;injection H as<-.
pose proof(Stable _ _(reached_root _ _))as B;rewrite Key in B;injection B as<-.
pose proof(Prefix buf ltac:(lia)Shape)as St.
pose proof Ar as(_&_&O&T&CE&Limit&_).
pose proof(Yeel input ctxt s0 k sys st fin target rv lower buf owner addr limit ct ce D Root At Target Run ltac:(lia)U P St ltac:(lia)Ar Ptr Hi)as Rf.
assert(Credit:YaJ(w2n limit)(globals st))by(exists limit;split;[exact Ptr|lia]).
destruct(Yeem input ctxt s0 k sys st fin target rv lower buf owner ct ce limit D Root At Target Run ltac:(lia)U P St ltac:(lia)ltac:(lia)Limit Cr Credit)as(R&bs&bt&cur&Ph&Bounds&L).
destruct(AM cur Ph Bounds Rf)as(next&Pn&Room&A').
destruct(Slice cur buf bs bt Ph(proj2 Bounds)ltac:(lia)L)as(n&Other&_&Bl).
unfold Yo in Pn,Other;rewrite Pn in Other;injection Other as<-.
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Look)).
pose proof(Carry R)as Rl;pose proof(Stable _ _ Look)as Sk.
assert(Low:88<=w2n owner)by(destruct Shape as(b&x&_&_&Low&Gap' &Fit&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia).
pose proof(YcwQ lookup codefin next owner ct ce buf cv addr limit Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)A' Code)as Adone.
pose proof(Yeep lookup codefin next owner ct ce buf cv bs bt buf Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Bl(N.le_refl _)Code)as Bdone.
destruct(Ycvz lookup codefin next owner ct ce buf cv Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Code)as(Post&Cdone).
exists bs,bt,buf,owner,addr,ct,ce,limit,next;split;[change(Yo(Yl ready)next);rewrite Frame;exact Post|split;[lia|split;[lia|split;[exact(conj Gap(Stable _ _(Yn _ _ _ _ _ _ Ready(YdO _ _ _ _ _ Route))))|]]]].
change(YED(Yl ready)buf bs bt/\YPL(Yl ready)owner addr limit ct ce/\(Ysn(Yl ready)owner ct ce \/YcaN(Yl ready)owner ct ce));rewrite Frame;auto.
Qed.
End QZn.

Module Qb0T.
Import QBA QdQ QaL Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbv QU.
Import Parameters.
Import QG QQ Qag QaY Qa7 Qad Qae.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import Qau QY Qav.
Import alignment.
Import Qdn Qmb QJ7 Qpx Qfc Qe3 Qks Qb7.
Import extra.
Import option.
Import Qi1 QCb QcN.
Import asm.
Import list.
Import alist.
Import Qb0K Qfa Qfk QmI Qbz Q6k Q8P.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qb7 QaL QG Qag.
Import asm.
Import QU Qfa Qa7 Qdn QaY QY Qfk Qav Qae QQ Qbv.
Import Parameters.
Import lemmas.
Import QmI Qi1 QuJ.
Import extra.
Import option.
Import Qai Qab Qad Qau Qaj.
Import SourceSemantics.
Import QaH.
Import alignment.
Import Qmb QuJ QrA QmI Qbv Qpx QJ7 QBA QCb Qi1 QcN QaH Qb8 Qbz Qks QaNZ Qb0K Q8P Qb0O.
Local Opaque Yi guestAst.

 
Definition Yeer {F}(s:state 64 F)(msg bs te tab ak:word 64):=
YgX s msg te/\Yan s msg 152 tab/\Yan s msg 160 ak/\
Yd6 s tab/\Yd6 s ak/\YfV s msg bs.
Lemma Yees {F}(s t:state 64 F)msg bs te tab ak(h:word 64):
Yeer s msg bs te tab ak ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->w2n ak+88<=w2n h ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->Yeer t msg bs te tab ak.
Proof.
intros((Mf&Gap&Mte&Zte) & (D1&C1) & (D2&C2) &E1&E2& (ptr&Pl&Ph&R24&R32&R104&R136&Rz))L1 L2 L3 Dm Keep.
pose proof(w2n_lt h)as Hh.
assert(Cell:forall b off,w2n b+off+8<=w2n h ->Yj t b off=Yj s b off).
{ intros b off B;unfold Yj;apply Keep;rewrite Yedw by lia;lia. }
split;[split;[exact Mf|split;[exact Gap|split;[rewrite Cell by lia;exact Mte|rewrite Cell by lia;exact Zte]]]|].
split;[split;[rewrite Dm;exact D1|rewrite Cell by lia;exact C1]|].
split;[split;[rewrite Dm;exact D2|rewrite Cell by lia;exact C2]|].
split;[unfold Yd6 in*;rewrite Cell by lia;exact E1|].
split;[unfold Yd6 in*;rewrite Cell by lia;exact E2|].
exists ptr;split;[exact Pl|split;[exact Ph|]].
split;[rewrite Cell by lia;exact R24|split;[rewrite Cell by lia;exact R32|split;[rewrite Cell by lia;exact R104|split;[rewrite Cell by lia;exact R136|]]]].
intros j J;rewrite Cell by lia;exact(Rz j J).
Qed.
Lemma Yeet {F}(s t:state 64 F)msg bs te tab ak:
Yeer s msg bs te tab ak ->memory t=memory s ->memaddrs t=memaddrs s ->Yeer t msg bs te tab ak.
Proof.
intros((Mf&Gap&Mte&Zte) & (D1&C1) & (D2&C2) &E1&E2& (ptr&Pl&Ph&R24&R32&R104&R136&Rz))Mem Dm.
unfold Yeer,YgX,Yan,Yd6,YfV,Yj in*;rewrite Mem,Dm.
repeat split;try assumption;exists ptr;repeat split;assumption.
Qed.
Lemma Yeeu {F} q(s t:state 64 F):follows_route[seq_first;conditional_no]YdI s q t ->t=s.
Proof.
intros(b&u&Db&Run&b2&u2&Db2&Run2&_& ->).
rewrite(proj2 YqO)in Db;cbn[descend]in Db;injection Db as<-.
rewrite(proj2 YqO)in Run;inversion Run;subst.
inversion Run2;subst;reflexivity.
Qed.
 
End Qb0T.

Module Qb0U.
Import QaA QCb Qbp Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qa8 QZ Qf3 Qcr QaI Qgr Qjw QbO Qco Qva QbI.
Definition Yeev {F}(s:state 64 F)bo:=exists bs pl rows n arr,
sourceBase<=w2n bs/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YFt s bs pl rows n bo arr/\
w2n YG<=w2n bs/\w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n bo.
End Qb0U.

Module Qb0V.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC Qbs Qb0U Qabq.
Theorem Yeew input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b first bo,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)first/\
FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\Yeev first bo/\
(first=sys \/Y2l YkN b YoU first sys).
Proof.
intros D start Sys Cut U P.
destruct(YczA input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ymz input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(YczJ b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&Bs&_&_&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct J as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&Fields&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
exists b,first,bo;split;[exact Visit|split;[exact At|split;[exact(proj1 Fields)|split;[|exact Which]]]].
exists bs,pl,rows,n,arr;split;[lia|split;[exact B|split;[exact Prepared|split;[exact Floor|split;[exact(proj1(proj2 Group))|lia]]]]].
Qed.
End Qb0V.

Module QKd.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qak QbD QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QeB QbE QQ Qav QbK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qak QbD QU QgN QaT Qfa Qc5 QaN QbE QaP Qbx Qax Qdi Qdn QaY Qbl.

 
Fixpoint psize(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>S(psize a+psize b)
|Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>S(psize a)
|_=>1 end.
Definition Yrp f(b:prog 64):bool:=match FLOOKUP Yi f with Some(_,(body,_))=>negb(Nat.eqb(psize body)(psize b))|None=>true end.
Fixpoint route_distinct(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r a
|seq_second::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r b
|conditional_yes::r,If _ a _=>route_distinct r a
|conditional_no::r,If _ _ b=>route_distinct r b
|declaration_tail::r,Dec _ _ _ b=>route_distinct r b
|binding_tail::r,DecCall _ _ f _ b=>Yrp f b&&route_distinct r b
|_,_=>false end.
Lemma Yeex {F}(s:state 64 F)f args b1 ls1 rt1 b2 ls2 rt2:
QJ.entry_call s f args b1 ls1 rt1 ->QJ.entry_call s f args b2 ls2 rt2 ->b1=b2/\ls1=ls2/\rt1=rt2.
Proof. intros(v1&A1&L1&_)(v2&A2&L2&_);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma Yeey {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->Yrp f b=false.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold Yrp.
destruct(FLOOKUP Yi f)as[[ps[body r]]|];[|discriminate L].
destruct(_&&_)%bool;[injection L as ->_ _;rewrite Nat.eqb_refl;reflexivity|discriminate L].
Qed.
Lemma Yeez {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s a u1 ->child_run(Seq a c)s a u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s a u ->u=s).
{ intros u R;inversion R;subst;[reflexivity|rewrite Nat.eqb_refl in D;discriminate D]. }
rewrite(L _ R1),(L _ R2);reflexivity.
Qed.
Lemma Yef0 {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s c u1 ->child_run(Seq a c)s c u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s c u ->evaluate(a,s)=(None,u)).
{ intros u R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. }
pose proof(L _ R1)as E1;pose proof(L _ R2)as E2;rewrite E1 in E2;injection E2 as E;exact E.
Qed.
Lemma Yef1 {F} k sh e b(s u1 u2:state 64 F):child_run(Dec k sh e b)s b u1 ->child_run(Dec k sh e b)s b u2 ->u1=u2.
Proof.
intros R1 R2;inversion R1 as[x sh1 e1 p1 s1 v1 E1 _| | | | | | | | |];subst.
inversion R2 as[x sh2 e2 p2 s2 v2 E2 _| | | | | | | | |];subst.
rewrite E1 in E2;injection E2 as<-;reflexivity.
Qed.
Lemma Yef2 {F} g a c x(s u1 u2:state 64 F):child_run(If g a c)s x u1 ->child_run(If g a c)s x u2 ->u1=u2.
Proof. intros R1 R2;inversion R1;subst;inversion R2;subst;reflexivity. Qed.
Lemma Yef3 {F} k sh f args q(s u1 u2:state 64 F):code s=Yi ->Yrp f q=true ->
child_run(DecCall k sh f args q)s q u1 ->child_run(DecCall k sh f args q)s q u2 ->u1=u2.
Proof.
intros C D R1 R2.
assert(L:forall u,child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\u=set_var k val(set_locals(locals s)z)).
{ intros u R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>rewrite(Yeey _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. }
destruct(L _ R1)as(b1&l1&r1&v1&z1&E1&V1& ->).
destruct(L _ R2)as(b2&l2&r2&v2&z2&E2&V2& ->).
destruct(Yeex _ _ _ _ _ _ _ _ _ E1 E2)as(<- & <- &_).
rewrite V1 in V2;injection V2 as<- <-;reflexivity.
Qed.
Strategy opaque[Yrp].
Theorem Yef4 {F} ds:forall p(s t1 t2:state 64 F)q,code s=Yi ->route_distinct ds p=true ->
follows_route ds p s q t1 ->follows_route ds p s q t2 ->t1=t2.
Proof.
induction ds as[|d r IH];intros p s t1 t2 q C Dst F1 F2;[destruct F1 as(_& <-);destruct F2 as(_& <-);reflexivity|].
destruct F1 as(b1&u1&D1&R1&T1);destruct F2 as(b2&u2&D2&R2&T2).
rewrite D1 in D2;injection D2 as<-.
destruct d,p;cbn[descend]in D1;try discriminate D1;injection D1 as<-;cbn[route_distinct]in Dst;
try(apply andb_true_iff in Dst as[Dh Dst]).
- apply negb_true_iff in Dh;rewrite(Yeez _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(Yfb _ _ _ _ C R2)Dst T1 T2).
- apply negb_true_iff in Dh;rewrite(Yef0 _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(Yfb _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yef2 _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(Yfb _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yef2 _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(Yfb _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yef1 _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(Yfb _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yef3 _ _ _ _ _ _ _ _ C Dh R1 R2)in T1;exact(IH _ _ _ _ _(Yfb _ _ _ _ C R2)Dst T1 T2).
Qed.

 
Definition sys_bad:=[strlit "process_unchecked_system_transaction";strlit "process_checked_system_transaction";strlit "execute_block";strlit "process_general_purpose_requests";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaG YLS sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],DecCall _ _ f _ q=>YLS p&&sys_allowed f&&excludes_site YLS sys_allowed q
|seq_first::r,Seq a b=>negb(YLS p) &&excludes_site YLS sys_allowed b&&rel_check r a
|seq_second::r,Seq a b=>negb(YLS p) &&excludes_site YLS sys_allowed a&&rel_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(YLS p) &&rel_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(YLS p) &&sys_allowed f&&rel_check r b
|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yi ->reached p s q w ->YLS q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya2 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(Yfb _ _ _ _ C Step)as Ct.
inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;
apply negb_true_iff in Chk;congruence. }
pose proof(Yfb _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;
inversion Step;subst;
try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaT _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=spine_route YLS(Yh guestFn_process_unchecked_system_transaction).
Example sys_route_checked:rel_check sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true/\ route_distinct sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true/\YLS Yhe=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem Yef5 {F}(sys w1 w2:state 64 F):code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe w1 ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk&Dst&Mk).
exact(Yef4 _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End QKd.

Module QNF.
Import Qaz QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ Qaa Qbx QaY Qad.
Import SourceSemantics.
Import Qab Qaj QaQ.
Import lemmas.
Import Qau Qan Qc8 Qac Qca QaW.
Import alignment.
Import Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import QG.
Import asm.
Import QbD QU Qdn QaY QQ Qbx QjY Qaz QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ Qaa Qbx QaY Qad.
Import SourceSemantics.
Import Qab Qaj QaQ.
Import lemmas.
Import Qau Qan Qc8 Qac Qca QaW.
Import alignment.
Import Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo QBs Qu0 Qxj Qcw QgK Qx1.
Import extra.
Import asm.
Import Qdn QiB Qc1 Qaz QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ Qaa Qbx QaY Qad.
Import SourceSemantics.
Import Qab Qaj QaQ.
Import lemmas.
Import Qau Qan Qc8 Qac Qca QaW.
Import alignment.
Import Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn QjY.
Import extra.
Import asm.
Import Qb1 QgK Qca QBs Qu0 QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ Qaa Qbx QaY Qad.
Import SourceSemantics.
Import Qab Qaj QaQ.
Import lemmas.
Import Qau Qan Qc8 Qac Qaz Qca QaW.
Import alignment.
Import Qbs Qb1 Qcw QgK QFb Qsm QiL.
Import extra.
Import asm.
Import Qbo Qn4.
Import alist.
Import QFb QiL QKd.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].

 
Lemma Yef6 {F} a c(s u:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u ->evaluate(a,s)=(None,u).
Proof. intros D R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. Qed.
Lemma Yef7 {F} k sh f args q(s u:state 64 F):code s=Yi ->Yrp f q=true ->
child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\shape_of val=sh/\u=set_var k val(set_locals(locals s)z).
Proof.
intros C D R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>rewrite(Yeey _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption]|reflexivity]]].
Qed.
Example sys_route_split:sys_route_edges=seq_second::binding_tail::YF9.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yef8 {F}(sys sc:state 64 F):code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe sc ->
exists mid ls rt ev ef,evaluate(Qc1.fresh_tx_call,sys)=(None,mid) /\
QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt/\
evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(Return ev),ef) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Y4d mid/\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yla(set_var(strlit "code")ev(set_locals(locals mid)ef)) /\
follows_route YF9 Yla(set_var(strlit "code")ev(set_locals(locals mid)ef))Yhe sc.
Proof.
intros C R;destruct sys_route_checked as(Chk&Dst&Mk).
pose proof(rel_sound _ _ _ _ _ Chk C R Mk)as Route;rewrite sys_route_split in Route,Dst.
change(Yh guestFn_process_unchecked_system_transaction)with(Seq Qc1.fresh_tx_call Y4d)in Route,Dst,R|-*.
destruct Route as(b1&u1&D1&R1&b2&u2&D2&R2&Rest).
cbn[descend]in D1;injection D1 as<-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[D0 Dst];apply negb_true_iff in D0.
pose proof(Yef6 _ _ _ _ D0 R1)as Fresh.
change Y4d with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yla)in D2,R2,Dst.
cbn[descend]in D2;injection D2 as<-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[Db _].
pose proof(Yfb _ _ _ _ C R1)as Cm.
destruct(Yef7 _ _ _ _ _ _ _ Cm Db R2)as(body&ls&rt&ev&ef&Ent&Run&_& ->).
assert(Eb:body=Yh guestFn_ext_code_of).
{ destruct Ent as(vs&_&L&_);unfold lookup_code in L;rewrite Cm in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst body.
pose proof(reached_child _ _ _ _ _ _(reached_root _ sys)R1)as Rmid.
exists u1,ls,rt,ev,ef;split;[exact Fresh|split;[exact Ent|split;[exact Run|split;[exact Rmid|split;[|exact Rest]]]]].
exact(reached_child _ _ _ _ _ _ Rmid R2).
Qed.

Lemma Yef9 {F}(x:state 64 F)ls rt:code x=Yi ->
QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->
exists target,Ya x(strlit "target")target/\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C(vs&A&L&_).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals x)(strlit "target"))as[v|]eqn:V in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as Els _;subst ls|discriminate L].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye9 v(eq_sym Sh))as(w& ->);exists w;split;[exact V|].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
 


 
End QNF.

Module Qb0W.
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].

 
End Qb0W.

Module Qb0X.
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5 QKd QNF QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC Qbs Qb0U Qabq QaA QCb Qbp QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qa8.

Import QaI Qgr Qjw Qva QbI Q7I Qb0V Qb0U Qdq QaM QKd QNF Qb0W.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].

 
End Qb0X.

Module Qb0Y.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaL QG Qag.
Import asm.
Import QU Qfa Qc5 QbE Qaf.
Import Parameters.
Import QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import list.
Import Qck Qfk.

Import QdQ Qai QY Qmb Qe3 Qks QgH.


Import QCW Qbz Q6k.

Import QlR Qdn Qb0O Q8P Q5r Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem YefA {F}(start x:state 64 F)msg:code start=Yi ->
reached QG.entry_call start root_open x ->Ya x(strlit "msg")msg ->
exists en,reached QG.entry_call start Ych en/\Ya en(strlit "msg")msg/\Yy x=Yy en/\reached Ych en root_open x.
Proof.
intros C Site Msg;destruct root_parent_chain as(A&B&D&G).
destruct(Yki _ _ _ _ _ A C Site eq_refl)as(s1&At1&E1).
destruct(Yki _ _ _ _ _ B C At1 eq_refl)as(s2&At2&E2).
destruct(Yki _ _ _ _ _ D C At2 eq_refl)as(s3&At3&E3).
destruct(Yki _ _ _ _ _ G C At3 eq_refl)as(en&At&E).
assert(Path:reached Ych en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbQO YbQM)en YbQM s3)in E.
inversion E;subst;match goal with R:evaluate(YbQO,_)=(None,_) |- _=>apply YbQS in R;subst end.
unfold YbQM in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQL in E2;inversion E2;subst;unfold YbQK in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem YefB {F} mark fn body arg sites(start en:state 64 F):
YbRp mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->
exists p s m,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yy en=Yy s/\reached p s body en.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Yf8 _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbRl in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc5 _ _ _ _ _ C At Marked)as Member;change(List.In p(YTH fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye9 v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qb0Y.

Module Qb0Z.
Import QZ QBA Qbp QaA QdQ.

Import QaL Qaz QaV.

Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah Qbv QU.
Import Parameters.
Import QG Qag QQ Qaa QbC QaY Qa7 Qad Qae.
Import SourceSemantics.
Import Qab Qaj Qbd QaQ QdS.

Import lemmas.
Import Qau QY Qan Qc8.

Import QaM Qav.

Import Qb5.

Import Qdw Qdq Qac.

Import Qbb Qas Qca QaW.

Import alignment.
Import Qcl Qbs Qb1.

Import QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Qdn Qmb QJ7 Q7P Qpx Q6U Qfc Qe3.

Import Qks Qa3.

Import Qb7.

Import extra.
Import option.

Import Qar Qi1.

Import QCb.

Import QgH.
Import asm.
Import list.
Import alist.

Import Q6m.

Import Qfa.

Import Qfk QmI.

Import QCW.

Import Qbz.

Import Q6k.

Import Q8P QuJ.

Import QrA Qb8 QaNZ Qb0O.

Import QrW.

Import QZn Qb0T.

Import ffi.

Import Qc1.

Import QjY QBs.

Import QFL Qdq QaM QIk.

Import QKd QNF.

Import Qb0V.

Import Qar QaV.

Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah Qbv QU.
Import Parameters.
Import QG Qag QQ Qaa QbC QaY Qa7 Qad Qae.
Import SourceSemantics.
Import Qab Qaj Qbd QaQ QdS.

Import lemmas.
Import Qau QY Qan Qc8.

Import QaM Qav.

Import Qb5.

Import Qdw Qdq Qac Qaz Qbb Qas Qca QaW Qbs Qcl QjY.
Import alignment.
Import QFL.





Import Qc1 QIk Qic Qar Qbs Qb1 QKd QNF.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].

 
Definition YefC {F}(s:state 64 F)(bs pl rows n bo arr log:word 64)(region:builder_region):=
exists hp items,Yo s hp/\List.Forall2(YaR s bs)(block_rows++[YaF])items/\
YdP s hp(Ybq bs pl rows n log bo arr region hp)items/\List.NoDup(map Yx items) /\
forall b len,Ybq bs pl rows n log bo arr region hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.




Theorem YefD {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->YefC s bs pl rows n bo arr log region ->
exists hp stop old fresh,Yo s hp/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz/\
List.Forall2(YaR t bs)(block_rows++[YaF])old/\List.Forall2(YaR t hp)tx_rows fresh/\
List.NoDup(map Yx(old++fresh)) /\YdP t stop(Ydi(Ybq bs pl rows n log bo arr region hp)hp)(old++fresh) /\
w2n bs+80<=w2n hp/\w2n hp+72<=w2n stop/\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall b len,Ydi(Ybq bs pl rows n log bo arr region hp)hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0(hp&old&H&Bind&Group&Unique&Bounds).
destruct(YtI start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T& (Bg&Dom&Byte&Cells)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YNr start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YcnB t hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)
as(fresh&Slots&Layout).
exists hp,stop,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(YczQ s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind).
- split;[exact(YczG s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
+apply(YczK s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
Theorem YefE {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
YefC s bs pl rows n bo arr log region ->exists tx,YaZ t bs pl rows n bo arr tx log region.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(YefD start s t lower bs pl rows n bo arr log region M Base At U P Cut Run Low Init)
as(tx&hp&old&fresh&_&Ts&Hp&Al&Hi&Block&Tx&Unique&Group&Bfit&Tfit&G&Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.


Import QgH Qb0Y.





 
End Qb0Z.

Module Qb0a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qch Qbr Qdu.
Import extra.
Import Qag QaU Qbq QDT Qhu QaP.

Import Qxr QB4 Qn1 Qbw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section Prefix.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>YkF bo arr pl rows n bs cells s).






End Prefix.
End Qb0a.

Module Qka.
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
Import QJ Qaf Qaa Qbr QaN.
Lemma cut_path_reaches {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply Yn;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];
eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
End Qka.

Module Qb0b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qch Qbr Qdu.
Import extra.
Import Qag QaU Qbq QDT Qhu QaP Qbw Qxr QB4 QBA Qbp QaA QdQ Qbf QaL QcI Qaz Qgo QfD QZ Qg5 QgX.
Import Qeq Qah QcG Qe0 Qfh QcU QdN QaS Qdx QcY ProtectedGlobal Qby Qco.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qao QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qea QhJ Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 Qcz Qdv Qq4 QkZ QMB Qem QeE QqK QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z.


Import Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QmA QLN QxI QxO Qgu QEW QOa Qcx QCI Qpt QcZ Qrg QDk Qji Qkn QSx QjB Qbe QaX QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ.

Import Qbm Qce Qa9S Qa9T QDS.

Import QV0 QV1 Q2n QFu Qnu QLF QaNy QaO1 QaZ7 QaS2 QaYE Q4K QaZ8 QaZB QaYa QaYd QaNR QaYN Q2G QaZE QaNj.

Import Qb0a QB4 Qcc Qbg QdP QAv Qds QDT QH8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 




Definition YefF:=map strlit["tx_chain_id";"validate_transaction";"calculate_total_blob_gas";"fee_mul";"min";"u256_sub";"tx_has_access_list";"tx_is_blob";"tx_is_setcode"].
Definition YefG f:=existsb(fun k=>bool_decide(f=k))YefF.
Example prefix_readers_checked:forallb(arithmetic_reader 8)YefF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YefH {F}:@read_env F YefG.
Proof.
intros f R;apply(YbQ 8);unfold YefG in R;apply existsb_exists in R as(k&In&E).
apply bool_decide_spec in E;subst k;pose proof prefix_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition prefix_writers:=map strlit["encode_transaction";"alloc";"recover_sender_with_chain_id";"check_transaction";"get_account";
"calculate_blob_gas_price";"increment_nonce";"set_account_balance";"te_new";"msg_new";"htab_new";"keccak256";"htab_set";"memcpy";"compute_contract_address"].
Definition YefI f:=existsb(fun k=>bool_decide(f=k))prefix_writers.
Definition YefJ(p:prog 64):=match p with panLang.Store _ _|panLang.StoreByte _ _|Assign Global _ _=>true|_=>false end.
Definition prefix_leaf p:=arithmetic_read_only YefG p||YefJ p.
Definition prefix_callee f:=YefG f||YefI f.

Fixpoint spine_pieces(mark:prog 64->bool)(p:prog 64):list(prog 64+prog 64):=
if mark p then[]else match p with
|Seq a b=>inl a::spine_pieces mark b|Dec _ _ _ b=>spine_pieces mark b|DecCall _ _ _ _ q=>inr p::spine_pieces mark q|_=>[]end.
Definition YefK leaf callee(x:prog 64+prog 64):=match x with
|inl a=>YeR leaf callee a|inr(DecCall _ _ f _ _)=>callee f|inr _=>true end.
Definition YefL leaf(x:prog 64+prog 64):=match x with inl a=>invariant_sites leaf a|inr q=>[q]end.
Definition YefM leaf mark p:=flat_map(YefL leaf)(spine_pieces mark p).

Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yy t=Yy s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool)(mark:prog 64->bool).
Theorem YefN p:
forallb(YefK leaf callee)(spine_pieces mark p)=true ->
(forall q,List.In q(YefM leaf mark p) ->leaf q=true ->YdW root start P q) ->
(forall q f args,List.In q(YefM leaf mark p) ->callee f=true ->YN q f args ->YcE root start P q f args) ->
spine_ok root start P mark p.
Proof.
induction p;intros Ck L C;unfold YefM in L,C;cbn[spine_ok spine_pieces]in Ck,L,C|-*;
destruct(mark _)eqn:Mk;try exact I;cbn[forallb flat_map YefK YefL]in Ck,L,C|-*;try exact I.
- exact(IHp Ck L C).
- apply andb_true_iff in Ck as(A&B);split.
+apply(YbPq root start P same leaf callee p1 A);intros;[eapply L|eapply C];try eassumption;apply in_or_app;left;assumption.
+apply IHp2;[exact B|intros;eapply L;[apply in_or_app;right;eassumption|assumption]|intros;eapply C;[apply in_or_app;right;eassumption|assumption|assumption]].
- apply andb_true_iff in Ck as(A&B);split.
+apply C with(f:=m0);[left;reflexivity|exact A|split;reflexivity].
+apply IHp;[exact B|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Sound.

Import Qsk Qou Qka.



Section Ordinary.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>YkF bo arr pl rows n bs cells s).
Definition YefO(s:state 64 F):=inv s/\mapped s/\be s=be start.
 
Definition YefP(s:state 64 F):=exists t,Yy t=Yy s/\YefO t.







Local Abbreviation sites:=(YefM prefix_leaf Ym0(Yde false)).
 


End Ordinary.
End Qb0b.

Module Qb0c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qch Qbr Qdu.
Import extra.
Import Qag QaU Qbq QDT Qhu QaP Qbw Qxr QB4 QBA Qbp QaA QdQ Qbf QaL QcI Qaz Qgo QfD QZ Qg5 QgX.
Import Qeq Qah QcG Qe0 Qfh QcU QdN QaS Qdx QcY ProtectedGlobal Qby Qco.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qao QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qea QhJ Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 Qcz Qdv Qq4 QkZ QMB Qem QeE QqK QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z Qds QdP Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QmA QLN QxI QxO Qgu QEW QOa Qcx QCI Qpt QcZ Qrg QDk Qji Qkn QSx QjB Qbe QaX QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ.

Import Qbm Qce Qa9S Qa9T QDS.

Import QV0 QV1 Q2n QFu Qnu QLF QaNy QaO1 QaZ7 QaS2 QaYE Q4K QaZ8 QaZB QaYa QaYd QaNR QaYN Q2G QaZE QaNj.

Import Qasn Qw5 QDZ Qdo QbK QaS.
Import Qb0b QB4 QaXx QagK Qax Qcr Qou Qek Qcc Qah ProtectedGlobal Qbw Qsk.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.


Lemma YefQ {F}(s:state 64 F)bo arr pl rows n bs cell idx:
YbP s bo arr pl rows n bs cell ->Yj s bo 64=panSem.Word idx ->
YIH s bo arr idx.
Proof.
intros(_& (j&J) &_)Value.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Value in W;injection W as<-;exact(Ycz7 _ _ _ _ J).
Qed.
Lemma YefR {F}(s:state 64 F)bo arr idx:
YIH s bo arr idx ->Yj s bo 64=panSem.Word idx.
Proof.
intros(h&buf&hdr&tab&_&_&_&_& (_&_&_&Fields) &_).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.

 
Definition YefS f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "htab_new").
Definition YefT:=map strlit["alloc";"htab_new";"te_new";"msg_new";"memzero"].
Definition YefU f:=existsb(fun k=>bool_decide(f=k))(YefT++[strlit "trap_with"]).
Example checked_factory_family:
forallb(YaG(YdVh(strlit "EvmErr"))YefU)(functions guestAst)=true/\
forallb YefU YefT=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YefV(b:prog 64):=forallb(fun k=>forallb(Qah.entry_ok k YefS)(functions guestAst) &&keeps_key k YefS b)Yhv.
Example keys_alloc:YefV(Yh guestFn_alloc)=true. Proof. vm_compute;reflexivity. Qed.


Example keys_htab:YefV(Yh guestFn_htab_new)=true. Proof. vm_compute;reflexivity. Qed.

Example keys_te:YefV(Yh guestFn_te_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_msg:YefV(Yh guestFn_msg_new)=true. Proof. vm_compute;reflexivity. Qed.
 
Definition YefW:=fold_left Yqa(map strlit["memzero";"te_new";"msg_new"])Ycum.
Lemma YefX {F} low:@Yso(YaJ low)F YefW.
Proof. exact(Yoz Yqa(@Yso(YaJ low)F)(@YCx _(YsE low)F)_ Ycum(Ycun low)). Qed.


Definition YefY(env:bool):=if env then strlit "te_new" else strlit "msg_new".
Definition YefZ(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
Lemma Yefa {F}(env:bool)(s t:state 64 F)ret:code s=Yi ->
evaluate(YefZ env,s)=(Some(panSem.Return ret),t) ->
exists m,Yo s m/\(w2n m<=w2n Yz ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C Run;destruct env;cbn[YefZ]in Run.
- destruct(new_environment_heap_prefix s t ret C Run)as(m&P&_&Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- destruct(Ybvn s t ret C Run)as(m&P&_&Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
Qed.

Lemma Yefb {F}(s t:state 64 F)f args b ls rt r:
code s=Yi ->List.In f YefT ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_factory_family as(Closed&Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(Yeq _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdVj _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.

Section Factories.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Cells:exists c,cells c.
Hypothesis Ms:mapped start.
Local Abbreviation inv:=(fun s:state 64 F=>YkF bo arr pl rows n bs cells s).
Local Abbreviation pinv:=(YefP start bo arr pl rows n bs cells).







Definition Yefc f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "htab_new") ||bool_decide(f=strlit "te_new") ||bool_decide(f=strlit "msg_new").



 





Local Abbreviation sites:=(YefM prefix_leaf Ym0(Yde false)).






 


End Factories.
End Qb0c.

Module QNO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QcE QHj Qaj Qau QP4 QaNi QaY6 QaYL QaYM.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4U QjY QaYN QbC QkZ Q85 QaNj QP4 QaYO QMt QaYX QaYK QaYZ QaNR Q2G QaYE Qq4 QMB QZ QY Qak Qaq QaZ9 QaZ8 QaZA QcG QH8 Qou Qf3 Qd6.
 
Theorem Yefd {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->Yo s hp ->YIH s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
let slot:=(arr+idx*n2w 16)%w in
exists next,globals t=globals s|+(strlit "heap_ptr",ValWord next) /\
w2n hp+8<=w2n next<=w2n Yz/\
memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w/\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->
memory t a=memory s a.
Proof.
intros M Hp(oldhp&buf&bs&tab&H&Sk&Lo&Sp& (Bo&BoEnd& (old&Ptr&Fit&Hi) &Flds) &Rows)Ix Run slot.
unfold Yo in Hp,H;rewrite Hp in H;injection H as<-.
rewrite Hp in Ptr;injection Ptr as<-.
destruct(Flds 56 arr(or_introl eq_refl))as(_&A).
destruct(Flds 64 idx(or_intror(or_introl eq_refl)))as(_&K).
destruct(Ycyy s t rv Run)as(len&Len).
destruct(Ycyn s t hp len rv M Hp Hi Len Run)as(pub&fin&next&Publish&Mt&Gt&Gp&Dom&Byte&Blob&Nn&Room&Limit&Keep).
assert(Fields:forall off w,off+8<=72 ->Yan s bo off w ->Yan pub bo off w).
{ intros off w Inside(D&W);split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }

assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply Yq;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(Ycyr pub fin bo arr idx hp len rv Bp(Fields 56 arr ltac:(lia)A)(Fields 64 idx ltac:(lia)K)Blob Nn Ne Publish)as(G&Count&Mem).
exists next;split;[now rewrite Gt,G|split;[lia|split;[now rewrite Mt|]]].
intros a Old X Y Z;rewrite Mt,(Mem a X Y Z);exact(Keep a Old).
Qed.

Import Qcr QaZB.
Lemma Yefe {F}(s t:state 64 F)bo arr idx rv:
mapped s ->YFj s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YFj t bo arr(idx+n2w 1)%w.
Proof.
intros M(hp&key&log&bs&tab&H&Sk&J&Cap&Low&Before&End&Gap&
(B&BoEnd& (old&Ptr&Fit&Hi) &Fields) &Rows)Count Run.
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&A).
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&I).
destruct(Ycyy s t rv Run)as(len&Len).
destruct(Ycyt s t hp bo arr idx bs tab(journal_output_regions key log bo arr)
len rv M H Hi Len B A I ltac:(lia)Fit Count(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))
(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Rows Run)
as(next&Hp&Size&G&Inc&Addr&Kept).
exists next,key,log,bs,tab;split;[exact Hp|].
split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[rewrite G,FLOOKUP_UPDATE;exact J|split;[rewrite G,FLOOKUP_UPDATE;exact Cap|]]].
repeat first[split;[assumption|]].
split;[|exact Kept].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v[E|[E|[]]];inversion E;subst;split;first[lia|assumption].
Qed.

Import QaO.
Lemma Yeff {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->Yo s hp ->YIH s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
forall b len,w2n b+len<=w2n hp ->YU b len bo 72 ->YU b len arr 128 ->
forall a,YB b len a ->memory t a=memory s a.
Proof.
intros M H Output Ix Run.
destruct(Yefd s t hp bo arr idx rv M H Output Ix Run)as(next&G&Span&Count&Keep).
destruct Output as(h&buf&bs&tab&Old&Sk&Lo&Gap& (B&BoEnd&top&Fields) &Rows).
destruct top as(q&Q&Fit&Hi).
unfold Yo in H,Old;rewrite H in Old,Q;injection Q as<-.
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;
pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in*;
repeat rewrite N.mod_small by lia;lia. }
assert(Plus:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(CountOff:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;pose proof(w2n_lt hp);lia).
intros b len FitB Out Arr a Cell;unfold YU in Out,Arr;unfold YB in Cell.
fold slot in Keep;apply Keep;[lia| | |];intro E;apply(f_equal w2n)in E;lia.
Qed.

Import Qas QbA Qdc.
Lemma Yefg {F}(s t:state 64 F)hp bo arr idx rv owns items:
mapped s ->Yo s hp ->YIH s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YdP s hp owns items ->owns bo 72 ->owns arr 128 ->
exists next,Yo t next/\w2n hp<=w2n next<=w2n Yz/\YdP t next owns items.
Proof.
intros M H Out Ix Run Group Bo Arr.
destruct(Yefd s t hp bo arr idx rv M H Out Ix Run)as(next&G&Span&Count&Frame).
exists next;split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yw6 s t hp next owns items Group ltac:(lia)D B).
intros q b len a In Seg Cell.
destruct(proj1 Group q In)as(Ready&Apart).
destruct(Yda s hp q b len Ready Seg)as(_&End).
apply(Yeff s t hp bo arr idx rv M H Out Ix Run b len End);[| |exact Cell].
- specialize(Apart bo 72 b len Bo Seg);unfold YU in*;tauto.
- specialize(Apart arr 128 b len Arr Seg);unfold YU in*;tauto.
Qed.
End QNO.

Module QSq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qic Qmt Qnl Qbs Qdf Qbb Qcj Qb9 QbR QIk QZ Qas QbA Qdc QkX Qa5 QaO Qb1 Qac Qek Qad Qbd QaQ QbQ Qaq QaH QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QNO Qf3 Qou Qcr Qd6 QQ QG QN QT Qae QkZ Qak QY QZ.

Local Lemma Yefh {F}(s t:state 64 F)bs(hp:word64)items:
w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->
(forall a,YB bs 80 a ->memory t a=memory s a) ->
List.Forall2(YaR s bs)(block_rows++[YaF])items ->
List.Forall2(YaR t bs)(block_rows++[YaF])items.
Proof.
intros Fit D Keep Rows.
set(plan:=block_rows++[YaF])in*.
assert(Slots:forall row,List.In row plan ->record_offset row+8<=80).
{ unfold plan;intros row H;cbn[block_rows YaF List.app List.In]in H.
repeat destruct H as[<-|H];try(vm_compute;discriminate);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((Dom&Slot) &Width&Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)];split;[now rewrite D|].
unfold Yj in*;rewrite Keep;[exact Slot|].
specialize(Slots spec(or_introl eq_refl));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros row In;apply Slots;now right.
Qed.

Theorem Yefi {F}(s t:state 64 F)bs pl rows n bo arr idx rv:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
YFj s bo arr idx ->w2n idx<8 ->
YHd s bs pl rows n bo arr ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YHd t bs pl rows n bo arr/\
forall hp top segments records zones,Yo s hp ->Yo t top ->
Y2r s hp bs segments records zones ->Y2r t top bs segments records zones.
Proof.
intros M Bs J Ix(hp&log&buf&items&r&H&Log&Buf&Align&Arr&Fit&
Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Run.
pose proof(Ycz7 _ _ _ _ J)as Out.
destruct(J)as(old&key&l&bs0&tab&Old&Sk&L&Cap&Low&Before&End&Gap&Fields&Read).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Read as(Bs0&Tab&Sp&Head&TabEnd&Away&Contents);rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Yeff s t hp bo arr idx rv M H Out Ix Run)as Keep.
destruct(Yefd s t hp bo arr idx rv M H Out Ix Run)as(top&Gl&Grow&Count&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(BoR:YC2 bs pl rows n log bo arr buf bo 72)
by(unfold YC2,Ybq,journal_output_regions,YKd;auto 12).
assert(ArrR:YC2 bs pl rows n log bo arr buf arr 128)
by(unfold YC2,Ybq,journal_output_regions,YKd;auto 12).
destruct(Yefg s t hp bo arr idx rv _ items M H Out Ix Run Group BoR ArrR)
as(next&Next&Span&NewGroup).
unfold Yo in Next;rewrite Gl,FLOOKUP_UPDATE in Next;injection Next as<-.
assert(Header:forall a,YB bs 80 a ->memory t a=memory s a).
{ apply(Keep bs 80 ltac:(lia)).
- specialize(Away bo 72(or_introl(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YU in*;tauto.
- specialize(Away arr 128(or_introl(or_intror(or_intror(conj eq_refl eq_refl)))));unfold YU in*;tauto. }
assert(ReadyTop:YaB t top r).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(YfF s t hp top _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl D B _).
intros b len a Seg Cell.
destruct(Yda s hp r b len(conj Base(conj W(conj Wide Content)))Seg)as(Begin&Bound).
apply(Keep b len Bound);[unfold YU;right;lia|unfold YU;right;lia|exact Cell].
}
assert(Binding:List.Forall2(YaR t bs)(block_rows++[YaF])items)
by(exact(Yefh s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Gl,FLOOKUP_UPDATE;exact Log|split;[rewrite Gl,FLOOKUP_UPDATE;exact Buf|]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|]]]].
split;[exact NewGroup|split;[exact ND|split]].
+intros b len Seen;specialize(Bounds b len Seen);lia.
+split;[rewrite Gl,FLOOKUP_UPDATE;exact Index|split;[exact Width|split;[exact Order|split]]].
*exact ReadyTop.
*split;[|exact Scratch].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
-- exact(Apart b len c k(or_introl Prefix)Segment).
-- right;pose proof(Yda s hp r c k Ready Segment)as(_&Bound);lia.
-- exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros h z segments records zones Old Top(Peers&IndexView).
unfold Yo in Old,Top;rewrite H in Old;injection Old as<-.
rewrite Gl,FLOOKUP_UPDATE in Top;injection Top as<-.
split.
+intros other B' R' q In.
assert(other=items)by(exact(YuE t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 NewGroup item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+intros q Name Q.
assert(q=r).
{ apply(Ya7 t top top q r(YaQ t top q Q)
(YaQ t top r ReadyTop)).
rewrite Gl,FLOOKUP_UPDATE in Name;rewrite Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End QSq.

Module Q0i.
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
Import Qak QcS Qcr QZ Qd6 QY QkZ Qou QaG Qbc Qaf QU Qau QLm QagI Qae Qaq QN QaO Qgs Qad.
Open Scope N_scope.

Lemma Yefj {F}(s t:state 64 F)bo off name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
evaluate(accumulate off name,s)=(r,t) ->
globals t=globals s/\forall a,a<>(bo+n2w off)%w ->memory t a=memory s a.
Proof.
intros B Run;unfold accumulate in Run.
set(e:=Op asm.Add[Yba(strlit "bo")off;Var Local name]:exp 64)in*.
pose proof(Ydx s(strlit "bo")bo off B)as Addr.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Addr in Run.
destruct(eval s e)as[v|]eqn:E;[|injection Run as _<-;auto].
destruct(Yw9 s _ _ _ E)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN _ _));injection Run as _<-;split;try reflexivity.
intros a Ne;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Q0i.

Module Qb0d.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV Qou QH8 Qd6 Qf3 Qaq QmK.
Lemma Yefk {F}(s t:state 64 F)off v bo arr idx:
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->
Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
YIH s bo arr idx ->YIH t bo arr idx.
Proof.
intros Before O Run(hp&buf&bs&tab&H&Sk&Low&Gap&Fields&Rows).
pose proof Rows as(B&Slot&Floor&TabGap&Fit&Sep&Shape).
pose proof(Sep bo 72(or_intror(or_introl(conj eq_refl eq_refl))))as Apart;specialize(Before bs B);unfold YU in Apart.
pose proof(YcwC s t bs off tab v B O ltac:(lia)Run)as[G _].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp,buf,bs,tab;split;[unfold Yo;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo&Ends& (old&Pr&Span&Hi) &V);split;[rewrite G;exact Bo|split;[exact Ends|split;[exists old;rewrite G;auto|]]].
intros j w Member;destruct(V _ _ Member)as(Size&D&W);split;[exact Size|split;[rewrite Dom;exact D|]].
assert(Addr:w2n(bo+n2w j)%w=w2n bo+j)by(apply Yq;pose proof(w2n_lt old);lia).
unfold Yj;rewrite(proj2(YcwC s t bs off _ v B O ltac:(rewrite Addr;lia)Run));exact W.
- apply(Ycw4 s t hp bs tab _ Rows ltac:(now rewrite G)Dom Byte).
intros a Room _;exact(proj2(YcwC s t bs off a v B O Room Run)).
Qed.
Lemma Yefl {F}(s t:state 64 F)bo arr idx:(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->mapped s ->evaluate(YsW,s)=(None,t) ->
YIH s bo arr idx ->YIH t bo arr idx.
Proof.
intros Before M Run S;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ye8F z _ bo arr idx eq_refl eq_refl eq_refl eq_refl).
apply(Yefk en z(n2w 1)val bo arr idx);[exact Before|unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body|].
exact(Ye8F s en bo arr idx eq_refl eq_refl eq_refl eq_refl S).
Qed.
End Qb0d.

Module Qv9.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qge QaY Q7I Qgt Qb5 QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QmK Qb0d QRF Qou QaZH Qg9 Qd6 QrW Qcc Qcr QY.
Lemma YP6 {F}(s:state 64 F)bo arr pl rows n bs cell idx:
YbP s bo arr pl rows n bs cell ->Yj s bo 64=panSem.Word idx ->
YIH s bo arr idx.
Proof.
intros(_& (j&J) &_)Value.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Value in W;injection W as<-;exact(Ycz7 _ _ _ _ J).
Qed.
Lemma Yefm {F}(s:state 64 F)bo arr idx:
YIH s bo arr idx ->Yj s bo 64=panSem.Word idx.
Proof.
intros(h&buf&hdr&tab&_&_&_&_& (_&_&_&Fields) &_).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.
End Qv9.

Module Q1y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qic Qmt Qnl Qbs Qdf Qbb Qcj Qb9 QbR QIk QZ Qas QbA Qdc QkX Qa5 QaO Qb1 Qac Qek Qad Qbd QaQ QbQ Qaq QaH QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QNO Qf3 Qou Qcr Qd6 QQ QG QN QT Qae QkZ Qak QY QZ.

Import Q0i QcS QSq Qbc.

Theorem Yefn {F}(s t:state 64 F)bs pl rows n bo arr hp top:
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YB bs 80 a ->memory t a=memory s a) ->
(forall log buf items,YdP s hp(YC2 bs pl rows n log bo arr buf)items ->
List.Forall2(YaR s bs)(block_rows++[YaF])items ->
forall q,List.In q items ->YaB s hp q ->
forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx q)) ->
YaB s hp q ->forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
YHd s bs pl rows n bo arr ->
YHd t bs pl rows n bo arr/\forall parts records zones,
Y2r s hp bs parts records zones ->Y2r t top bs parts records zones.
Proof.
intros Hp Top Grow BsEnd D B Header PeerFrame Builder Journal Buffer Ix
(h&log&buf&items&r&H&Log&Buf&Align&Arr&Fit&
Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch).
unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(Next:YdP t top(YC2 bs pl rows n log bo arr buf)items).
{ apply(Yw6 s t hp top _ items Group Grow D B).
intros q b len a In Seg Cell;destruct(proj1 Group q In)as(Rdy&Sep).
exact(PeerFrame log buf items Group Rows q In Rdy b len Seg a Cell). }
assert(ReadyTop:YaB t top r).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(YfF s t hp top _ _ _(table_lanes r)_ Content Grow W eq_refl D B _).
intros b len a Seg Cell;exact(Builder r Index(conj Base(conj W(conj Wide Content)))b len Seg a Cell). }
assert(Binding:List.Forall2(YaR t bs)(block_rows++[YaF])items)
by(exact(QSq.Yefh s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[exact Top|split;[now rewrite Journal|split;[now rewrite Buffer|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|split;[exact Next|split;[exact ND|split]]]]]].
+intros b len Seen;specialize(Bounds b len Seen);lia.
+split;[now rewrite Ix|split;[exact Width|split;[exact Order|split;[exact ReadyTop|split;[|exact Scratch]]]]].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
*exact(Apart b len c k(or_introl Prefix)Segment).
*right;pose proof(Yda s hp r c k Ready Segment)as(_&Bound);lia.
*exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros parts records zones(Peers&IndexView).
split.
+intros other B' R' q In.
assert(other=items)by(exact(YuE t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 Next item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+intros q Name Q;assert(q=r).
{ apply(Ya7 t top top q r(YaQ t top q Q)
(YaQ t top r ReadyTop)).
rewrite Ix,Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End Q1y.

Module Q1z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qic Qmt Qnl Qbs Qdf Qbb Qcj Qb9 QbR QIk QZ Qas QbA Qdc QkX Qa5 QaO Qb1 Qac Qek Qad Qbd QaQ QbQ Qaq QaH QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QNO Qf3 Qou Qcr Qd6 QQ QG QN QT Qae QkZ Qak QY QZ.

Import Q0i QcS QSq Qbc.

Import Q1y.
Theorem Yefo {F}(s t:state 64 F)bs pl rows n bo arr hp top low:
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->w2n bs+80<=w2n hp ->low<=w2n arr ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
YHd s bs pl rows n bo arr ->
YHd t bs pl rows n bo arr/\forall parts records zones,
Y2r s hp bs parts records zones ->Y2r t top bs parts records zones.
Proof.
intros Hp Top Grow D B Lo BsEnd ArrLo Keep Journal Buffer Ix Index.
apply(Yefn s t bs pl rows n bo arr hp top Hp Top Grow BsEnd D B).
- intros a[L U];apply Keep;lia.
- intros log buf items Group Rows q In Rdy b len Seg a Cell.
assert(Front:YC2 bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))
by(unfold YC2,Ybq;right;right;right;right;right;auto).
destruct(proj1 Group q In)as(_&Sep).
pose proof(Yda s hp q b len Rdy Seg)as(Min&Max).
pose proof(proj1 Rdy)as Base;unfold sourceBase in Base.
specialize(Sep(n2w 88)(w2n bs+80-88)b len Front Seg);unfold YU in Sep;
change(w2n(n2w 88:word 64))with 88 in Sep;destruct Cell;apply Keep;lia.
- intros q Name Ready b len Seg a Cell.
pose proof Index as(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&_&Key&_&Order&R&_).
unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(q=r)by(apply(Ya7 s hp hp q r(YaQ s hp q Ready)
(YaQ s hp r R));rewrite Key in Name;now injection Name).
subst q;destruct(Yda s hp r b len Ready Seg)as(Begin&Bound);destruct Cell;apply Keep;lia.
- exact Journal.
- exact Buffer.
- exact Ix.
- exact Index.
Qed.
End Q1z.

Module Q1I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB.
Open Scope N_scope.

Import Qaq Qak QY Qcc QNO QSq.

Import Q0i QcS QLm QiK Qv9 Qko QAv.

Import Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR.
Lemma Yefp {F}(s t:state 64 F)hp top bs tab owns:
Yx4 s hp bs tab owns ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
memory t(bs+n2w 72)%w=memory s(bs+n2w 72)%w ->
(forall a,YaB s hp(Ymn tab a) ->forall b len,
YZ(Ymn tab a)b len ->forall x,YB b len x ->memory t x=memory s x) ->
Yx4 t top bs tab owns.
Proof.
intros R Grow Key Dom Byte Slot Keep.
destruct(Ycn3 s hp bs tab owns R)as(a&Ready&Apart).
destruct Ready as(Base&Width&Wide&Content).
assert(New:YaB t top(Ymn tab a)).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfF s t hp top tab 20 24 3 a Content Grow Width eq_refl Dom Byte _).
intros b len x Seg In;exact(Keep a(conj Base(conj Width(conj Wide Content)))b len Seg x In). }
destruct R as(Bs& (D&W) &Floor&Gap&Fit&Sep&_).
split;[now rewrite Key|split;[split;[now rewrite Dom|unfold Yj in*;now rewrite Slot]|]].
repeat first[split;[assumption|]|split;[lia|]].
exact(Ycn4 t top tab a owns New Apart).
Qed.
Theorem Yefq {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->
(forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) ->
(forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,YB bs 80 a ->memory t a=memory s a) ->
(forall log buf items,YdP s hp(YC2 bs pl rows n log bo arr buf)items ->
List.Forall2(YaR s bs)(block_rows++[YaF])items ->
forall q,List.In q items ->YaB s hp q ->
forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx q)) ->
YaB s hp q ->forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall tab,Yj s bs 72=Word tab ->forall a,YaB s hp(Ymn tab a) ->
forall b len,YZ(Ymn tab a)b len ->forall x,YB b len x ->memory t x=memory s x) ->
(forall dir parts records zones floor,YcM s hp dir parts records zones ->
Y2r s hp bs parts records zones ->Yv1 dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->Ycw parts records zones cell 8 ->
forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbP s bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab DirWords Keys(Payload& (idx&Journal) &Index&
h&directory&parts&records&zones&keybuf&floor&
Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
pose proof(proj1 Dir)as Old;unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Journal as(h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
assert(Names:forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold Yhv;cbn[List.In];tauto.
destruct(Yefn s t bs pl rows n bo arr hp top H Top(proj1 Span)ltac:(lia)D B Header Peer Builder ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex&Transport).
split.
- split;[rewrite Keys by(unfold Yhv;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yj;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold Yhv;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
*destruct Out as(Bo&Width& (q&Ptr&Fit&Lim) &Fields);rewrite H in Ptr;injection Ptr as<-.
split;[rewrite Keys by(unfold Yhv;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz&Dom&Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yj;rewrite OutputWord;[exact Value|destruct In as[[=E _]|[[=E _]|[]]];lia].
*apply(Yefp s t hp top bs tab _ Read(proj1 Span)ltac:(key_eq Names)D B).
-- apply Header;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+exists top,directory,parts,records,zones,keybuf,floor;split.
*refine(Ypj s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- exact(DirWords directory parts records zones floor Dir Views Address Floor Cell).
*split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold Yhv;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Q1I.

Module QyI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB.
Open Scope N_scope.

Import Qaq Qak QY Qcc QNO QSq.

Import Q0i QcS QLm QiK Qv9 Qko QAv.

Import Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7.
Inductive catalog_read_word {F}(s:state 64 F)hp bs pl rows n bo arr cell:word 64 ->Prop:=
|read_payload off:(off=48 \/off=56) ->catalog_read_word s hp bs pl rows n bo arr cell(pl+n2w off)%w
|read_output off:(off=56 \/off=64) ->catalog_read_word s hp bs pl rows n bo arr cell(bo+n2w off)%w
|read_block a:YB bs 80 a ->catalog_read_word s hp bs pl rows n bo arr cell a
|read_table tab b len a:YaB s hp tab ->YZ tab b len ->YB b len a ->
((exists log buf items,YdP s hp(YC2 bs pl rows n log bo arr buf)items/\
List.Forall2(YaR s bs)(block_rows++[YaF])items/\List.In tab items) \/
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx tab)) \/
exists dir arrays,Yj s bs 72=Word dir/\tab=Ymn dir arrays) ->
catalog_read_word s hp bs pl rows n bo arr cell a
|read_directory dir parts records zones floor b len a:YcM s hp dir parts records zones ->
Y2r s hp bs parts records zones ->Yv1 dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->Ycw parts records zones cell 8 ->
Yeo s hp dir parts records zones b len ->YB b len a ->
catalog_read_word s hp bs pl rows n bo arr cell a.
Theorem Yefr {F}(s t:state 64 F)hp top bs pl rows n bo arr cell:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->memory t a=memory s a) ->
(forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbP s bo arr pl rows n bs cell ->YbP t bo arr pl rows n bs cell.
Proof.
intros M H T Span Dom Byte Keep Keys.
apply(Yefq s t bo arr pl rows n bs cell hp top M H T Span Dom Byte).
- intros off O;apply Keep;now constructor 1.
- intros off O;apply Keep;now constructor 2.
- intros a I;apply Keep;now constructor 3.
- intros log buf items G Rows q In Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|left;eauto 7].
- intros q Name Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;now left].
- intros dir Name arrays Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;right;eauto].
- intros;apply Keep;eapply read_directory;eassumption.
- exact Keys.
Qed.
Lemma Yefs {F}(s:state 64 F)hp bs pl rows n bo arr cell:
Yo s hp ->YbP s bo arr pl rows n bs cell ->
forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->w2n a+8<=w2n hp.
Proof.
intros Hp((Bs&PlLo&PlEnd&_) & (idx&h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read) &_).
unfold Yo in Old;rewrite Hp in Old;injection Old as<-.
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
destruct Out as(_&_& (q&Ptr&Fit&_) &_);unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
intros a W;destruct W as[off Off|off Off|a C|r b len a Ready S C Owner|dir parts records zones floor b len a Cat Views Addr Floor Prot Piece C].
- destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold YB in C;lia.
- destruct(Yda s hp r b len Ready S);unfold YB in C;lia.
- pose proof(Ync s hp dir parts records zones Cat b len Piece);unfold YB in C;lia.
Qed.
End QyI.

Module Qb0e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qch Qbr Qdu.
Import extra.
Import Qag QaU Qbq QDT Qhu QaP Qbw Qxr QB4 QBA Qbp QaA QdQ Qbf QaL QcI Qaz Qgo QfD QZ Qg5 QgX.
Import Qeq Qah QcG Qe0 Qfh QcU QdN QaS Qdx QcY ProtectedGlobal Qby Qco.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qao QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qea QhJ Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 Qcz Qdv Qq4 QkZ QMB Qem QeE QqK QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z.


Import Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QmA QLN QxI QxO Qgu QEW QOa Qcx QCI Qpt QcZ Qrg QDk Qji Qkn QSx QjB Qbe QaX QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ.

Import Qbm Qce Qa9S Qa9T QDS.

Import QV0 QV1 Q2n QFu Qnu QLF QaNy QaO1 QaZ7 QaS2 QaYE Q4K QaZ8 QaZB QaYa QaYd QaNR QaYN Q2G QaZE QaNj Qb0b Qb0c QB4 QyI QaXx Qasn Qah Qcc Qbw Qbr QaN Qb0a Qbg QdP QAv Qds QDT QH8 Qka.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section Frozen.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Local Abbreviation inv:=(fun s:state 64 F=>YkF bo arr pl rows n bs cells s).
Definition Yeft(t:state 64 F):=
mapped t/\be t=be m/\(exists top,Yo t top/\w2n h0<=w2n top<=w2n Yz) /\
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->memory t a=memory m a) /\
(forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals m)k).
Definition frozen(t:state 64 F):=exists x,Yy x=Yy t/\Yeft x.
Lemma frozen_same s t:Yy t=Yy s ->frozen s ->frozen t.
Proof. intros E(x&Ex&Cx);exists x;split;[exact(eq_trans Ex(eq_sym E))|exact Cx]. Qed.
Lemma frozen_frame s t:Yl t=Yl s ->frozen s ->frozen t.
Proof.
intros E;apply frozen_same.
unfold Yy;rewrite(f_equal(@memory _ _)E:memory t=memory s),(f_equal(@globals _ _)E:globals t=globals s);reflexivity.
Qed.
Lemma YDB t:mapped t ->be t=be m ->frozen t ->Yeft t.
Proof.
intros Mt Bt(x&E& (Mx&Bx& (top&Top&Span) &Reads&Keys)).
assert(Me:memory t=memory x)by exact(f_equal fst(eq_sym E)).
assert(Ge:globals t=globals x)by exact(f_equal snd(eq_sym E)).
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yo;rewrite Ge;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite Me;exact(Reads c a Hc R).
- intros k In;rewrite Ge;exact(Keys k In).
Qed.
Lemma YHL t:Yeft t ->frozen t.
Proof. intros C;exists t;split;[reflexivity|exact C]. Qed.

Hypothesis Cells:exists c,cells c.
Hypothesis Mm:mapped m.
Hypothesis Im:inv m.
Hypothesis H0:Yo m h0.

Lemma Yefu t:mapped t ->be t=be m ->frozen t ->inv t.
Proof.
intros Mt Bt Ft;destruct(YDB t Mt Bt Ft)as(_&_& (top&Top&Lo&Hi) &Reads&Keys).
destruct Im as(Out&All);destruct Cells as(c0&C0).
assert(Dt:memaddrs t=memaddrs m)by(rewrite(proj2 Mt),(proj2 Mm);reflexivity).
assert(Cat:forall c,cells c ->YbP t bo arr pl rows n bs c).
{ intros c Hc;apply(Yefr m t h0 top bs pl rows n bo arr c Mm H0 Top(conj Lo Hi)Dt Bt);
[exact(fun a R=>Reads c a Hc R)|exact Keys|exact(All c Hc)]. }
split;[|exact Cat].
apply(YefQ t bo arr pl rows n bs c0 _(Cat c0 C0)).
unfold Yj;rewrite(Reads c0(bo+n2w 64)%w C0 ltac:(apply read_output;right;reflexivity)).
exact(YefR m bo arr _ Out).
Qed.

Lemma Yefv c a:cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n a+8<=w2n h0.
Proof. intros Hc;exact(Yefs m h0 bs pl rows n bo arr c H0(proj2 Im c Hc)a). Qed.

 
Lemma Yefw u t hu:Yeft u ->Yo u hu ->mapped t ->be t=be m ->
(exists top,Yo t top/\w2n hu<=w2n top<=w2n Yz) ->
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) ->
(forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->Yeft t.
Proof.
intros(_&_& (top&Top&Lo&_) &Reads&Keys)Hu Mt Bt(top' &Top' &Lo' &Hi')Low K.
unfold Yo in Top,Hu;rewrite Hu in Top;injection Top as<-.
split;[exact Mt|split;[exact Bt|split;[exists top';split;[exact Top'|lia]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(Yefv c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
 
Lemma Yefx u t:Yeft u ->mapped t ->be t=be m ->globals t=globals u ->
(forall a,w2n a<w2n h0 ->memory t a=memory u a) ->Yeft t.
Proof.
intros(_&_& (top&Top&Span) &Reads&Keys)Mt Bt G Low.
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yo;rewrite G;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(Yefv c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite G;exact(Keys k In).
Qed.
End Frozen.

 
Lemma Yefy {F}(u t:state 64 F)f args b ls rt ret hu:
Yefc f=true ->mapped u ->QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yo u hu ->w2n hu<=w2n Yz ->
(exists top,Yo t top/\w2n hu<=w2n top<=w2n Yz) /\
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) /\
(forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
intros Af Mu Enter Run H Limit.
assert(Ff:f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "te_new" \/f=strlit "msg_new").
{ unfold Yefc in Af;repeat rewrite Bool.orb_true_iff in Af;rewrite !bool_decide_spec in Af;tauto. }
pose proof Enter as(vs&_&L&_).
assert(Body:exists g,(exists ps sh,FLOOKUP Yi f=Some(ps,(Yh g,sh))) /\YefV(Yh g)=true/\
(f=strlit "alloc" \/f=strlit "htab_new" ->exists k,f=YN8 k) /\
(f=strlit "te_new" \/f=strlit "msg_new" ->exists env,f=YefY env/\Yh g=YefZ env)).
{ destruct Ff as[->|[->|[->| ->]]].
- exists guestFn_alloc;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_alloc|split;[intros _;exists BlockAllocate;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_htab_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_htab|split;[intros _;exists BlockHashTable;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_te_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_te|split;[intros[E|E];discriminate E|intros _;exists true;split;reflexivity]]].
- exists guestFn_msg_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_msg|split;[intros[E|E];discriminate E|intros _;exists false;split;reflexivity]]]. }
destruct Body as(g& (ps&sh&Fn) &Kg&Blk&Ctor).
assert(Eb:b=Yh g)by exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L).
assert(Keys:forall k0,List.In k0 Yhv ->FLOOKUP(globals t)k0=FLOOKUP(globals u)k0).
{ intros k0 In;rewrite Eb in Run;unfold YefV in Kg;rewrite List.forallb_forall in Kg;specialize(Kg k0 In);
apply Bool.andb_true_iff in Kg as(Cl&Sf).
exact(Yap _ _ Cl(Yh g,set_locals ls(dec_clock u))(proj1 Mu)Sf _ _ Run). }
split;[|split;[|exact Keys]].
- destruct Ff as[Fa|[Fa|Fc]].
+destruct(Blk(or_introl Fa))as(k& ->).
destruct(Ycuo k u t args b ls rt ret(w2n hu)(Y56(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl&_);exact Fl.
+destruct(Blk(or_intror Fa))as(k& ->).
destruct(Ycuo k u t args b ls rt ret(w2n hu)(Y56(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl&_);exact Fl.
+destruct(Ctor Fc)as(env& -> &_).
assert(Floor:YefW(YefY env)=true)by(destruct env;vm_compute;reflexivity).
pose proof L as L';rewrite(proj1 Mu)in L'.
exact(YefX(w2n hu)(YefY env)Floor vs b ls rt L'(dec_clock u)t ret Mu
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))Run).
- destruct Ff as[Fa|[Fa|Fc]].
+destruct(Blk(or_introl Fa))as(k& ->).
destruct(Ycuo k u t args b ls rt ret(w2n hu)(Y56(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_&Kept).
intros a Lo;exact(Kept a Lo).
+destruct(Blk(or_intror Fa))as(k& ->).
destruct(Ycuo k u t args b ls rt ret(w2n hu)(Y56(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_&Kept).
intros a Lo;exact(Kept a Lo).
+destruct(Ctor Fc)as(env&_&Eg);rewrite Eb,Eg in Run.
destruct(Yefa env(set_locals ls(dec_clock u))t ret(proj1 Mu)Run)as(p&P&Keep).
assert(Hs:Yo(set_locals ls(dec_clock u))hu)by exact H.
unfold Yo in P,Hs;rewrite Hs in P;injection P as<-.
intros a Lo;exact(Keep Limit a Lo).
Qed.

Local Abbreviation full:=(Yde false).
 
Local Abbreviation body:=(before_mark Ym0(Yde false)).
Local Abbreviation sites:=(YefM prefix_leaf Ym0 body).





 
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Variable target:prog 64.


End CutSpine.

Section Sites.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Hypothesis Mm:mapped m.
Hypothesis Im:YkF bo arr pl rows n bs cells m.
Hypothesis H0:Yo m h0.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).






End Sites.

 
End Qb0e.

Module Qb0f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qch Qbr Qdu.
Import extra.
Import Qag QaU Qbq QDT Qhu QaP Qbw Qxr QB4 QBA Qbp QaA QdQ Qbf QaL QcI Qaz Qgo QfD QZ Qg5 QgX.
Import Qeq Qah QcG Qe0 Qfh QcU QdN QaS Qdx QcY ProtectedGlobal Qby Qco.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qao QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qea QhJ Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 Qcz Qdv Qq4 QkZ QMB Qem QeE QqK QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z Qds.

Import Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QmA QLN QxI QxO Qgu QEW QOa Qcx QCI Qpt QcZ Qrg QDk Qji Qkn QSx QjB Qbe QaX QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ.

Import Qbm Qce Qa9S Qa9T QDS.

Import QV0 QV1 Q2n QFu Qnu QLF QaNy QaO1 QaZ7 QaS2 QaYE Q4K QaZ8 QaZB QaYa QaYd QaNR QaYN Q2G QaZE QaNj Qb0e Qb0b Qb0c QB4 QyI Qa2 QcH QcU QcG QcY Qdx Qeq Qax Qbr Qdd Qow Qae Qaw QbJ QDZ Qw5 Qbw QAv QdP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition Yefz f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "te_new") ||bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit["te";"m";"al_addrs"].
Definition Yeg0(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition Yeg1(p:prog 64):=match p with panLang.Store a _=>Yeg0 a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition Yeg2(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition Yeg3(env:list varname)(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env&& (w2n c<=?4096)
|Var Local x=>existsb(fun k=>bool_decide(x=k))env|_=>false end.
Lemma Yeg4 env(a:exp 64):Yeg3 env a=true ->
(exists x,a=Var Local x/\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env/\w2n w<=4096).
Proof.
unfold Yeg3;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H&Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k&In&E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fr env a&&fr(Yeg2 a env)b
|If _ a b=>fr env a&&fr env b
|While _ b=>fr(Yeg2 b env)b
|Dec y _ _ b=>fr(drop y env)b
|DecCall y _ f _ b=>fr(if Yefz f then y::drop y env else drop y env)b
|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end
|panLang.Store a _=>negb(Yeg0 a) ||Yeg3 env a
|_=>true end.
Definition Yeg5 {F} low(env:list varname)(s:state 64 F):=
forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n Yz.
Lemma Yeg6 {F}(s u:state 64 F)low env pr:Yeg5 low env s ->
(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->Yeg5 low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I&Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.

 
Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=Yi ->Yefz f=true ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
Yo s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs&_&L&_).
assert(Hs:Yo(set_locals ls(dec_clock s))hp)by exact H.
unfold Yefz in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew L')as(nv&_&Ln& ->).
destruct(YdT(set_locals ls(dec_clock s))u nv val C ltac:(unfold Ya;exact Ln)Run)
as(p&P&_&_& -> &_).
unfold Yo in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(Yai _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p&P& -> &_).
unfold Yo in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(Yai _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(Ybvn(set_locals ls(dec_clock s))u val C Run)as(p&P& -> &_).
unfold Yo in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.

Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->Yefz f=true ->
exists hp,Yo s hp/\low<=w2n hp<=w2n Yz.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->Yeg5 low env s ->lchild p s q u ->
exists env',fr env' q=true/\Yeg5 low env' u.
Proof.
intros At A O L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(Yeg6 s _ low env _ O);intros k K;apply Ygt;exact(YrS x k K)].
- exists env;split;[tauto|exact O].
- exists(Yeg2 p env);split;[tauto|apply(Yeg6 s u low env _ O)].
intros k K;exact(YeG k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(Yeg2 p env);split;[exact A|apply(Yeg6 s _ low env _ O);intros k K;reflexivity].
- exists(Yeg2 p env);split;[cbn[fr];unfold Yeg2;rewrite filter_idem;exact A|].
apply(Yeg6 s u low env _ O);intros k K.
rewrite(YeG k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(Yeg6 s _ low env _ O)].
intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
- exists(if Yefz f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:Yeg5 low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(Yeg6 s _ low env _ O);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity. }
destruct(Yefz f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp&Hp&Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in*.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->Yeg5 low env e ->lreach b e q u ->
exists env',fr env' q=true/\Yeg5 low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.

Local Abbreviation body:=(before_mark Ym0(Yde false)).
Local Abbreviation sites:=(YefM prefix_leaf Ym0 body).

 
Fixpoint Yeg7(p:prog 64):bool:=Yeg1 p||match p with
|Seq a b|If _ a b=>Yeg7 a||Yeg7 b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>Yeg7 b
|panLang.Call(Some(_,Some(_,(_,b))))_ _=>Yeg7 b|_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with
|Seq a b|If _ a b=>callees a++callees b
|While _ b|Dec _ _ _ b=>callees b
|DecCall _ _ f _ b=>f::callees b
|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[]end
|_=>[]end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad||existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l)end.
Definition Yeg8:=Eval vm_compute in iter 40(map fst(filter(fun d=>Yeg7(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f Yeg8).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(YaG Yeg1 clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(YaG no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yeg9(p:prog 64):=match p with DecCall _ _ f _ _=>Yefz f|_=>false end.
Example tracked_observer_checked:forallb(YaG Yeg9 QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:YCI body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr[]body=true.
Proof. vm_compute;reflexivity. Qed.

Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yz.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->Yeg0 a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(YM2 _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(YC7 no_mark clean clean_calls _ _ _ _(YP _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _ Cm _ _ Rp)as Cs.
pose proof(Yeq Yeg1 clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT Yeg1 clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
cbn[Yeg1]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->Yeg0 a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yefz f=true ->
exists hp,Yo s hp/\w2n h0<=w2n hp<=w2n Yz).
{ intros y sh f args tl s Ls Tf.
destruct(Yo9 Yeg9 body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yac _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA[]_ u body_fresh_checked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(Yeg4 env a Fq)as[(x& -> &In)|(x&w& -> &In&Fc)].
- destruct(Ok _ In)as(p&Lp&Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p&Lp&Lo&Hi).
assert(Off:Yyi x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[Yyi];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(Yae5 x _ _ u p Off Lp)|].
rewrite Yq;[lia|change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->YkF bo arr pl rows n bs cells m ->
Yeg0 a=true ->YdW body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YDB bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst&A&Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _<-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
apply YHL;apply(Yefx bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.

 
End Qb0f.

Module Qb0g.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa1.
Definition destination_key:=panLang.Load One(message_slot 32).











Local Opaque destination_key.
End Qb0g.

Module Qb0h.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa1 Qa0 Qow QcX QaaZ.
Definition YegA(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.


Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with
|Seq a b=>destination_fields lo hi a&&destination_fields lo hi b|panLang.Skip=>true
|Store a e=>match Yyi(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&YegA e|_=>false end
|_=>false end.
End Qb0h.

Module Qb0i.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa1 Qb0g Qb0h QDF Qa0 QaaZ Q9O.
Definition recipient_choice:=match Yd3P with Seq _(DecCall _ _ _ _(Seq branch _))=>branch|_=>panLang.Skip end.
Definition recipient_test:=Cmp Equal(panLang.Load One(increment(strlit "tx")(n2w 152)))(Const(n2w 0)):exp 64.
Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
End Qb0i.

Module Qb0j.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa0 Qow QcX QaaZ Qb0g Qb0i Qb0h QDF Qa1 Q3F Qex QfE Q6E QS5.
Definition YegB:=match find_binding(strlit "h")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition YegC:=match YegB with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YegD:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition YegE:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition YegF:=discard "keccak256"[YegD;YegE;loc "h"].
Definition YegG:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma YegH:YegB=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]YegC/\
YegC=Seq YegF(Seq YegG(YbVR(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem YegI {F}(s t:state 64 F)ret st pad h out mark frame:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "h")h ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->YxW frame st pad h ->
Yij(cells frame)(Yny(w2n out)20) ->holds frame(memory s) ->
evaluate(YegC,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 YegH)in Run.
destruct(YaD YegF _ _ _ _ eq_refl Run)as(u&Hash&After).
destruct(YaD YegG _ _ _ _ eq_refl After)as(v&Copy&Done).
unfold YbVR in Done;destruct(YaD(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl Done)as(z&Release&Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)as Cv.
destruct(Ybw2 s u _ _ _ C Hash)as(len&Len).
pose proof(Ybmm s u YegD YegE(loc "h")st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own)as Hashed.
pose proof(YhE _ _ _ _ Hash)as Lu;pose proof(YhE _ _ _ _ Copy)as Lv.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact Out).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v(loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20))out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Ro Copy)as Writes.
destruct(YbVK v z mark Cv Mv Release)as(_&Mem&G).
apply YbVS in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(YbII u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0j.

Module Qb0k.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN Qfo Qa7m.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YegJ {F} (s t:state 64 F)dst len ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_len")len ->
w2n dst+9<=dimword 64 ->
evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
YbDe s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D,L in Tail;cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_&&_)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(Yh _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_rlp_write_header,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
apply(YbDn entry z dst len ret C);try assumption;
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qb0k.

Module Qb0l.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa0 Qow QcX QaaZ Qb0g Qb0i Qb0h QDF Qa1 Q3F Qex QfE Q6E QS5 Qb0j QaD5 Qb0k Qm3 Qa7m Qag.
Definition YegK:=match find_binding(strlit "hl")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition YegL:=discard "rlp_encode_list_header"[YegD;loc "payload"].
Example contract_header_shape:YegK=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq YegL YegB).
Proof. reflexivity. Qed.
Lemma YegM {F}(s t:state 64 F)buf width:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(YegL,s)=(None,t) ->
globals t=globals s/\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_& ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s YegD=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width)))in Hl;unfold YegD;cbn[eval extra.OPT_MMAP];rewrite(Ybd _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[YegD;loc "payload"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(loc "payload"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ybfq st z dst rv C ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Body)as(k&_&_&G&Mem)end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End Qb0l.

Module Qb0m.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa0 Qow QcX QaaZ Qb0g Qb0i Qb0h QDF Qa1 Q3F Qex QfE Q6E QS5 Qb0j Qcb.
Theorem YegN {F}(s t:state 64 F)h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yz ->Yb4 s st pad frontier ->
Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->
Yij(cells frame)(Yny(w2n out)20) ->holds frame(memory s) ->
evaluate(YegB,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit(St&Pad&As&Ap&Left&Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 YegH)in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last& [= <-] &Lookup&Allocate&Tail& ->).
unfold lookup_code in Lookup;rewrite C,Yew in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdT st z(n2w 32)result C eq_refl Allocate)as(p&H&Bound&Lim& -> &Mem&G)end.
change(Yo s p)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yab h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(YegI b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|
apply Yat;[discriminate|exact Out]|apply Yat;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yab h(n2w 32)));lia.
- unfold YxW,Yij,Yny;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
End Qb0m.

Module Qb0n.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa0 Qow QcX QaaZ Qb0g Qb0i Qb0h QDF Qa1 Q3F Qex QfE Q6E QS5 Qb0j QaD5 Qb0k Qm3 Qa7m Qag Ql8 Qb0l Qb0m Qcb.
Theorem YegO {F}(s t:state 64 F)buf payload h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yz ->Yb4 s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
Yij(cells frame)(Yny(w2n out)20) ->holds frame(memory s) ->
evaluate(YegK,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Measure&Next& ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(loc "payload")=Some(ValWord payload))in P;rewrite P in Args;injection Args as<-.
rewrite C in Look;pose proof(YbDu YbDv YbDw(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _ C Measure)as Data.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")payload)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEj entry z payload result C L Measure)as(width&Small& ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
destruct(YaD YegL _ _ _ _ eq_refl Next)as(u&Store&Tail).
destruct(YegM b u buf width Cb ltac:(apply Yat;[discriminate|exact Buf])ltac:(apply YaS)Small BufRoom Store)as(G&Keep).
assert(Gu:globals u=globals s)by exact(eq_trans G(f_equal snd Data)).
pose proof(YhE _ _ _ _ Store)as Loc.
apply(YegN u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cb).
- unfold Yo;rewrite Gu;exact Hp.
- exact Fit.
- unfold Yb4;rewrite Gu;exact Layout.
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(YbBp frame buf(memory b) (memory u)Keep Low).
change(holds frame(memory z));rewrite(f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
End Qb0n.

Module Qb0o.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa0 Qow QcX QaaZ Qb0g Qb0i Qb0h QDF Qa1 Q3F Qex QfE Q6E QS5 Qb0j QaD5 Qb0k Qm3 Qa7m Qag Ql8 Qb0l Qb0m Qcb Qgs Qb0n QV1 QV0.
Definition YegP:=YMX(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition YegQ:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)])YegK.
Definition YegR:=Seq YegP(Seq cursor_advance YegQ).
Definition YegS:=match find_binding(strlit "w")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:YegS=DecCall(strlit "w")One(strlit "rlp_encode_bytes")
[loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance YegR).
Proof. reflexivity. Qed.
Theorem YegT {F}(s t:state 64 F)p buf h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yz ->Yb4 s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
Yij(cells frame)(Yny(w2n out)20) ->holds frame(memory s) ->
evaluate(YegR,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(YaD YegP _ _ _ _ eq_refl Run)as(v&Call&Rest).
destruct(YaD cursor_advance _ _ _ _ eq_refl Rest)as(u&Advance&Pay).
assert(Emit:evaluate(YYR(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq YegP cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(YbEJ s u p(loc "nonce")C P Pr Emit)as(n&Bound&NextP&G&Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay)as(val&last&Sub&Tail& ->).
destruct(Yw9 _ _ _ _ Sub)as(payload& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit)C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
apply(YegO b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(Yo u h);unfold Yo;rewrite G;exact Hp.
- change(Yb4 u st pad frontier);unfold Yb4;rewrite G;exact Layout.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybk(strlit "buf") (YYR(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply YaS.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybk(strlit "out") (YYR(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Out.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybk(strlit "mark") (YYR(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(YbBp frame buf(memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qb0o.

Module Qb0p.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa0 Qow QcX QaaZ Qb0g Qb0i Qb0h QDF Qa1 Q3F Qex QfE Q6E QS5 Qb0j QaD5 Qb0k Qm3 Qa7m Qag Ql8 Qb0l Qb0m Qcb Qb0n QV1 QV0 Qb0o QPr.
Theorem YegU {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yz ->Yb4 s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
Yij(cells frame)(Yny(w2n out)20) ->holds frame(memory s) ->
evaluate(YegS,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Encode&Next& ->).
set(p:=(buf+n2w 9)%w)in*.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(loc "addr"))as[arg|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMj,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEI entry z p(n2w 20)result C D Nn ltac:(vm_compute;discriminate)ltac:(lia)Encode)as(k&Bound& -> &G&Writes).
change(1<=k<=21)in Bound.
destruct(YaD cursor_advance _ _ _ _ eq_refl Next)as(u&Advance&Tail).
destruct(YbEd s z u p k P Advance)as(NextP&Gu&Mu).
assert(Glob:globals u=globals s)by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
apply(YegT u last(p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold Yo;rewrite Glob;exact Hp.
- unfold Yb4;rewrite Glob;exact Layout.
- unfold Ya;rewrite(Ybk(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Buf].
- unfold Ya;rewrite(Ybk(strlit "out")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite(Ybk(strlit "mark")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Mark].
- rewrite Mu;apply(YbBp frame buf(memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qb0p.

Module Qb0q.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QaaS QaaP QaO QCq Q5c QkV Qab Qzt Qa0 Qow QcX QaaZ Qb0g Qb0i Qb0h QDF Qa1 Q3F Qex QfE Q6E QS5 Qb0j QaD5 Qb0k Qm3 Qa7m Qag Ql8 Qb0l Qb0m Qcb Qb0n QV1 QV0 Qb0o QPr Qb0p Qpc.
Theorem YegV {F}(s t:state 64 F)hp out st pad frontier ret frame:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad frontier ->
Ya s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
Yij(cells frame)(Yny(w2n out)20) ->holds frame(memory s) ->
evaluate(Yh guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\Yo t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn L0)as ->.
destruct(YlZ(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ya8 _ _ _ _ _ _ _ _ E0)as(vs&pc&ls&rt&tmp&z&last& [= <-] &Look&Allocate&Next& ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(YdT a z(n2w 64)tmp C eq_refl Allocate)as(base&At&Space&Lim& -> &Mem&Glob)end.
change(Yo s base)in At;unfold Yo in At,Hp;rewrite Hp in At;injection At as<-.
specialize(Space Fit);set(h:=Yab hp(n2w 64))in*;change(w2n hp+64<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in*end.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&end_&V&Tail& ->).
assert(Buf:Ya b(strlit "buf")hp)by apply YaS.
change(eval b(increment(strlit "buf")(n2w 9))=Some v)in V;rewrite(Ybd _ _ _ _ Buf)in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a)in*end.
apply(YegU u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yo;change(globals u)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St&Pad&Rest);unfold Yb4;change(globals u)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply Yat;[discriminate|exact Buf].
- apply YaS.
- repeat(apply Yat;[discriminate|]);exact Out.
- unfold u,b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016)in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u)with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qb0q.

Module Q1P.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qch Qbr Qdu.
Import extra.
Import Qag QaU Qbq QDT Qhu QaP Qbw Qxr QB4 QBA Qbp QaA QdQ Qbf QaL QcI Qaz Qgo QfD QZ Qg5 QgX.
Import Qeq Qah QcG Qe0 Qfh QcU QdN QaS Qdx QcY ProtectedGlobal Qby Qco.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qao QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qea QhJ Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 Qcz Qdv Qq4 QkZ QMB Qem QeE QqK QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z Qds.

Import Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QmA QLN QxI QxO Qgu QEW QOa Qcx QCI Qpt QcZ Qrg QDk Qji Qkn QSx QjB Qbe QaX QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ.

Import Qbm Qce Qa9S Qa9T QDS.

Import QV0 QV1 Q2n QFu Qnu QLF QaNy QaO1 QaZ7 QaS2 QaYE Q4K QaZ8 QaZB QaYa QaYd QaNR QaYN Q2G QaZE QaNj Qb0e Qb0f Qb0b Qb0c QB4 QyI Qa2 QcH QcU QcG QcY Qdx Qeq Qax Qbr Qdd Qow Qae Qaw QbJ QDZ Qw5 Qbw QAv QdP Qah QagK Qasn QaO Qex QfE QyZ Qcb Qb0q Qo0 Qbc Qan Qa1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition YegW(e:exp 64):option varname:=match e with
|Var Local x=>Some x|Op asm.Add(Var Local x::_)=>Some x|_=>None end.
Definition Y6Y(f:funname)(args:list(exp 64)):option varname:=
if bool_decide(f=strlit "memcpy")then match args with d::_=>YegW d|_=>None end
else if bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address")then
match args with[_;_;d]=>YegW d|_=>None end else None.
Definition call_names:=map strlit["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match Y6Y f args with
|Some x=>negb(memb x call_names) ||memb x env|None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fw env a&&fw(Yeg2 a env)b
|If _ a b=>fw env a&&fw env b
|While _ b=>fw(Yeg2 b env)b
|Dec y _ _ b=>fw(drop y env)b
|DecCall y _ f args b=>dest_ok env f args&&fw(if Yefz f then y::drop y env else drop y env)b
|panLang.Call o f args=>dest_ok env f args&&match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end
|_=>true end.
Local Abbreviation body:=(before_mark Ym0(Yde false)).
Example body_writers_tracked:fw[]body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with
|panLang.Call _ f args|DecCall _ _ f args _=>match Y6Y f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p||match p with
|Seq a b|If _ a b=>has_call_mark a||has_call_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b
|panLang.Call(Some(_,Some(_,(_,b))))_ _=>has_call_mark b|_=>false end.
Definition YegX:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition Y4D f:=negb(memb f YegX).
Example call_clean_marks:forallb(YaG call_mark Y4D)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(YaG no_mark Y4D)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark Y4D body=true.
Proof. vm_compute;reflexivity. Qed.
Definition YegY:=map strlit["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l))end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::YegY).
Definition YegZ f:=memb f writer_family.
Example writer_family_closed:
forallb(YaG(YdVh(strlit "EvmErr"))YegZ)(functions guestAst)=true/\
forallb YegZ YegY=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yega(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qah.entry_ok k allow)(functions guestAst) &&
keeps_key k allow b)keys.
Definition Yegb:=Eval vm_compute in fwd_iter 30(map strlit["trap_with";"memcpy";"keccak256"]).
Definition Yegc f:=memb f Yegb.
Example memcpy_keys:Yega Yegc(strlit "heap_ptr"::Yhv)(Yh guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:Yega Yegc(strlit "heap_ptr"::Yhv)(Yh guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:Yega YegZ Yhv(Yh guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yegd f:=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qah.entry_ok k Yegd)(functions guestAst) &&
keeps_key k Yegd body)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma Yege {F}(s t:state 64 F)f args b ls rt r:
code s=Yi ->List.In f YegY ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed&Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(Yeq _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdVj _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.

Lemma Yegf {F}(u z:state 64 F)args b ls rt r low:code u=Yi ->
QJ.entry_call u(strlit "memcpy")args b ls rt ->
(forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
low<=w2n dv/\w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
Proof.
intros Cu En Ok Run a Low.
assert(Dk:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v1 as[[dv]|fs|nm fs];cbn in Sh1;try discriminate Sh1.
destruct v3 as[[nv]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ dv nv Av eq_refl eq_refl)as(Lo&Room&Fit).
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(YW9 en z dv(w2n nv)r ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.

Lemma Yegg {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=Yi ->
QJ.entry_call u(strlit "keccak256")args b ls rt ->
FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
(forall a,R a ->w2n st+200<=w2n a/\w2n pad+136<=w2n a) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+32<=dimword 64/\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
Proof.
intros Cu En Kst Kpd As Ap Rs Rp Sp Ok Run.
assert(Dk:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro&Out).
set(frame:=Y56 R(memory u)).
assert(Perm:YxW frame st pad ov).
{ unfold YxW,Yny;cbn[cells frame Y56].
split;[|split];intros a Ra(Hi&Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(Ybml en z st pad ov(w2n nv)r Cu Kst Kpd
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)
(w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.

Lemma Yegh {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=Yi ->
QJ.entry_call u(strlit "compute_contract_address")args b ls rt ->
Yb4 u st pad YG ->Yo u hp ->w2n hp<=w2n Yz ->
(forall a,R a ->w2n YG<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+20<=dimword 64/\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\Yo z hp.
Proof.
intros Cu En Layout Hp Fit High Low Ok Run.
assert(Dk:FLOOKUP Yi(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(Yh guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro&Out).
set(frame:=Y56 R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>
destruct(YegV en z hp ov st pad YG r frame Cu Hp Fit Layout
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low
ltac:(intros a Ra(Hi&Lo);pose proof(Out a Ra);unfold Yny in*;lia)(fun a _=>eq_refl)Run)as(Kept&Hz)end.
exact(conj Kept Hz).
Qed.

 
Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->Yefz f=true ->
exists hp,Yo s hp/\low<=w2n hp<=w2n Yz.
Lemma Yegi env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->Yeg5 low env s ->lchild p s q u ->
exists env',fw env' q=true/\Yeg5 low env' u.
Proof.
intros At A O L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(Yeg6 s _ low env _ O);intros k K;apply Ygt;exact(YrS x k K)].
- exists env;split;[tauto|exact O].
- exists(Yeg2 p env);split;[tauto|apply(Yeg6 s u low env _ O)].
intros k K;exact(YeG k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(Yeg2 p env);split;[exact A|apply(Yeg6 s _ low env _ O);intros k K;reflexivity].
- exists(Yeg2 p env);split;[cbn[fw];unfold Yeg2;rewrite filter_idem;exact A|].
apply(Yeg6 s u low env _ O);intros k K.
rewrite(YeG k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_&A);exists(drop key env);split;[exact A|apply(Yeg6 s _ low env _ O)].
intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
- destruct A as(_&A);exists(if Yefz f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:Yeg5 low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(Yeg6 s _ low env _ O);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity. }
destruct(Yefz f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp&Hp&Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in*.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem Yegj env q(u:state 64 F):fw env b=true ->Yeg5 low env e ->lreach b e q u ->
exists env',fw env' q=true/\Yeg5 low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(Yegi env' p s q u R A' O' L).
Qed.
End WriterTracker.

Local Abbreviation sites:=(YefM prefix_leaf Ym0 body).
Definition Yegk(args:list(exp 64)):=match args with d::_=>match YegW d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition Yegl(args:list(exp 64)):=match args with[_;_;Var Local x]=>memb x call_names|_=>false end.
Definition Yegm(q:prog 64):=match q with
|panLang.Call _ f args|DecCall _ _ f args _=>
(negb(bool_decide(f=strlit "memcpy")) ||Yegk args) &&
(negb(bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address")) ||Yegl args)
|_=>true end.







Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yz.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(YM2 _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y4D p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(YC7 no_mark Y4D call_clean_calls _ _ _ _(YP _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:Y4D f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _ Cm _ _ Rp)as Cs.
pose proof(Yeq call_mark Y4D call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT call_mark Y4D call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->YN q f args ->Y6Y f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n Yz.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yefz f=true ->
exists hp,Yo s hp/\w2n h0<=w2n hp<=w2n Yz).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(Yo9 Yeg9 body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yac _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(Yegj body m(w2n h0)Cm HA[]q u body_writers_tracked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:YkF bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).

Lemma Yegn u t:Yeft bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m ->
(exists top,Yo t top/\w2n h0<=w2n top<=w2n Yz) ->(forall a,R a ->memory t a=memory u a) ->
(forall k,List.In k Yhv ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->Yeft bo arr pl rows n bs cells m h0 t.
Proof.
intros(_&_&_&Reads&Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.

Lemma Yego(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=Yi ->Yega allow keys(Yh g)=true ->
evaluate(Yh g,set_locals ls(dec_clock u))=(r,t) ->
forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold Yega in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yap _ _ Cl(Yh g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.

Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yz.
Hypothesis Im:YkF bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a.
Variables(st pad:word 64).
Hypothesis Layout:Yb4 m st pad YG.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c&Hc&Rd);exact(Yefv bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n YG<=w2n a.
Proof. intros(c&Hc&Rd);exact(Sponge c a Hc Rd). Qed.

 
Lemma reached_sponge q u:reached body m q u ->Yb4 u st pad YG.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yak _ _ Cs body m q u(proj1 Mm)Bs At)as(_&Gs).
destruct(Yak _ _ Cp body m q u(proj1 Mm)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

 
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->YegW d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.

Lemma Yegp q f args:Yegm q=true ->YN q f args ->
(f=strlit "memcpy" ->Yegk args=true) /\
(f=strlit "keccak256" \/f=strlit "compute_contract_address" ->Yegl args=true).
Proof.
intros A Here.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Yegm]in A;apply Bool.andb_true_iff in A as(A1&A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.



Lemma frozen_memcpy_site q args:Yegm q=true ->YN q(strlit "memcpy")args ->memcpy_index_ok q args ->
YcE body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YDB bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(Yege u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[YegY map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj1(Yegp q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Yegk in Sh;destruct(YegW d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:Y6Y(strlit "memcpy")(d::rest)=Some x)by(unfold Y6Y;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(Yegf u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base&Room&Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(Yego Yegc _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YHL;apply(Yegn m h0 bo arr pl rows n bs cells u t Cu).
- exact(YQ _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yo;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma Yegq(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->
extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as<-;cbn in N2;injection N2 as ->;reflexivity.
Qed.

Lemma frozen_keccak_site q args:Yegm q=true ->YN q(strlit "keccak256")args ->
YcE body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YDB bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(Yege u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[YegY map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(Yegp q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y6Y(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(reached_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(Yegg u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n YG)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(Yegq u x a1 a2 p vs o Lx Av N2);
split;[change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(Yego Yegc _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YHL;apply(Yegn m h0 bo arr pl rows n bs cells u t Cu).
- exact(YQ _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yo;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.



End FrozenWriters.

 
End Q1P.

Module Qb0r.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QaN Qch Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS QaeK QQw Qll QQD QagI Qn1 Qbr Qa7 Qri QcP Qck QfX QagH QbH QbD QAV Qax.
Local Abbreviation body:=(before_mark Ym0(Yde false)).
Definition Yegr(high:bool)(q:prog 64):=match high,q with
|false,Store _(RField 0(Var Local k))
|true,Store _(RField 1(Var Local k))=>bool_decide(k=strlit "enc")
|_,_=>false end.
End Qb0r.

Module QFz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB.
Open Scope N_scope.

Import Qaq Qak QY Qcc QNO QSq.

Import Q0i QcS QLm QiK Qv9 Qko QAv.

Import Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7.
Definition Yegs {F}(s:state 64 F)hp bs pl rows n bo arr dst:=
forall log buf items,YdP s hp(YC2 bs pl rows n log bo arr buf)items ->
List.Forall2(YaR s bs)(block_rows++[YaF])items ->
forall q,List.In q items ->forall b len,YZ q b len ->~YB b len dst.
End QFz.

Module Qb0s.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qch Qbr Qdu.
Import extra.
Import Qag QaU Qbq QDT Qhu QaP Qbw Qxr QB4 QBA Qbp QaA QdQ Qbf QaL QcI Qaz Qgo QfD QZ Qg5 QgX.
Import Qeq Qah QcG Qe0 Qfh QcU QdN QaS Qdx QcY ProtectedGlobal Qby Qco.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qao QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qea QhJ Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 Qcz Qdv Qq4 QkZ QMB Qem QeE QqK QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z.


Import Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QmA QLN QxI QxO Qgu QEW QOa Qcx QCI Qpt QcZ Qrg QDk Qji Qkn QSx QjB Qbe QaX QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ.

Import Qbm Qce Qa9S Qa9T QDS.

Import QV0 QV1 Q2n QFu Qnu QLF QaNy QaO1 QaZ7 QaS2 QaYE Q4K QaZ8 QaZB QaYa QaYd QaNR QaYN Q2G QaZE QaNj Qb0e Qb0f Q1P Qb0b Qb0c QB4 QyI Qkd Qbr QaN Qka Qbg QdP QAv Qds QDT Qbw Qcb Qan QaM Qxr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition Yegt(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition Yegu p:=Ym0 p||Yegt p.
Local Abbreviation full:=(Yde false).
Local Abbreviation body:=(before_mark Ym0(Yde false)).
Local Abbreviation body_aa:=(before_mark Yegu(Yde false)).
Local Abbreviation sites_aa:=(YefM prefix_leaf Yegu body_aa).
Example body_aa_cut:body_aa=before_mark Yegu body.
Proof. vm_compute;reflexivity. Qed.











 
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem Yegv u p s:caller_path mark target u p s ->
reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_dec k sh e _ b),Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_seq a _ b),Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_call k sh f args _ q),Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End CutSpine.

 



 
Lemma Yegw {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u/\YeG6 Yegu src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark Yegu body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site&Path&Rel);destruct(YeG7 _ _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma Yegx {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(Yegw m _ u R)as(src&Path& [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(Yegu _);try discriminate E;injection E as -> ->;exact Path.
Qed.









Lemma Yegy {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YAD _ _ _ _ Step);lia]. Qed.

 



 
End Qb0s.

Module Qb0t.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qch Qbr Qdu.
Import extra.
Import Qag QaU Qbq QDT Qhu QaP Qbw Qxr QB4 QBA Qbp QaA QdQ Qbf QaL QcI Qaz Qgo QfD QZ Qg5 QgX.
Import Qeq Qah QcG Qe0 Qfh QcU QdN QaS Qdx QcY ProtectedGlobal Qby Qco.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qa1 Qak QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qao QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qea QhJ Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import option.
Import Qat QaE Qc7 Ql5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QmN Qla Qlm QiY Qcv Qcs QfQ Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL Qb0V Qb0U QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QKd QNF.

Import QaI Qgr Qjw Qva Q7I Qb0W Qnl QarZ QkX QbR.

Import Qdf Qje QdV Qd7 Qmt Qre Qic QNB QF7 Qdv Qq4 QkZ QMB Qem QeE QqK QGN Qb0X.

Import QaN9 Qcj Qb9 Qb0Z Qds QdP Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QmA QLN QxI QxO Qgu QEW QOa Qcx QCI Qpt QcZ Qrg QDk Qji Qkn QSx QjB Qbe QaX QqN QnV Qd1 Qb4 QNZ Qps Qjo QhB QaJ.

Import Qbm Qce Qa9S Qa9T QDS.

Import QV0 QV1 Q2n QFu Qnu QLF QaNy QaO1 QaZ7 QaS2 QaYE Q4K QaZ8 QaZB QaYa QaYd QaNR QaYN Q2G QaZE QaNj Qb0s Qb0e Qb0f Q1P Qb0b Qb0c QB4 QyI Qkd Qbr QaN Qka Qbw Qcb Qan QbQ QcC Qa5 Qaxc Qcz Qav QaM Qbl QG Qiq QcT Qai QfM QbH QjX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=
if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma Yegz {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];
destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(Yde false).
Definition Yto:=Eval vm_compute in match first_mark Yegu(Yde false)with Some p=>p|None=>panLang.Skip end.
Definition YKq:=match Yto with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.


Example aa_node_shape:Yto=DecCall(strlit "aa")One(strlit "htab_new")(YGv 20 32)YKq.
Proof. vm_compute;reflexivity. Qed.

Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h0.
Hypothesis Im:YkF bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).



End Constructor.

 
Lemma Y5S {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YAD _ _ _ _ Step);lia]. Qed.



Local Abbreviation body_aa:=(before_mark Yegu(Yde false)).
Local Abbreviation sites_aa:=(YefM prefix_leaf Yegu body_aa).
 
End Qb0t.

Module Qb0u.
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
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qa2 Qds QtA Qel Qoo QaT QGR Q1P Qb0f Qkd Qb0r QFz QAV QaP Qbf.
Lemma Yeh0 {F}(initial s t:state 64 F)keys:Ybwa initial keys s ->
evaluate(YbwR,s)=(None,t) ->Ybwa initial keys t.
Proof.
intros(M&Keys& (k&K&R) &W)Run.
destruct(YbwX s t keys k M Keys K R Run)as(Kv&Room&Keep).
split;[exact(YQ _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaP.Ybk(strlit "al_keys")YbwR eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma Yeh1 {F}(initial s t:state 64 F)keys:Ybwa initial keys s ->
evaluate(YXu,s)=(None,t) ->Ybwa initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2")One Ybvp(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While YbwZ YbwR)(YbwV(strlit "i"))))),u)=(None,v))in Run.
destruct(YdU _ _ _ _ _ _ Run)as(x&a&X&A& ->).
destruct(YdU _ _ _ _ _ _ A)as(y&b&Y&B& ->).
destruct(YdU _ _ _ _ _ _ B)as(z&c&Z&C& ->).
destruct(Ya4 _ _ _ _ C)as(d&Loop&Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:Ybwa initial keys st)by(apply(Ybwb initial u _ keys Area(proj1 Area));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity)end.
pose proof(Ybwc initial _ d keys E Loop)as Mid.
destruct(YcX _ _ _ _ Next)as(w&V& ->).
apply(Ybwb initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite Yb0c by discriminate;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.

Definition copy_site(high:bool):prog 64:=if high then copy_call YbwT(snd YbwU)(panLang.Const(n2w 32))
else copy_call YbwS(fst YbwU)(panLang.Const(n2w 20)).
Definition Yeh2(p:prog 64):=match p with
|panLang.Call _ f(a::_)=>bool_decide(f=strlit "memcpy") &&match YegW a with
|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma Yeh3 {F} p(s u:state 64 F)high:
lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites Yeh2 p).
Proof. intro P;apply(ProofBatch0073.QGR.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma Yeh4 {F}(initial s u:state 64 F)keys high:
Ybwa initial keys s ->lreach(While YbwZ YbwR)s(copy_site high)u ->
exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwW keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,Ybwa initial keys x ->eval x YbwZ=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(YbwR,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->Ybwa initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(Yeh0 initial(dec_clock x)y keys A E)|exfalso;exact(YfQ YbwR eq_refl _ _ _ E)]. }
destruct(YdPG _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w& (Mx&Ks& (k&K&Room) &_) &_&_&Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad&_)|[Left|(mid&Put&Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(z&v&Edge&_)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad&_)|[Second|(z&E&Rest)]];[destruct high;discriminate Bad| |].
+destruct(lreach_first _ _ _ _ Second)as[(_& ->)|(z&v&Edge&_)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(YhE _ _ _ _ Put)).
exists k;unfold Ya;rewrite Loc;auto.
+pose proof(Yeh3 _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Lemma Yeh5 {F}(initial s u:state 64 F)keys high:
Ybwa initial keys s ->lreach(While YbwY YXu)s(copy_site high)u ->
exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwW keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,Ybwa initial keys x ->eval x YbwY=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(YXu,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->Ybwa initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(Yeh1 initial(dec_clock x)y keys A E)|exfalso;exact(YfQ YXu eq_refl _ _ _ E)]. }
destruct(YdPG _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w&Ax&_&_&Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2")One Ybvp(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While YbwZ YbwR)(YbwV(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(acc&_&D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad&_)|(ns&_&D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad&_)|(j&_&D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad&_)|[Loop|(z&_&Inc)]];[destruct high;discriminate Bad| |].
- eapply(Yeh4 initial _ u keys high);[|exact Loop].
apply(Ybwb initial x _ keys Ax(proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(Yeh3 _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Import Qn1 Qa7 Qb0s Qb0b QB4 QG Qcc QiK QcU Qad QtS QmY Qb0t Qbw.
Local Abbreviation body:=(before_mark Ym0(Yde false)).
Definition cut_key_tail:=before_mark Ym0 Ybwe.
Definition cut_key_fields:=before_mark Ym0 YOj.
Example copy_binding:exists args,binding_before_sites(YuS(strlit "al_keys"))Yeh2 body=
Some(DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While YbwY YXu)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites Yeh2 cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->Ya en(strlit "al_keys")keys ->w2n keys<=w2n Yz ->lreach cut_key_tail en(copy_site high)u ->
exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwW keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad&_)|(k&V&Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(mid&SetI&After)]];[destruct high;discriminate Bad| |].
{ pose proof(Yeh3 _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(YcX _ _ _ _ SetI)as(iv&_& ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad&_)|[Loop|(z&_&Tail)]];[destruct high;discriminate Bad| |].
- eapply(Yeh5 en _ u keys high);[|exact Loop].
split;[exact M|split;[apply Yat;[discriminate|apply Yat;[discriminate|exact A]]|split]].
+exists 0;split;[apply Yat;[discriminate|apply YaS]|unfold YbwW;change heapEnd with 33806089704;change(w2n Yz)with 2952790016 in Fit;lia].
+reflexivity.
- pose proof(Yeh3 _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->reached body m(copy_site high)u ->
exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwW keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args&B).
destruct(YeaI _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid&Before&Rest).
pose proof(Yac _ _ _ _(YCp _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(Yo9 Yeg9 body m mid _(w2n h0)tracked_observer_checked(proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia])Access eq_refl)as(keys&Ptr&_&Fit).
destruct(YmY _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val keys(proj1 Mm)eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(YQ _ _ _ _ Run Mm)|apply YaS|exact Fit|exact Tail].
Qed.

Definition Yeh6(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark Yegu(Yde false)).
Local Abbreviation sites_aa:=(YefM prefix_leaf Yegu body_aa).
Example ordinary_copy_sites:filter Yeh6 sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then
[YbwT;snd YbwU;panLang.Const(n2w 32)]else
[YbwS;fst YbwU;panLang.Const(n2w 20)].
Lemma Yeh7 {F}(s:state 64 F)keys k high vs dv nv:
Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->YbwW keys k ->
extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,copy_args high=d::rest ->YegW d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold YbwW in Room;change heapEnd with 33806089704 in Room.
set(base:=Ygp keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,Ygp;rewrite word_mul_n2w;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s YbwS=Some(ValWord base))by(exact(Yus s _ _ _ _ _ Keys K)).
assert(E:eval s YbwT=Some(ValWord(base+n2w 20)%w)).
{ unfold YbwT;cbn[eval extra.OPT_MMAP];unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;
lazymatch goal with|-context[eval s ?e]=>destruct(eval s e)eqn:Src end;
cbn[eval];intros V A N;try discriminate V;injection V as<-;cbn[nth_error]in A,N;injection A as<-;injection N as<-.
all:split;[intros d rest x ak[= <- <-] [= <-]Ak;unfold Ya in Keys;rewrite Keys in Ak;injection Ak as<-;lia|
change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->List.In q sites_aa ->YN q(strlit "memcpy")args ->
memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:Yeh6 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeh6 sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high& ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys&k&Keys&K&Room).
exact(Yeh7 u keys k high vs dv nv Keys K Room V A N).
Qed.
End Qb0u.

Module QMx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM.
Theorem Yeh8 {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YJH u ->
exists iter ls rv last,reached QG.entry_call start Ydv iter/\reached Ydv iter YJH u/\
QJ.entry_call iter(strlit "decode_transaction")decode_args Ynk ls One/\
evaluate(Ynk,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
Yl u=Yl last/\clock u=clock last.
Proof.
intros M Site;destruct(YeF _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)
as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Yl4[seq_second;seq_first]YcqT _ _ _ _ _ YJH iter cont iteration_dispatch_route(proj1 Mi)Bind)
as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynk,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.

Lemma active_transaction_iteration {F}(s:state 64 F):
Yao tx_guard s=true ->reached Yek s Ydv(dec_clock s).
Proof.
intros Active;unfold Yao in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,Yl v=Yl u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached QG.entry_call start Ynk u ->
evaluate(Ynk,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yal u ->
evaluate(Yal,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma Yeh9 init head j:
mapped start ->reached QG.entry_call start(Seq Yek Yfp)init ->
earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(Ycqk _ _ _ Hist)as Loop.
assert(At:reached QG.entry_call start Yek prior)
by(eapply Yn;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(Yn _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(YeCH I Frame start lower Decode Body(dec_clock prior)s M Iter H0 Cut).
apply(Frame prior(dec_clock prior)eq_refl);apply(IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem YehA en:
mapped start ->reached QG.entry_call start Yal en ->lower<=clock en ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(Ycqa start en M Root)as(u&Site&Called&_).
assert(Fen:Yl en=Yl u)by(inversion Called;subst;reflexivity).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yeh8 start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(Yki _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcqS start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Yeh9 init head j M R Hist T(Seed init R))as Ih.
assert(Rd:reached QG.entry_call start Ynk(set_locals ls(dec_clock(dec_clock head))))
by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
exact(Frame last en(eq_trans Fen Fu)Iz).
Qed.
End Prefix.
End QMx.

Module QGJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Lemma YehB {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra(regions:word 64->N->Prop)hp next:
Ycx bs pl rows n bo arr tx log buf extra en ->
YaZ last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yo en hp ->Yo last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
(forall b len,regions b len ->extra b len \/
(88<=w2n b/\24<=len/\w2n hp<=w2n b/\w2n b+len<=w2n next)) ->
Ycx bs pl rows n bo arr tx log buf regions last.
Proof.
intros(G&Bounds&ExtraApart)Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in*.
destruct G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yo in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaR last bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaR last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:YdP last next owns(old++fresh)).
{ apply(Yw6 en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Yda en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybq;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+intros top H b len E;unfold Yo in H;rewrite Stop in H;injection H as<-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+intros top os fs H B T Gr' item I.
destruct(YpQ last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_&_&Above&_)].
*exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
*pose proof(Yda en hp item d size(proj1(proj1 Gr item I))Seg).
unfold YU;lia.
Qed.

Lemma YZA {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:
Ycx bs pl rows n bo arr tx log buf extra en ->
YaZ last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yo en hp ->Yo last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
Ycx bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(YehB en last bs pl rows n bo arr tx log buf extra extra hp next
L G H T Grow Dom Byte Old(fun _ _ R=>or_introl R)).
Qed.

Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Ycx bs pl rows n bo arr tx log buf extra last/\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\
forall b len a,extra b len ->YB b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart)
(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjQ en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeF3 input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(YuU en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)
Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeF6 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd7b input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(YZA en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
intros b len a E[L H];destruct(EF b len E)as(A&B).
specialize(Bounds hp(proj1 Dir)b len E);apply Keep;lia.
Qed.

Import Qah QT Qjb Qh8 Qa9.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Lemma YehC:keeps_key YaH YsP optional=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycx bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
forall b len a,extra b len ->YB b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)_ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YehC Here));exact Nib.
Qed.
End QGJ.

Module Qb0v.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example early_sender_exclusion:forallb(YaG YeUP YJe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YehD {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site YeUP YJe a=true ->YeUP p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YehE {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YeUP p=true ->reached QG.entry_call s p u ->
Yb4 u Yc8 Yc7 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YehD YfX _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YehD Yml _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YehD YmS _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7a entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qah.
Theorem YehF {F}(start alloc u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCR alloc ->
reached YCR alloc p u ->Yb4 u Yc8 Yc7 YG.
Proof.
intros M B At Path;destruct(YehE start alloc YCR M B eq_refl At)as(S&P&Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
unfold Yb4;rewrite(proj2(Yak _ _ Cs _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_st")YSE YCR=true)Path)),
(proj2(Yak _ _ Cp _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_pad")YSE YCR=true)Path));auto.
Qed.

Theorem YehG {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body u ->
Yb4 u Yc8 Yc7 YG.
Proof.
intros M B Site;destruct(YeF _ _ _ _ start u recovery_sender_route(proj1 M)Site)as(s&At&p&z& [= <-] &Edge&_& <-).
exact(YehF start s z sender_body M B At(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
Qed.
End Qb0v.

Module Qb0w.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah Qcb QjX QmN QbK Qav Qae QQ QT QaN QaB Qam Qa1 Qay QU Qj2 Qaw Qul Qfo Qpc QaO Qbc Qex.
Local Opaque evaluate Yi.
Import QBT Qdy QFA Qip QcK Qhq Qaa QaeU Qan Qbi Qa7 QZ Qdt QzH QtG.
Definition YehH:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";
Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition YehI:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq YbIr(panLang.Return(panLang.Const(n2w 0))).
Definition YehJ:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma YehK {F} (s t:state 64 F)st pad frontier:
code s=Yi ->Yb4 s st pad frontier ->
evaluate(YehH,s)=(None,t) ->Yb4 t st pad frontier.
Proof.
intros C(S&P&Bound)E;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
unfold Yb4;rewrite(Yap _ _ Cs(YehH,s)C eq_refl _ _ E),
(Yap _ _ Cp(YehH,s)C eq_refl _ _ E);auto.
Qed.
Import QaWQ Qdb.
Theorem YehL {F} (s t:state 64 F)tx cid hp sender st pad frontier ret frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Yb4 s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->
Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender ->
(forall(entry last:state 64 F)value,reached YbIi s Y7V entry ->code entry=Yi ->
Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->
Ya entry(strlit "out64")(hp+n2w 1)%w ->
FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 72))) ->
Yb4 entry st pad frontier ->evaluate(Y7V,entry)=(Some(panSem.Return value),last) ->
holds frame(memory entry) ->holds frame(memory last)) ->
evaluate(YbIi,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(YcoG s t(strlit "pk")72 YbIk hp ret C Hp Hi ltac:(discriminate)eq_refl E)
as(u&last&AtTag&Tail&Cu&Mark&Pk&Mu&Gu&Space&Cap&Names&Gt&Mt&_).
destruct(Ydq YehJ YbIj u last ret(fun a b v R=>Y0D YehJ eq_refl a b _ R)Tail)
as(v&Tag&Calls).
destruct(YEE(local_arg "pk")_ u v hp(w2n hp)1 Pk ltac:(lia)Tag)as(Lv&Gv&W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame(memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag)Cu).
assert(Lay:Yb4 v st pad frontier).
{ destruct Layout as(St&Pad&Rest);unfold Yb4;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=Yab hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next))by(rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(YaD YehH(Seq YehI release_return)v last ret eq_refl Calls)as(z&Pub&Suffix).
pose proof(YehK v z _ _ _ Cv Lay Pub)as Lz.
pose proof(YhE _ _ _ _ Pub)as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub)Cv)as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(YbC _ _ _ _ _ Pub Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
assert(Rcall:reached YbIi s YehH v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached YbIi s pc(set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(YkC _ _ _ _ Pub)]]]. }
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:Ya v(strlit "chain_id")cid)by(unfold Ya;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:Ya v(strlit "pk")hp)by(unfold Ya;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs)in A.
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Tv,Iv,(Ybd _ _ _ _ Pv)in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(Y7V,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
split;[exact(YdOm entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as(Hz&Oz).
destruct(YaD YehI release_return z last ret eq_refl Suffix)as(y&Address&Final).
pose proof(YhE _ _ _ _ Address)as La.
assert(Oy:holds frame(memory y)).
{ destruct(YbC _ _ _ _ _ Address Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
assert(Pz:Ya z(strlit "pk")hp)by(unfold Ya;rewrite Lpub,Lv;exact Pk).
assert(Outz:Ya z(strlit "out20")sender)by(unfold Ya;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Pz,Outz in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(Yh guestFn_sender_address_from_public_key,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
refine(YbIu entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia)Run frame Above _ _ Oz).
- unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K[_ Over];specialize(Below k K);lia. }
destruct(YaD YbIr _ y last ret eq_refl Final)as(end_&Release&Ret).
assert(My:Ya y(strlit "mark")hp)by(unfold Ya;rewrite La,Lpub,Lv;exact Mark).
destruct(YdOk y end_ hp(eq_trans(evaluate_code_invariant _ _ _ _ Address)Cz)My Release)as(Ptr&Mem).
destruct(YlZ end_ last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qb0w.

Module Qb0x.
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
Import QN QT QJ Qaf QfF QvJ QBT Qrg QdT.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QFq QE4 Ql8 Qpl Qav QQ Qab QyZ QfE Qcb Qa1 Qex QaO QJo QU Qaa.
Definition YehM {F}(en:state 64 F) (a:word64) :=
forall u,reached Y7V en YbDy u ->
exists hp fp sp,YaL u hp fp sp/\YbI hp fp sp/\w2n a+8<=w2n hp.
Definition YehN {F}(en:state 64 F) (a:word64) :=
forall u,reached Y7V en Yur u ->
exists st pad frontier out n,Yb4 u st pad frontier/\w2n frontier<=w2n a/\
Ya u(strlit "out")out/\Ya u(strlit "n")n/\w2n a+8<=w2n out/\w2n out+32<=dimword 64.
Definition YehO {F}(en:state 64 F) (a:word64) :=
forall u t rv,reached Y7V en Y2F u ->evaluate(Y2F,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.


Theorem YehP {F}(en z:state 64 F)a rv:
mapped en ->YehM en a ->YehN en a ->YehO en a ->
evaluate(Y7V,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(YeTr en z a rv(proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YeTp in Ok;apply existsb_exists in Ok as(nm&In&Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look(Yh guestFn_tx_encode_generic);destruct(Enc _ At)as(hp&fp&sp&Ar&Ord&Low).
destruct(Ycj3 u t hp fp sp v Mu Ar Ord Body)as(next&_&_&_&Frame);exact(Frame a Low).
- lookup_merge_table_body Look(Yh guestFn_keccak256);destruct(Hash _ At)as(st&pad&frontier&out&n& (St&Pad&Ast&Apad&Bs&Bp) &Low&Out&Len&Disj&Fit).
rewrite<-(n2w_w2n n)in Len.
apply(Ybml u t st pad out(w2n n)v(proj1 Mu)St Pad Out Len(w2n_lt n)
Ast Apad ltac:(pose proof(w2n_lt a);lia)ltac:(pose proof(w2n_lt a);lia)Fit Body(YiB a(memory u a))).
+unfold YxW,Yij,Yny;cbn[YiB cells];repeat split;intros x Eq Over;subst x;lia.
+reflexivity.
- lookup_merge_table_body Look(Yh guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End Qb0x.

Module Qb0y.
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
Import QN QT QJ Qaf QfF QvJ QBT Qrg QdT.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QFq QE4 Ql8 Qpl Qav QQ Qab QyZ QfE Qcb Qa1 Qex QaO QJo QU Qaa Qb0w Qb0x Qae.
Theorem YehQ {F}(s t:state 64 F)tx cid hp sender st pad frontier(a:word64)rv:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Yb4 s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->
Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender ->
(forall entry,reached YbIi s Y7V entry ->
Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->
Ya entry(strlit "out64")(hp+n2w 1)%w ->
YehM entry a/\YehN entry a/\YehO entry a) ->
evaluate(YbIi,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(YehL s t tx cid hp sender st pad frontier rv(YiB a(memory s a))
(proj1 M)Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc&Hash&Curve).
change(memory last a=memory s a);rewrite(YehP entry last a v
(path_mapped _ _ _ _ M At)Enc Hash Curve Body);exact Own.
Qed.
End Qb0y.

Module QSr.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBT QbD.
Definition YehR:exp 64:=match sender_body with Seq(panLang.Call _ _[_;e;_])_=>e|_=>Const(n2w 0)end.
Definition YBl:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id")
[Var Local(strlit "tx");YehR;Var Local(strlit "sender")].
Definition YehS:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq YBl YehS.
Proof. reflexivity. Qed.
Lemma YehT(v c:panSem.v 64) (sender:word64)pc ls sh:
lookup_code Yi(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->
pc=YbIi/\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\
FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP Yi(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(YbIi,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(Ye9 v(eq_sym V))as[tx ->];destruct(Ye9 c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qdb.
Theorem YehU {F}(s t:state 64 F)sender:
code s=Yi ->Ya s(strlit "sender")sender ->evaluate(YBl,s)=(None,t) ->
exists en last rv tx cid,reached YBl s YbIi en/\
evaluate(YbIi,en)=(Some(panSem.Return rv),last) /\
Ya en(strlit "tx")tx/\Ya en(strlit "chain_id")cid/\Ya en(strlit "out20")sender/\
globals en=globals s/\memory en=memory s/\memory t=memory last/\globals t=globals last.
Proof.
intros C Send E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(R:reached YBl s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");YehR;Var Local(strlit "sender")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s YehR)as[c|];[|discriminate];injection Args as<-.
rewrite C in Look;destruct(YehT v c sender _ _ _ Look)as(-> &tx&cid&Tx&Id&Out).
exists(set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End QSr.

Module Qb0z.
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
Import QT QN QJ Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Ql8.
Definition YehV(p:prog 64):=match p with DecCall k _ f _(DecCall l _ g _ _)=>
bool_decide(k=strlit "bound") &&bool_decide(f=strlit "tx_encode_bound") &&bool_decide(l=strlit "buf") &&bool_decide(g=strlit "alloc")|_=>false end.
Import QcU Qeq QcY Qdx QSr QBT Qb0x QfW ProtectedGlobal Qu2.
Example generic_encoder_outside_writers:forallb(YaG YehV QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:YCI YBl=true.
Proof. vm_compute;reflexivity. Qed.



Import Qad Qae.

Theorem YehW {F}(start s t pk:state 64 F)lower hp a:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->
evaluate(YBl,s)=(None,t) ->lower<=clock t ->
Yo s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yz ->
reached YBl s Y7V pk ->YehM pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(Yn _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached QG.entry_call start YBl s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Call Here)as At.
pose proof(Ywc _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:Y8 u).
{ eapply(YkR YehV start u YbDy lower);try eassumption;try reflexivity;
try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:YjA(Yks(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(Yo9 YehV YBl s u YbDy(w2n a+8)
generic_encoder_outside_writers(proj1(path_mapped _ _ _ _ Map Recovery))sender_call_floor_check Floor Here eq_refl)
as(next&Ptr&Bound).
destruct Arenas as(cap&fp&sp&Pointers&Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as<-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
Qed.
End Qb0z.

Module Qb10.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBT QbD Qa1 Qaf QcP Qck Qb0v QSr Qb0x QZ Qaa.
Definition YehX(p:prog 64):=match p with
|Dec k One(Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") &&bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i")
|_=>false end.
Definition YehY(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:YBf YehX Ymj YehY/\YehX Yur=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YehZ(vs:list(panSem.v 64))pc ls sh:
lookup_code Yi(strlit "keccak256")vs=Some(pc,(ls,sh)) ->
exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[=_<- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(Ye9 n(eq_sym N))as[len ->];destruct(Ye9 out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem Yeha {F}(s u:state 64 F):
code s=Yi ->reached YBl s Yur u ->
exists dst n,Ya u(strlit "out")dst/\Ya u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D&P) &Hit).
destruct(Yf8 YehX Ymj YehY D P YBl s u Yur C eq_refl eq_refl At Hit)
as(p&v&Seen&_& [No|(f&args&ls&rt&Fn&_& (vs&A&Look&_) & ->)]);[discriminate|].
unfold YehY in Fn;apply bool_decide_spec in Fn;subst f;rewrite(YP _ _ C _ _ Seen)in Look.
destruct(YehZ _ _ _ _ Look)as(n&out&N&O);exists out,n;exact(conj O N).
Qed.
Import Qai.
End Qb10.

Module Qb11.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yehb {F} mark allow k sh f args b target(s dest:state 64 F):
forallb(YaG mark allow)(functions guestAst)=true ->code s=Yi ->
mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->
reached(DecCall k sh f args b)s target dest ->
exists pc ls rt v z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let bound:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args b)s b bound/\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(YaT mark allow Closed _ _ _ _(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition Yehc(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem Yehd {F} mark target key size tail(s dest:state 64 F)hp:
forallb(YaG mark Yehc)(functions guestAst)=true ->
mark(YbIh key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->
mark target=true ->size<dimword 64 ->code s=Yi ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
reached(YbIh key size tail)s target dest ->
exists u,reached(YbIh key size tail)s tail u/\reached tail u target dest/\
Ya u key hp/\w2n hp+size<=w2n(Yab hp(n2w size))<=w2n Yz.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(Yehb _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)
as(pc&ls&rt&val&z& (args&A&L&_) &Run&Edge&Tail).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn L)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
destruct(Yehb _ _ _ _ _ _ _ _ _ _ Closed(C:code bound=Yi)Off2 eq_refl Hit Tail)
as(pc2&ls2&rt2&v&mid& (vs&Args&Look&_) &Body&Edge2&After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as<-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(w&V&Arg& ->);injection V as<-.
destruct(YdT(set_locals ls2(dec_clock bound))mid(n2w size)v C Arg Body)as(h&Name&Room&Cap& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as<-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qb11.

Module Qb12.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBT QbD Qa1 Qaf QcP Qck Qb0v QSr Qb0x Qaa Qam Qfo Qbl Qax Qdy QFA QZ Qb10 Qb11.
Definition Yehe(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";
"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";
"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";
"fp_sub";"heap_mark";"heap_release";"max";"memcpy";"mod_half";"mod_sub";
"modinv_bin";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";
"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";
"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";
"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";
"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";
"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"].
Example nonhash_recovery_closed:forallb(YaG YehX Yehe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yehf:=Yh guestFn_signature_recovery_parameters.
Definition Yehg:=match YbIl with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma Yehh(v c:panSem.v 64)(hp:word64)pc ls rt:
lookup_code Yi(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->
pc=Yehf/\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP Yi(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(Yehf,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem Yehi {F}(en u:state 64 F)hp:
code en=Yi ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
reached Y7V en Yur u ->
exists entry,reached Y7V en Yehf entry/\reached Yehf entry Yur u/\
Ya entry(strlit "out_hash")hp/\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz.
Proof.
intros C Hp Top At.
destruct(Yehd YehX Yur(strlit "h")32 YbIl en u hp
ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s&Seen&Path&H&Fit).
pose proof(YP _ _ C _ _ Seen)as Cs.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters")
[Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]Yehg)s q t)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Tick)end.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as<-.
rewrite Cs in Look;destruct(Yehh v c hp _ _ _ Look)as(-> &Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(YaT YehX Yehe nonhash_recovery_closed _ _ _ _
(YP _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))
(eq_refl:excludes_site YehX Yehe Yehg=true)Tail)as No;discriminate No.
Qed.
End Qb12.

Module Qb13.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBT QbD Qa1 Qaf QcP Qck Qb0v QSr Qb0x Qam Qfo Qbl Qax Qdy QFA QZ QaP Qaa Qbx.
Section Trace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=
if stop p then true else if target p then false else if excludes_site target allow p then true else
match p with
|Seq a b=>trace_local a&&framed key a&&trace_local b
|If _ a b=>trace_local a&&trace_local b
|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b
|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k))&&trace_local b
|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(YaG target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition Yehj p s:=exists q u,stop q=true/\reached p s q u/\reached q u dst last/\FLOOKUP(locals u)key=Some value.
Lemma Yehk p s q u:child_run p s q u ->Yehj q u ->Yehj p s.
Proof. intros Edge(b&t&S&At&To&K);exists b,t;split;[exact S|split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma Yehl p s:code s=Yi ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->Yehj p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn[trace_local]in Check;
lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];
destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex;
[pose proof(YaT _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&Edge&Tail)];[rewrite Eq in T;congruence|];
apply(Yehk _ _ _ _ Edge);pose proof(Yfb _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0|+ (m,val))key=Some value);rewrite(Y1X _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+apply IHp1;assumption.
+apply IHp2;try assumption;erewrite Ybk;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with|- Yehj(if ?cond then _ else _)_=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(YaT _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+apply IHp;try assumption;change(FLOOKUP(locals s0|+ (m,val))key=Some value);rewrite(Y1X _ _ _ _ Diff);exact K.
Qed.
End Trace.

Section WordTrace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition Yehm:=Yehj stop key dst last(ValWord w).


Hypothesis Closed:forallb(YaG target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma Yehn p s:code s=Yi ->trace_local target stop allow key p=true ->
Ya s key w ->reached p s dst last ->Yehm p s.
Proof. exact(Yehl target stop allow key dst last(ValWord w)Closed Hit p s). Qed.
End WordTrace.
End Qb13.

Module Qb14.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBT QbD Qa1 Qaf QcP Qck Qb0v QSr Qb0x Qaa Qam Qfo Qbl Qax Qdy QFA QZ.
Import list.
Lemma Yeho {F}(s:state 64 F)args k(w:word64)vs:
Ya s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as<-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as<-;destruct(IH z eq_refl)as(us& -> &N);exists(v::us);cbn;auto.
Qed.
Lemma Yehp(ps:list(varname*shape))(us:list(panSem.v 64))k sh v fm:
List.length ps=List.length us ->
FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t]ps IH];intros[|u us]fm E;try discriminate E.
- change(FLOOKUP(fm|+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us(fm|+ (n,u)));cbn in E;lia.
Qed.
Definition Yehq(discard:bool)f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma Yehr {F}(s dest:state 64 F)discard f args key(w:word64)target ps k body rt:
code s=Yi ->Ya s key w ->List.length ps=List.length args ->
FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->
Yehq discard f(args++[Var Local key])<>target ->
reached(Yehq discard f(args++[Var Local key]))s target dest ->
exists en,reached body en target dest/\Ya en k w/\code en=Yi.
Proof.
intros C K Len Fn Ne Path;destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&u&Edge&Tail)];[contradiction|].
assert(Ent:exists ls rt',QJ.entry_call s f(args++[Var Local key])q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls&sh& (vs&Args&Look&_) & ->).
destruct(Yeho s args key w vs K Args)as(us& -> &N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply Yehp;lia|exact C]].
Qed.
End Qb14.

Module Qb15.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBT QbD Qa1 Qaf QcP Qck Qb0v QSr Qb0x Qaa Qam Qfo Qbl Qax Qdy QFA QZ Qb10 Qb11 Qb12 Qb13 Qb14 QaP.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition Yehs:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition Yeht k:=strlit(match k with|Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition Yehu k:=Yh(match k with|Signpre155=>guestFn_signing_hash_pre155|Sign155=>guestFn_signing_hash_155|Sign2930=>guestFn_signing_hash_2930|Sign1559=>guestFn_signing_hash_1559|Sign4844=>guestFn_signing_hash_4844|Sign7702=>guestFn_signing_hash_7702 end).
Definition Yehv k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition Yehw k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition Yehx k:=Yehq true(Yeht k)(Yehv k++[local_arg "out_hash"]).
Definition Yehy(p:prog 64)k:=match p with
|panLang.Call(Some(None,None))f[Var Local x;Var Local o]=>match k with Sign155=>false|_=>
bool_decide((f,x,o)=(Yeht k,strlit "tx",strlit "out_hash"))end
|panLang.Call(Some(None,None))f[Var Local x;Var Local c;Var Local o]=>match k with Sign155=>
bool_decide((f,x,c,o)=(Yeht k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end
|_=>false end.
Definition Yehz(p:prog 64):=existsb(Yehy p)Yehs.
Definition Yei0:=Yh guestFn_tx_signing_hash_mode.
Definition Yei1 k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));
match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition Yei2:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition YdQY:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition Yei3:=Yehq true(strlit "keccak256")(YdQY++[local_arg "out"]).
Definition Yei4(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[RField i(Var Local x);RField j(Var Local y);Var Local o]=>
bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out"))
|_=>false end.
Example signing_argument_routes:
trace_local YehX Yehz Yehe(strlit "out_hash")Yehf=true/\
trace_local YehX Yei4 Yehe(strlit "out")Yei0=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yei5 p:Yehz p=true ->exists k,p=Yehx k.
Proof.
unfold Yehz;intros Found;apply existsb_exists in Found as(k&_&Found);exists k.
destruct k;unfold Yehy in Found;
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;
apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma Yei6 p:Yei4 p=true ->p=Yei3.
Proof.
unfold Yei4;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition Yei7(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma Yei8 {F}(en u:state 64 F):
code en=Yi ->reached Yur en Yur u ->u=en.
Proof.
intros C At;destruct(Ya2 _ _ _ _ At)as[(_& <-)|(q&t&Edge&Tail)];[reflexivity|].
set(rest:=match Yur with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(YaT YehX Yei7 ltac:(vm_compute;reflexivity)rest _ Yur u
(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))eq_refl Tail)as No;discriminate No.
Qed.
Theorem Yei9 {F}(en u:state 64 F)hp:code en=Yi ->Ya en(strlit "out_hash")hp ->
reached Yehf en Yur u ->Ya u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants&Hash).
destruct(Yehn _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:YehX Yur=true)_ _ C Variants Out At)
as(p&caller&Choice&Site&To&Bound);destruct(Yei5 p Choice)as(k& ->).
pose proof(YP _ _ C _ _ Site)as C1.
destruct(Yehr caller u true(Yeht k)(Yehv k)(strlit "out_hash")hp Yur
(Yehw k)(strlit "out")(Yehu k)One C1 Bound ltac:(destruct k;reflexivity)
ltac:(destruct k;vm_compute;reflexivity)ltac:(discriminate)To)as(wrapper&W&H&Cw).
assert(Route:Yehu k=Yehq false(strlit "tx_signing_hash_mode")(Yei1 k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(Yehr wrapper u false(strlit "tx_signing_hash_mode")(Yei1 k)(strlit "out")hp Yur
Yei2(strlit "out")Yei0 One Cw H eq_refl ltac:(vm_compute;reflexivity)ltac:(discriminate)W)
as(mode&R&O&Cm).
destruct(Yehn _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:YehX Yur=true)_ _ Cm Hash O R)as(q&call&Mark&Where&Go&V).
apply Yei6 in Mark;subst q.
destruct(Yehr call u true(strlit "keccak256")YdQY(strlit "out")hp Yur
[(strlit "p",One);(strlit "n",One)](strlit "out")Yur One(YP _ _ Cm _ _ Where)V eq_refl
ltac:(vm_compute;reflexivity)ltac:(discriminate)Go)as(entry&E&Dst&Ce).
rewrite(Yei8 entry u Ce E);exact Dst.
Qed.
End Qb15.

Module Qb16.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbD Qb0v Qb0y Qb0x QSr Qai Qcz QZ Qaa QBT.
Import Qb0z Qbr Qdi Qgx Qah ProtectedGlobal.
Import Qb15 Qb12 Qb10 Qaf QcU Qeq QcY Qdx QcG Qax.
Definition YeiA(p:prog 64):=match p with DecCall _ _ f[] (DecCall k _ g _ _)=>
bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(YaG YeiA QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.






Import Qa1 Qad Qae.

Theorem YeiB {F}(start s pk:state 64 F)hp a:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start sender_body s ->
Yo s hp ->w2n a+8<=w2n hp<=w2n Yz ->w2n YG<=w2n a ->
reached YBl s Y7V pk ->YehN pk a.
Proof.
intros Map Base Seen Heap(Below&Limit)Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(Yn _ _ _ _ _ _ Public At)as Here.
destruct(Yeha s u Code Here)as(dst&n&Dst&Len).
assert(Floor:YjA(Yks(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(Yo9 YeiA YBl s pk Y7V(w2n a+8)
public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf&Buf&Gap&Fit).
pose proof(YP _ _ Code _ _ Public)as Cp.
destruct(Yehi pk u buf Cp Buf Fit At)as(entry&From&To&Out&Size).
pose proof(Yei9 entry u buf(YP _ _ Cp _ _ From)Out To)as Same.
unfold Ya in Dst,Same;rewrite Dst in Same;injection Same as<-.
assert(Layout:Yb4 u Yc8 Yc7 YG).
{ destruct(YeF _ _ _ _ start s recovery_sender_route(proj1 Map)Seen)
as(alloc&Visit&p&ready& [= <-] &Edge&_& <-).
eapply(YehF start alloc u Yur Map Base Visit);eapply Yn;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists Yc8,Yc7,YG,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(Yab dst(n2w 32)));lia.
Qed.
End Qb16.

Module Qb17.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE QaY QayJ QcU Qdx QcY Qeq QcG QQ QG.
Theorem YeiC {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F)low:
let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in
unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->
branch_slot_route key ds tail=true ->alloc_mark site=true ->
forallb(YaG alloc_mark QcG.writer_family)(functions guestAst)=true ->
YCI root=true ->size<dimword 64 ->code start=Yi ->
reached QG.entry_call start root initial ->YjA(Yks low)initial ->reached root initial goal last ->
exists b,Ya last key b/\low<=w2n b/\w2n b+size<=w2n Yz.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(YdZP _ _ _ _ _ _ _ _ U Safe C Begin At)as(s&Seen&q&u&D&E&Tail).
change(Some tail=Some q)in D;injection D as<-.
pose proof(YP _ _ C _ _ Begin)as Ci;pose proof(YP _ _ Ci _ _ Seen)as Cs.
destruct(Yo9 alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b&Hp&Low&High).
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc&ls&rt&val&t& (vs&Args&Look&_) &Run&En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as<-.
rewrite Cs in Look;destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(w&V&Arg& ->);injection V as<-.
destruct(YdT(set_locals ls(dec_clock s))t(n2w size)val Cs Arg Run)as(h&Name&Room&Cap& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as<-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold Ya;rewrite(YeUY _ _ _ _ _ _ _(proj2 U)Slot(Yfb _ _ _ _ Cs E)Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qb17.

Module Qb18.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE QaY QayJ QcU Qdx QcY Qeq QcG QQ QG Qb17 QSr QE4 QbE Qck Qao QaT Qaa QzZ QcS QFl QaKg QayG.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition YeiD(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition YeiE(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition YeiF(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition YeiG(k:point_use):=match k with normalize_sum=>Yh guestFn_ec_mul2|_=>Y2F end.
Definition YeiH k:=match find_binding(YeiD k)(YeiG k)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YeiI k(p:prog 64):=match p with
|panLang.Call _ f(Var Local x::_)|DecCall _ _ f(Var Local x::_)_=>bool_decide(f=YeiF k/\x=YeiD k)|_=>false end.
Definition YeiJ k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=YeiD k)|_=>false end.
Definition YeiK k:=List.hd[](lexical_paths(YeiI k)(YeiH k)).
Definition YeiL k:=lexical_at(YeiK k)(YeiH k).
Example point_use_routes k:
unique_route(binding_tail::YeiK k)(YeiI k)(DecCall(YeiD k)One(strlit "alloc")[Const(n2w 96)](YeiH k))(YeiL k) /\
route_root_checks(binding_tail::YeiK k)(YeiI k)YBl=true/\
branch_slot_route(YeiD k)(YeiK k)(YeiH k)=true/\
forallb(YaG(YeiJ k)QcG.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YeiM {F} k(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YBl s ->YjA(Yks low)s ->
reached YBl s(YeiL k)u ->exists b,Ya u(YeiD k)b/\low<=w2n b/\w2n b+96<=w2n Yz.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U&Safe&Slot&Closed).
eapply(YeiC YBl(YeiK k)(YeiI k)(YeiJ k)(YeiD k)
96(YeiH k)(YeiL k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
End Qb18.

Module Qb19.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE QaY QayJ QcU Qdx QcY Qeq QcG QQ QG Qb17 QSr QE4 QbE Qck Qao QaT Qaa QzZ QcS QFl QaKg QayG Qb18.
Import list.
Lemma YeiN(names:list varname)(args:list(panSem.v 64))tab k:
forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab|++ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros[|v vs]tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab|+ (x,v)) |++ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma YeiO {F}(s:state 64 F)f arg rest k(b:word64)ps sh body rt pc ls r:
code s=Yi ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->
FLOOKUP Yi f=Some((k,sh)::ps,(body,rt)) ->QJ.entry_call s f(arg::rest)pc ls r ->
Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D(vs&A&L&_);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as<-|discriminate].
rewrite C in L;destruct(Ycsx _ _ _ _ D _ _ _ _ L)as(_& ->);unfold Ya.
change(FLOOKUP((FEMPTY|+ (k,ValWord b)) |++ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite YeiN by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition YeiP wide:=if wide:bool then Yh guestFn_ec_mul2 else Yh guestFn_ec_to_affine.
Definition YeiQ wide:=strlit(if wide:bool then "out" else "pt").
Definition YeiR wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition YeiS wide(p:prog 64):=if wide:bool then match p with
|Seq(panLang.Call _ f[Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end
else match p with Dec k _(panLang.Load _(Op asm.Add[Var Local n;Const w]))(DecCall d _ g _(Seq _(DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64/\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition YeiT wide(p:prog 64):=YeiS wide p.
Definition YeiU wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=YeiR wide)|_=>false end.
Example point_body_origins wide:
forallb(YqF(YeiT wide)(fun f=>bool_decide(f=YeiR wide)))(functions guestAst)=true/\
forallb(YaG(YhU(YeiT wide)(fun _=>false))(fun _=>true))(functions guestAst)=true/\
YeZ(YeiU wide)YBl=(if wide then[YeiL multiply_out]else[YeiL normalize_sum;YeiL normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]);
(strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma YeiV {F} k(s:state 64 F)args ls rt b:
code s=Yi ->Ya s(YeiD k)b ->YN(YeiL k)(YeiF k)args ->
QJ.entry_call s(YeiF k)args(YeiP(match k with multiply_out=>true|_=>false end))ls rt ->
Ya(set_locals ls(dec_clock s))(YeiE k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_<-].
- eapply(YeiO s(strlit "ec_mul2")(Var Local(strlit "pq"))_ _ _ multiparameters One(Yh guestFn_ec_mul2)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(YeiO s(strlit "ec_to_affine")(Var Local(strlit "pq"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(YeiO s(strlit "ec_to_affine")(Var Local(strlit "sum"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem YeiW {F}wide(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YBl s ->YjA(Yks low)s ->
reached YBl s(YeiP wide)u ->
exists b,Ya u(YeiQ wide)b/\low<=w2n b/\w2n b+96<=w2n Yz.
Proof.
intros C Root Floor At;pose proof(YP _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D&Parents&Sites).
destruct(Yf8(YeiT wide)(fun _=>false)(fun f=>bool_decide(f=YeiR wide))D Parents YBl s u(YeiP wide)Cs
ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))
as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:YeiU wide p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[YeiU];apply bool_decide_spec;reflexivity. }
pose proof(Yc5 _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(YeiL ?k)_=>
destruct(YeiM k start s st low C Root Floor Site)as(b&Hb&L&H);
exists b;split;[exact(YeiV k st args ls rt b(YP _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
Qed.
End Qb19.

Module Qb1A.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE QaY QayJ QcU Qdx QcY Qeq QcG QQ QG Qb17 QSr QE4 QbE Qck Qao QaT Qaa QzZ QcS.
Definition YeiX:=match find_binding(strlit "okr")Y2F with Some b=>b|None=>Skip end.
Definition YeiY(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition YeiZ(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition Yeia(p:prog 64):=match p with Dec k _(Var Local x)_=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition Yeib(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:
unique_route[binding_tail]YeiY(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]YeiX)YeiX/\
forallb(YaG YeiZ QcG.writer_family)(functions guestAst)=true/\
forallb(YqF Yeia Yeib)(functions guestAst)=true/\
forallb(YaG(YhU Yeia(fun _=>false))(fun _=>true))(functions guestAst)=true/\
YeZ YeiY YBl=[YeiX].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yeic(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>Yeib f|_=>false end.
Example all_decompress_callers:YeZ Yeic YBl=[YeiX].
Proof. vm_compute;reflexivity. Qed.
Lemma Yeid {F}(s:state 64 F)args ls rt b:
code s=Yi ->Ya s(strlit "pr")b ->YN YeiX(strlit "secp256k1_decompress_r")args ->
QJ.entry_call s(strlit "secp256k1_decompress_r")args(Yh guestFn_secp256k1_decompress_r)ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call(vs&Args&Look&_).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_<-];cbn[OPT_MMAP eval]in Args;unfold Ya in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Yh guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(Ycsx _ _ _ _ D _ _ _ _ Look)as(_& ->);reflexivity.
Qed.
Theorem Yeie {F}(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YBl s ->YjA(Yks low)s ->
reached YBl s(Yh guestFn_secp256k1_decompress_r)u ->
exists b,Ya u(strlit "out")b/\low<=w2n b/\w2n b+96<=w2n Yz.
Proof.
intros C Root Floor At;pose proof(YP _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U&Written&Decl&Parents&_).
destruct(Yf8 Yeia(fun _=>false)Yeib Decl Parents YBl s u(Yh guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)
as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:Yeic p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc5 _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(YeiC YBl[]YeiY YeiZ(strlit "pr")96 YeiX YeiX
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b&Hb&L&H).
exists b;split;[exact(Yeid st args ls rt b(YP _ _ Cs _ _ Site)Hb Call Ent)|auto].
Qed.
End Qb1A.

Module Qb1B.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao Ql3 QbN Qaj Qau Qah Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qgx Qad ProtectedGlobal Qbk.
Import QFO QFw QE4 Qb0x QSr QFq QBT QZ QdT QfF Qb1A Qb19 Ql4 QayG QayF QcU QcY Qdx Qb0z QcG Qax.
Example multiplication_entry_observed:forallb(YaG(YeiT true)QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb1B.

Module Qb1C.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE QaY QayJ QcU Qdx QcY Qeq QcG QQ QG Qb17 QSr QE4 QbE Qck Qao QaT Qaa QzZ QcS QFl QaKg QayG Qb1A QFq Ql4.
Inductive emission_link:=YZ5|public_curve|emit_x|emit_y.
Definition Yeif k:=match k with YZ5=>YbIi|public_curve=>Y7V|_=>Y2F end.
Definition Yeig k:=match k with YZ5=>match find_binding(strlit "pk")YbIi with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>Yeif k end.
Definition source_slot k:=strlit(match k with YZ5=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition Yeih k:=strlit(match k with YZ5=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition Yeii k(p:prog 64):=match k,p with
|YZ5,panLang.Call _ f[Var Local tx;Var Local cid;_]=>bool_decide(f=Yeih k/\tx=strlit "tx" /\cid=strlit "chain_id")
|public_curve,DecCall _ _ f[_;_;_;_;Var Local o]_=>bool_decide(f=Yeih k/\o=strlit "out64")
|emit_x,panLang.Call _ f[Var Local x;_]|emit_y,panLang.Call _ f[Var Local x;_]=>bool_decide(f=Yeih k/\x=strlit(match k with emit_y=>"qy"|_=>"qx" end))
|_,_=>false end.
Definition Yeij k:=List.hd[](lexical_paths(Yeii k)(Yeig k)).
Definition Yeik k:=lexical_at(Yeij k)(Yeig k).
Definition Yeil(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:
unique_route(binding_tail::Yeij YZ5)(Yeii YZ5)
(DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](Yeig YZ5))(Yeik YZ5) /\
route_root_checks(binding_tail::Yeij YZ5)(Yeii YZ5)YBl=true/\
branch_slot_route(strlit "pk")(Yeij YZ5)(Yeig YZ5)=true/\
forallb(YaG Yeil QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:
unique_route(Yeij k)(Yeii k)(Yeig k)(Yeik k) /\
route_root_checks(Yeij k)(Yeii k)YBl=true/\branch_slot_route(source_slot k)(Yeij k)(Yeig k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem Yeim {F}(start s t:state 64 F)low:code start=Yi ->
reached QG.entry_call start YBl s ->YjA(Yks low)s ->
reached YBl s(Yeik YZ5)t ->exists b,Ya t(strlit "pk")b/\low<=w2n b/\w2n b+72<=w2n Yz.
Proof.
intros C R H P;destruct key_buffer_routes as(U&S&K&Cl).
exact(YeiC YBl _ _ _(strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity)eq_refl C R H P).
Qed.
Theorem Yein {F} k(start s t:state 64 F):code start=Yi ->
reached QG.entry_call start YBl s ->reached YBl s(Yeik k)t ->
exists en,reached YBl s(Yeig k)en/\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U&Safe&Slot).
destruct(YdZP _ _ _ _ _ _ _ _ U Safe C R P)as(en&From&Way);exists en;split;[exact From|].
exact(YeUY _ _ _ _ _ _ _ U Slot(YP _ _(YP _ _ C _ _ R)_ _ From)Way).
Qed.
End Qb1C.

Module Qb1D.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QG QT QN QU QzZ Qb14.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Lemma Yeio {F}(s:state 64 F)args e(w:word64)vs:
eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as<-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as<-;destruct(IH z eq_refl)as(us& -> &N);exists(v::us);cbn;auto.
Qed.
Lemma Yeip {F}(s:state 64 F)f args e(b:word64)ps k body rt pc ls sh:
code s=Yi ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->
FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->QJ.entry_call s f(args++[e])pc ls sh ->
Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D(vs&A&Look&_);destruct(Yeio s args e b vs V A)as(us& -> &N).
rewrite C in Look;destruct(Ycsx _ _ _ _ D _ _ _ _ Look)as(_& ->);apply Yehp;lia.
Qed.
End Qb1D.

Module Qb1E.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE QaY QayJ QcU Qdx QcY Qeq QcG QQ QG Qb17 QSr QE4 QbE Qck Qao QaT Qaa QzZ QcS QFl QaKg QayG Qb1A QFq Qb1C Qb1D Ql4.
Definition Yeiq k:=match Yeik k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[]end.
Definition Yeir k:=List.removelast(Yeiq k).
Definition Yeis k:=match k with YZ5=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with YZ5|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(Yeis k))]|_=>Var Local(source_slot k)end.
Definition Yeit k(b:word64):=match k with YZ5|emit_y=>(b+n2w(Yeis k))%w|_=>b end.
Definition Yeiu k:=match k with YZ5=>Y7V|public_curve=>Y2F|_=>YdOr end.
Definition Yeiv k:=strlit(match k with YZ5=>"out64"|_=>"out" end).
Definition Yeiw k:=let word4:=Comb[One;One;One;One]in match k with YZ5=>[(strlit "tx",One);(strlit "chain_id",One)]
|public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)]
|_=>[(strlit "a",word4)]end.
Example link_dispatch k:
Yeiq k=Yeir k++[link_value k] /\List.length(Yeiw k)=List.length(Yeir k) /\
FLOOKUP Yi(Yeih k)=Some(Yeiw k++[(Yeiv k,One)],(Yeiu k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma Yeix {F} k(s:state 64 F)args ls rt b:code s=Yi ->Ya s(source_slot k)b ->
YN(Yeik k)(Yeih k)args ->QJ.entry_call s(Yeih k)args(Yeiu k)ls rt ->
Ya(set_locals ls(dec_clock s))(Yeiv k)(Yeit k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A&L&Fn).
assert(Args:Yeiq k=args)by(destruct k;exact(proj2 Call)).
rewrite<-Args,A in Ent;refine(Yeip s(Yeih k)(Yeir k)(link_value k)_(Yeiw k)_ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value Yeit Yeis eval OPT_MMAP];unfold Ya in H;rewrite H;reflexivity.
Qed.
End Qb1E.

Module Qb1F.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE QaY QayJ QcU Qdx QcY Qeq QcG QQ QG Qb17 QSr QE4 QbE Qck Qao QaT Qaa QzZ QcS QFl QaKg QayG Qb1A QFq Qb1C Qb1E Ql4.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition Yeiy stage:=match stage with public_stage=>YZ5|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition Yeiz stage:=match stage with emitter_stage=>Y2F|_=>YBl end.
Definition Yej0 stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[Yeiy stage]end.
Definition Yej1 stage(p:prog 64):=match stage,p with
|public_stage,DecCall _ _ f[] (DecCall k _ g _(DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters")
|curve_stage,DecCall k _ f _(Seq _(DecCall d _ g[_;panLang.RStruct(Const w::_)]_))=>bool_decide(w=n2w 13822214165235122497/\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt")
|emitter_stage,Seq(If _(DecCall k _ f[RField i(Var Local x)]_)_)_=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3/\x=strlit "a")
|_,_=>false end.
Definition Yej2 stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
(match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition Yej3 stage(p:prog 64):=match p with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=Yeih(Yeiy stage))&&negb(existsb(fun k=>Yeii k p)(Yej0 stage))
|_=>false end.
Example stage_origins stage:let entry:=Yej1 stage in let name:=Yeih(Yeiy stage)in
forallb(YqF entry(fun f=>bool_decide(f=name)))(functions guestAst)=true/\
forallb(YaG(YhU entry(fun _=>false))(fun _=>true))(functions guestAst)=true/\
forallb(YaG(Yej3 stage)(Yej2 stage))(functions guestAst)=true/\
excludes_site(Yej3 stage)(Yej2 stage)(Yeiz stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:YeZ(Yeii k)QG.entry_call=[Yeik k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem Yej4 {F} stage(start r u:state 64 F):
code start=Yi ->reached QG.entry_call start(Yeiz stage)r ->
reached(Yeiz stage)r(Yeiu(Yeiy stage))u ->
exists k t args ls rt,List.In k(Yej0 stage) /\reached(Yeiz stage)r(Yeik k)t/\
YN(Yeik k)(Yeih k)args/\QJ.entry_call t(Yeih k)args(Yeiu k)ls rt/\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(YP _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D&Parents&Closed&Safe).
destruct(Yf8(Yej1 stage)(fun _=>false)(fun f=>bool_decide(f=Yeih(Yeiy stage)))D Parents
(Yeiz stage)r u(Yeiu(Yeiy stage))Cr ltac:(destruct stage;reflexivity)ltac:(destruct stage;reflexivity)
R ltac:(destruct stage;reflexivity))as(p&t&At&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(YaT _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>Yeii k p)(Yej0 stage)=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[Yej3]in Good;
assert(E:bool_decide(Yeih(Yeiy stage)=Yeih(Yeiy stage))=true)by(apply bool_decide_spec;reflexivity);
rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k&K&Tag).
pose proof(Yc5 _ _ _ _ _ C(Yn _ _ _ _ _ _ Root At)Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[Yej0 Yeiy]in K;repeat destruct K as[<-|K];auto;contradiction.
Qed.
End Qb1F.

Module Qb1G.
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
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahE QaY QayJ QcU Qdx QcY Qeq QcG QQ QG Qb17 QSr QE4 QbE Qck Qao QaT Qaa QzZ QcS QFl QaKg QayG Qb1A QFq Qb1C Qb1D Ql4 Qb1E Qb1F QZ.
Definition Yej5 {F}(s:state 64 F)key low size:=exists b,Ya s key b/\low<=w2n b/\w2n b+size<=w2n Yz.
Lemma Yej6 {F}(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YBl s ->YjA(Yks low)s ->
reached YBl s Y7V u ->Yej5 u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(Yej4 public_stage start s u C Root At)as(k&st&args&ls&rt& [<-|[]] &Site&Call&Ent& ->).
destruct(Yeim start s st low C Root Floor Site)as(b&Hb&Lo&Hi).
pose proof(Yeix YZ5 st args ls rt b(YP _ _(YP _ _ C _ _ Root)_ _ Site)Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite Yq by(pose proof(w2n_lt Yz);lia);lia].
Qed.
Lemma Yej7 {F}(start s u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YBl s ->YjA(Yks low)s ->
reached YBl s Y2F u ->Yej5 u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(Yej4 curve_stage start s u C Root At)as(k&st&args&ls&rt& [<-|[]] &Site&Call&Ent& ->).
destruct(Yein public_curve start s st C Root Site)as(pk&P&Same).
destruct(Yej6 start s pk low C Root Floor P)as(b&Hb&Lo&Hi).
assert(H:Ya st(source_slot public_curve)b)by(unfold Ya;rewrite Same;exact Hb).
exists b;split;[exact(Yeix public_curve st args ls rt b(YP _ _(YP _ _ C _ _ Root)_ _ Site)H Call Ent)|auto].
Qed.
Theorem Yej8 {F}(start s en u:state 64 F)low:code start=Yi ->
reached QG.entry_call start YBl s ->YjA(Yks low)s ->
reached YBl s Y2F en ->reached Y2F en YdOr u ->Yej5 u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(Yn _ _ _ _ _ _ Root Curve)as Full.
destruct(Yej4 emitter_stage start en u C Full At)as(k&st&args&ls&rt&K&Site&Call&Ent& ->).
pose proof(Yn _ _ _ _ _ _ Curve Site)as Caller;destruct(Yein k start s st C Root Caller)as(orig&O&Same).
destruct K as[<-|[<-|[]]];destruct(Yej7 start s orig low C Root Floor O)as(b&Hb&Lo&Hi).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(Yeix emit_x st args ls rt b(YP _ _(YP _ _ C _ _ Full)_ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(Yeix emit_y st args ls rt b(YP _ _(YP _ _ C _ _ Full)_ _ Site)H Call Ent)|rewrite Yq by(pose proof(w2n_lt Yz);lia);lia].
Qed.
End Qb1G.

Module Qb1H.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QT QU Qb19 QE4 Qb1A QdJ QayG QcY Qdx Qb1B QQ QdT QayF Qeq Qab Qb0x Qaf QJ QFO Qb1G QBT Ql4 Qaa QFw QSr Qb0z QG QcU Qad Qu2 Qae.

Open Scope N_scope.

Theorem Yej9 {F}(start s pk:state 64 F)hp a ws:
mapped start ->reached QG.entry_call start sender_body s ->
Yo s hp ->w2n a+8<=w2n hp<=w2n Yz ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yhq=Some(ValWord ws)) ->
reached YBl s Y7V pk ->YehO pk a.
Proof.
intros Map Seen Heap(Below&Limit)Workspace Stable Public en t rv At Run.
assert(Call:reached QG.entry_call start YBl s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(YP _ _(proj1 Map)_ _ Call)as Code.
assert(Floor:YjA(Yks(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(Yn _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s Y2F en).
{ rewrite sender_call_layout;eapply Yn;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(Yn _ _ _ _ _ _ Seen From)as Full.
apply(YeU5 en t a rv(path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yh guestFn_fn_mul).
exact(YeV4 start v z ws a res Map
(Yn _ _ _ _ _ _ Full Site)(Stable _ _(Yn _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt Yz)as Fit.
split;[|split;[|split]];intros e E.
+destruct(Yeie start s e(w2n a+8)(proj1 Map)Call Floor
(Yn _ _ _ _ _ _ Curve E))as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
+pose proof(Yn _ _ _ _ _ _ Curve E)as Path.
destruct(YeiW true start s e(w2n a+8)(proj1 Map)Call Floor Path)
as(dst&Out&Low&High).
destruct(Yo9(YeiT true)YBl s e mul2(w2n a+8)
multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))
as(cap&Ptr&Gap&Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+destruct(YeiW false start s e(w2n a+8)(proj1 Map)Call Floor
(Yn _ _ _ _ _ _ Curve E))as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
+destruct(Yej8 start s en e(w2n a+8)(proj1 Map)Call Floor Curve E)
as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qb1H.

Module Q26.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QdJ Qan Qb16 Qcb QQ Qab Qai Qb0x QJ QBT Qb1H Qaa Qb0v QSr Qb0z Qb0y QG Qad Qu2 Qae.

Open Scope N_scope.

Theorem YejA {F}(start s t:state 64 F)lower hp sender a ws:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->
evaluate(YBl,s)=(None,t) ->lower<=clock t ->
Ya s(strlit "sender")sender ->Yo s hp ->
w2n sender+20<=w2n hp<=w2n Yz ->
w2n YG<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yhq=Some(ValWord ws)) ->
Yo t hp/\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap(Room&Limit)Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(YehU s t sender(proj1 Ms)Sender Run)
as(en&last&rv&tx&cid&At&Body&Tx&Id&Out&EnterG&EnterM&ExitM&ExitG).
pose proof(YehG start s Map Base Seen)as Layout.
assert(EnLayout:Yb4 en Yc8 Yc7 YG).
{ unfold Yb4 in*;rewrite EnterG;exact Layout. }
assert(EnHeap:Yo en hp)by(unfold Yo;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n Yz)by lia.
assert(Regions:forall pk,reached YbIi en Y7V pk ->
YehM pk a/\YehN pk a/\YehO pk a).
{ intros pk Visit.
pose proof(Yn _ _ _ _ _ _ At Visit)as Public.
split.
+exact(YehW start s t pk lower hp a Map Base Releases Saved Seen
Run Time Heap(proj1 Older)Limit Public).
+split.
*exact(YeiB start s pk hp a Map Base Seen Heap Older Above Public).
*exact(Yej9 start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(YehQ en last tx cid hp sender _ _ _ a rv
(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below
(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast&Cell).
split.
- unfold Yo;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End Q26.

Module Q5I.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QU QdJ QaT Qa9 QcQ Qbk QQ Qab Qc8 Qaf QJ QFv Qaa QN QG Qu2.

Open Scope N_scope.

Local Example sender_after_state_init:
forallb(cut_entry Yd3 YeUQ YMJ)(functions guestAst)=true/\
Ye7 Yd3 YeUQ YMJ QG.entry_call=true/\
Ye7 Yd3 YeUQ YMJ sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YejB input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start sender_body s ->
exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs/\
forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yhq=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed&Scan&Target).
destruct(Yfm _ _ _ Closed _ _ _ _ Code Scan Target At)as(q&st&Marker&Visit&Tail).
pose proof(Yc5 Yd3 _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycsb input ctxt s0 k st D Visit)as(bs&ws&Block&Workspace&Floor).
pose proof(YP _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ st _ s Ct
(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(Yak _ _ workspace_table_checked Yem st p v Ct
eq_refl(Yn _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End Q5I.

Module Q27.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import Qje QdV QauA Qhv QbR Qh5 Qs7.

Import Qtc QmQ Qa5.
Lemma YejC {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:
let builder:=BuilderKeyBuffer buf in
mapped en ->YaZ en bs pl rows n bo arr tx log builder ->
YcM en hp directory segments records zones ->
Ylr en hp bs pl rows n bo arr tx log builder segments records zones ->
YqD en bs pl rows n bo arr tx log builder buf segments records zones ->
Yv1 directory records zones floor ->
w2n bs<=floor ->Yo en hp ->Yo last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yz ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
YcM last top directory segments records zones/\
Ylr last top bs pl rows n bo arr tx log builder segments records zones/\
YqD last bs pl rows n bo arr tx log builder buf segments records zones/\
forall b len,Yeo en hp directory segments records zones b len ->
forall a,YB b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor
Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0&_&_&H&_&_&BsTx&TxEnd&_).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,Yeo en hp directory segments records zones b len ->
forall a,YB b len a ->memory last a=memory en a).
{ intros b len Piece a[Lo Hi].
pose proof(YuU en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(Ync en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(Ypj en last hp top directory segments segments records zones Dir M Dom Byte Top
(proj1 Span)(or_introl eq_refl) (Names _(or_intror(or_intror(or_introl eq_refl))))Pieces).
- split.
+refine(proj1(YeDh en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap(Y2J _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
*split;[exact Dom|intros a Cell;unfold YB in Cell;apply Keep;lia].
*split;[exact Dom|intros a Cell;unfold YB in Cell;apply Keep;lia].
*intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready&Apart).
destruct(Yda en hp r b len Ready Seg)as(Lo&End).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybq;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YB in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base&_);unfold sourceBase in Base;lia.
+split.
*exact(YeF5 en last bs pl rows n bo arr tx log builder hp top buf segments records zones
Group(proj1 Dir)Top A Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))
Dom Byte Keep(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ix).
*exact Pieces.
Qed.

Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:
let builder:=BuilderKeyBuffer buf in
mapped en ->YaZ en bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=floor ->Yo en hp ->Yo last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yz ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions)Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(YejC en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&_).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj(N.le_trans _ _ _ Bound(proj1 Span))Regions))))).
Qed.

Lemma YejD {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:
let builder:=BuilderKeyBuffer buf in
mapped en ->YaZ en bs pl rows n bo arr tx log builder ->
Yf7 en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs<=w2n arr+128 ->
w2n bs<=floor ->Yo en hp ->Yo last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yz ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
Yf7 last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)
Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(YejC en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index&Global&_&Low&Ready&_).
apply(YeFW en last h top directory seg seg rec zones ceiling index
Dir Reads Pieces Global(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF en last h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Yda en h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia.
Qed.
End Q27.

Module Q33.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN Qiq QfM Qcz Qav Qai QG QJ QQ Qaf Qax QxD QbH QjX Qcn Qad Qae.
Open Scope N_scope.
Local Opaque Yi.
Import Qu2.
Definition YejE(p:prog 64):=match p with
|DecCall k One f[Const w]_=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24)
|_=>false end.
Local Example sender_alloc_closed:
forallb(YaG YejE YlV)(functions guestAst)=true/\
forallb(YaG YejE Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YejF {F}(start alloc:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start YCR alloc ->
lower<=clock alloc ->Yo alloc hp ->aligned 3 hp/\w2n hp<=w2n Yz.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C&I).
assert(A:Y8 alloc).
{ refine(YkR YejE start alloc YCR lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yo in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.
End Q33.

Module QQK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT.
Definition YmN(extra:word 64->N->Prop) (key:word 64)b len:=
extra b len \/(b=key/\ len=24).
Lemma YejG extra key:
aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(YmN extra key)key.
Proof.
intros Al Fit;split;[lia|intros a(j&J& ->);exists key,24;split;[right;auto|]].
unfold YB;rewrite(Yns key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:
globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)YBl=true/\
globals_check(Yag false)(preserves_key(Yag false)24)YBl=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example sender_globals:
globals_check(strlit "bs")(preserves_key(strlit "bs")24)YBl=true/\
globals_check(strlit "ts")(preserves_key(strlit "ts")24)YBl=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->evaluate(YBl,s)=(None,t) ->lower<=clock t ->
reached QG.entry_call start YCR alloc ->
Yo alloc key ->Yo s hp ->Ya s(strlit "sender")key ->
aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n Yz ->
memory s=memory alloc ->globals s=globals alloc|+ (strlit "heap_ptr",ValWord hp) ->
forall bs pl rows n bo arr tx log buf extra,w2n YG<=w2n bs ->
Ycx bs pl rows n bo arr tx log buf extra alloc ->
query_owned(YmN extra key)key/\
Ycx bs pl rows n bo arr tx log buf(YmN extra key)t/\
w2n bs+80<=w2n key/\
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\
forall cell directory floor,w2n bs<=floor ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead(Space&Limit)Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group&_).
pose proof Group as(h&old&fresh&Ptr&_&_&BsTx&TxKey&Bs&Ts&_).
unfold Yo in Ptr;rewrite Hkey in Ptr;injection Ptr as<-.
destruct(YejB input ctxt s0 k s D At)as(bs' &ws&Name&Low&Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->Yo t hp/\memory t a=memory alloc a).
{ intros a L E;destruct(YejA start s t lower hp key a ws
M Base U P At Run Cut Sender Hptr ltac:(lia)ltac:(lia)E ltac:(lia)Stable)as(End&W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qbh.reached_byte_order _ _ _ _ At);symmetry;exact(Qbh.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name[<-|[<-|[<-|[<-|[]]]]];
first[rewrite(globals_check_sound _ _(Ybx _ 24)_(proj1 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _(Ybx _ 24)_(proj2 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _(Ybx _ 24)_(proj1 sender_directory_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _(Ybx _ 24)_(proj2 sender_directory_globals)s t None(proj1 Ms)Run)];
rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ refine(Yd4p alloc t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)key hp Group Hkey End Ahead
ltac:(lia)_ _ Dom Be(fun a L E=>proj2(Keep a L E))).
- exact(Names _(or_introl eq_refl)).
- exact(Names _(or_intror(or_introl eq_refl))). }
split;[exact(YejG extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(YehB alloc t bs pl rows n bo arr tx log buf extra(YmN extra key)key hp
Layout Active Hkey End ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))_).
intros b len[Old|[-> ->]];[now left|right;change(w2n YG)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp
(path_mapped _ _ _ _ M Before)Group Scan Below Hkey End Ahead ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))Names).
Qed.
End QQK.

Module Q4V.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QaN Qch Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS QaeK QQw Qll QQD QagI Qn1 Qbr Qa7 Qri QcP Qck QfX QagH QbH QbD QAV Qax.
Local Abbreviation body:=(before_mark Ym0(Yde false)).
Import Qb0r Qmo Qpl.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma YejH a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma YejI k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->
mark(DecCall k sh f args b)=false ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh/\
caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma YejJ a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b/\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End Q4V.

Module Qb1I.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbx QbE Qax QN QT Q2N Qbl.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f&&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];
pose proof(Yfb _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End Qb1I.

Module Qb1J.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QagH QQD QbD QagI QR0 QBL Qbk QaT Qdi Qa6C Qbx Qb1I.
Definition YejK high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:
forallb(YaG YNY YxL)(functions guestAst)=true/\
checked_binding_spine YNY YxL Yal=true/\
incoming_slot YNY(strlit "index")Yal=true/\
forall high,incoming_slot(YdVL(YejK high))(strlit "index")Yb0=true.
Proof. repeat split;try(vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma YejL {F} high(s u:state 64 F):
code s=Yi ->reached Yb0 s(Store(YPC high)(YUX high))u ->
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=YejK high).
assert(K:YdVK k(Store(YPC high)(YUX high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin&Closed&Check&_).
destruct(YdL4 _ _ _ _ _ Origin C At K)as(p&x&Parent&Edge&Seen).
pose proof(YTQ _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(YazR _ _ _ _ _ _ Way(proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn[YdVL]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End Qb1J.

Module Q3i.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG QIU QmY.
Example receipt_allocation_unique_check:
forallb(YaG YdXU YXK)(functions guestAst)=true/\
YeZ(fun p=>negb(separated YdXU YXK p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YejM {F}(start s t:state 64 F):
code start=Yi ->reached QG.entry_call start YtC s ->reached QG.entry_call start YtC t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed&Static).
exact(Ydb5 _ _ Closed QG.entry_call start YtC s t C Static eq_refl A B).
Qed.
End Q3i.

Module Q6v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qbx Qaw Qad Qb1J QR0 QBL QagI Qdi Qao Qb1I Qa6C QaT Qbk QmY QaXE QAV QQw Qa7 Qko QbC Qbf Qaa.
Import extra.
Import Qb0r QbH Q3i Qri Qpl QPk Q4j.
Definition YejN(high:bool):=
[seq_second;seq_second;binding_tail]++(if high then[seq_second]else[]).
Definition YejO(high:bool):=if high then Seq(YYN true)Yte else Y8T.
Example encoded_parent_checks:forall high,
YpH(Yegr high)(YejO high) /\
unique_route(YejN high)(YNH[seq_first](Yegr high))Yal(YejO high) /\
slot_route(strlit "index")(YejN high)Yal=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.

Theorem YejP {F} high(start u pub:state 64 F)count:
mapped start ->reached QG.entry_call start YtC pub ->Ya pub(strlit "ntx")count ->
reached QG.entry_call start(YYN high)u ->
exists j,Ya u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent&Route&Slot).
assert(On:Yegr high(YYN high)=true)by(destruct high;reflexivity).
destruct(Yki _ _ _ _ _ Parent(proj1 M)At On)as(x&Seen&Edge).
destruct(YeF _ _ _ _ start x Route(proj1 M)Seen)as(en&Entry&Path).
pose proof(Yl6 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(Ycql start en M Entry)as(init&head&j&ls&rv&last&Visit&Past&Guard&Id&Cap&Rest).
destruct(Ycqp start init M Visit)as(pub2&Pub2&_&Same).
pose proof(YejM start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold Ya;rewrite Keep;exact Id|].
apply(Ycqo start init head j count M Visit Past);[unfold Ya;rewrite Same;exact Count|exact Guard].
Qed.
End Q6v.

Module Q5Y.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QaN Qch Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS QaeK QQw Qll QQD QagI Qn1 Qbr Qa7 Qri QcP Qck QfX QagH QbH QbD QAV Qax.
Local Abbreviation body:=(before_mark Ym0(Yde false)).
Import Qb0r Qmo Q4V Q6v Qav Qah6 QPk Qwl QFz QaUt Qaa Qpl Q4j.
Lemma YejQ {F}(m enc:state 64 F):
evaluate(YbDp,m)=(None,enc) ->memory enc=memory m/\
forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold YbDp in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as<-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End Q5Y.

Module QNy.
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
Import QaN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=
if early p then Some p else if late p then None else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma YejR p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn[first_before];rewrite H;reflexivity. Qed.
Theorem Ywy {F} target(last:state 64 F)p s q:
caller_path late target last p s ->first_before p=Some q ->
exists u,caller_path early q u p s/\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn[first_before];intro Found.
- rewrite(YejR target H)in Found;destruct(early target)eqn:Hit.
+injection Found as<-;eexists;split;apply at_mark;assumption.
+discriminate Found.
- destruct(early(Dec k sh e b))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply after_dec;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(mid&Left&Right);exists mid;split;[eapply after_dec;eassumption|exact Right].
- destruct(early(Seq a b))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply after_seq;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(st&Left&Right);exists st;split;[eapply after_seq;eassumption|exact Right].
- destruct(early(DecCall k sh f args q0))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply after_bind;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(st&Left&Right);exists st;split;[eapply after_bind;eassumption|exact Right].
Qed.
End FirstCut.
Import QJ.
Lemma YO7 {F} mark target(u s:state 64 F)key sh f args tail:
mark(DecCall key sh f args tail)=false ->caller_path mark target u(DecCall key sh f args tail)s ->
exists pc ls rt val z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let bound:=set_var key val(set_locals(locals s)z)in
child_run(DecCall key sh f args tail)s tail bound/\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End QNy.

Module Qb1K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB.
Open Scope N_scope.

Import Qaq Qak QY Qcc QNO QSq.

Import Q0i QcS QLm QiK Qv9 Qko QAv.

Import Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz QFz Qfe Qfx Qbb Qcj Qbs.
Lemma YejS {F}(s:state 64 F)hp bs pl rows n bo arr dst:
sourceBase<=w2n bs ->Yr1 s bs ->w2n(YE bs)<=w2n dst ->Yegs s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start&End&Records)Bound log buf items Group Rows q In b len Seg[Lo Hi].
destruct(YcnB s bs(YE bs)(block_rows++[YaF])(Yab bs(n2w 80))
ltac:(lia)Ycn9 Records)as(initial&Bind&Ordered).
assert(Eq:items=initial).
{ apply(YuE s hp(YE bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(Y9Z s _ _ _ item Ordered Member)as(stop&_&Max&Ready).
exact(Ycn1 s stop _ item Ready Max). }
subst items;destruct(Y9Z s _ _ _ q Ordered In)as(stop&_&Max&Ready).
destruct(Yda s stop q b len Ready Seg);lia.
Qed.
End Qb1K.

Module QgE.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QAz QFz Qcj Qbb QbA Qbd Qbs Qnl Qfx Qb1K Qaz QbD QZ.
Import Parameters.
Definition Yc6(bo req:word 64):=w2n req+128-w2n bo.
Definition YMY owns(bo req b:word 64)(bytes:N):Prop:=
owns b bytes \/(b=bo/\bytes=Yc6 bo req).
Definition YejT(bo req:word 64)(items:list table_instance):=
forall q,List.In q items ->forall b bytes,YZ q b bytes ->
YU bo(Yc6 bo req)b bytes.
Lemma YejU {F}(s:state 64 F)hp owns items bo req:
YdP s hp owns items ->YejT bo req items ->
YdP s hp(YMY owns bo req)items.
Proof.
intros(G&Peers)Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R&Apart);split;[exact R|].
intros base len b n[Old|[-> ->]]Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.





Import QaQ QIk Qmt.
Lemma YejV {F}(s:state 64 F)lo hi items bo req:
ordered_instances s lo hi items ->
w2n hi<=w2n bo \/ (w2n bo<=w2n req/\w2n req+128<=w2n lo) ->
YejT bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(Y9Z s hi items lo q Ordered In)as(stop&Min&Max&Ready).
destruct(Yda s stop q b len Ready Seg).
unfold YU,Yc6;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.


Lemma YejW bo req old fresh:
YejT bo req old ->YejT bo req fresh ->
YejT bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End QgE.

Module QPn.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QC9 QgE Qcj.
Definition YGq {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->
YdP s hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
YejT bo arr(old++fresh).



Import QFz Qem.
End QPn.

Module Q6w.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import Qje QdV QauA Qhv QbR Qh5 Qs7.

Import QPn QgE Qmt Qa5.

Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
YGq s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
YaZ t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
YGq t bs pl rows n bo arr tx log builder/\
forall extra,Ycx bs pl rows n bo arr tx log buf extra s ->Ycx bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)
Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx)in*.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:Yo t hp)by(unfold Yo;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Gr':YdP t hp owns(old++fresh)).
{ apply(Yw6 s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a I Seg[Lo End];pose proof(Sep r I b len Seg).
unfold YU,Yc6 in*;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(YaR t bs)(block_rows++[YaF])os ->
List.Forall2(YaR t tx)tx_rows fs ->YdP t top owns(os++fs) ->old=os/\fresh=fs).
{ intros top os fs B T G;exact(YpQ t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:YaZ t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra(_&Size&Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold Yo in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh(proj1 Dir)Bl Tr Gr). }
exists hp,parts,records,zones;split.
+refine(Ypj s t hp hp directory parts parts records zones Dir M Dom Byte Top
(N.le_refl _)(or_introl eq_refl)ltac:(rewrite Gl;reflexivity)_).
intros b len Piece a[Lo End];pose proof(YuU s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);apply Keep;lia.
+split.
*destruct Snap as(os&fs&B&T&G&OldSep).
destruct(YpQ s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
*split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold Yo in H;rewrite Top in H;injection H as<-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r&Name&Width&Start&Ready&Apart&Scratch&Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(YfF s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte _).
intros b len a Seg[Lo End];pose proof(YtL s hp r Ready b len Seg);apply Keep;lia.
Qed.
End Q6w.

Module Q66.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y8T st ->
caller_path mark YCR alloc Y8T st ->
reached QG.entry_call start YtC pub ->Ya pub(strlit "ntx")count ->
w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->
FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->Yj st bo 24=Word txs ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
YGq st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YaZ st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->
YaZ alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor/\
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\
forall extra,Ycx bs pl rows n bo arr tx log buf extra st ->Ycx bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change Y8T with(Seq(YYN false)(Seq(YYN true)Yte))in Path.
destruct(YejH _ _ _ _ _ _ Path eq_refl)as(mid&First&Rest).
destruct(YejH _ _ _ _ _ _ Rest eq_refl)as(v&Second&Tail).
assert(Root:reached QG.entry_call start(YYN false)st)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YejP false start st pub count M Pub Count Root)as(j&Index&J).
destruct(proj2(YeUO start st M B At))as(bytes&len&Enc).
assert(L:w2n(Yoc txs(n2w j))=w2n txs+j*16)
by(rewrite(proj1(Yzs txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(H:w2n(Yoc txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))
by(rewrite(proj2(Yzs txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>Yoc txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(YcjA st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv&Dv&Bv&Keep).
assert(AtV:reached QG.entry_call start Yte v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(Yn _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(Y6A _ _ _ _ _ Tail chain_id_prefix_read_only(proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)
Group C Gap Bs Tx Floor(eq_trans(f_equal snd Data)Gv)
ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)
ltac:(rewrite(Qbh.reached_byte_order _ _ _ _ AtA),<-(Qbh.reached_byte_order _ _ _ _ AtV);exact Bv)
Frame)as(Ga&Ca&_&Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Q66.

Module Q67.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Local Abbreviation body:=(Yde false).
Local Abbreviation mark:=(Yfe "sender").
Local Abbreviation encoder:=(Yh guestFn_encode_transaction).
Definition YejX:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)YejX=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "encode_transaction")=
Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start body m ->
lower<=clock m ->caller_path mark YCR alloc body m ->
exists st,caller_path mark YCR alloc Y8T st/\
reached QG.entry_call start Y8T st/\
mapped st/\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\
forall hp,Yo m hp ->
(forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\
forall bs pl rows n bo arr tx log buf cell directory floor,
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->
YaZ st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor/\
forall extra,Ycx bs pl rows n bo arr tx log buf extra m ->Ycx bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq YbDp YbDq)in Path.
destruct(YejH _ _ _ _ _ _ Path eq_refl)as(enc&Index&Tail).
change YbDq with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction")
[Var Local(strlit "tx")]Y8T)in Tail.
destruct(YO7 mark YCR alloc enc(strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")]Y8T eq_refl Tail)as(pc&ls&rt&v&last&Enter&Run&Edge&Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(YQ _ _ _ _ Index Mm)as Me.
destruct Enter as(vs&Args&Look&Tick);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Me)encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key YejX ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(YbG key _(Ybx key 24)encoder(All key In)
(set_locals ls(dec_clock enc))last _(proj1 Me)Run).
apply(proj2(YejQ m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(YQ _ _ _ _ Run Me)|split;[apply Names;cbn[YejX List.In];tauto|]].

intros hp Hp.
destruct(YeaH start m lower M B U P At Cut)as(h&fp&sp&Ap&O).
pose proof(proj1 Ap)as H;unfold Yo in Hp;rewrite Hp in H;injection H as<-.
destruct(YejQ m enc Index)as(Mem&Gl).
assert(Ae:YaL enc hp fp sp).
{ destruct Ap as(A&Fp&Sp);unfold YaL;rewrite !Gl by discriminate;auto. }
destruct(Ycj5(set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top&Post&Ord&Grow&Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Index)as(Di&_&Bi&_).
pose proof Ord as(_&Limit&_&_&_&Al&_).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp(proj1 Post)
Al(conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)
ltac:(intros key In;apply Names;cbn[YejX List.In]in*;tauto))as(Gt&Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(YZA m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp(proj1 Post)
Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Q67.

Module Qb1L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qana QuS QdE QcB QanR Qans Qcd.
Theorem YejY input ctxt s0 k b sys lower ws bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
w2n YG<=w2n ws/\ w2n ws+8<=w2n bs/\
exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\
w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(Yduy input ctxt s0 k sys lower D Sys Cut U P)
as(first&hp&owner&lo&hi&base&row&Site&_&_&Layout&Order).
pose proof(YfG start b first(evaluate_decls_functions _ guestAst s0 D)B Site)as<-.
destruct Layout as(_&_&Front&Earlier&_&W&Registered&G&_).
rewrite Ws in W;injection W as<-. rewrite Bs in G;injection G as<-.
destruct Registered as(_&_&_&Scratch&_).
split;[lia|split;[exact(proj1 Order)|]].
destruct(Yduv input ctxt s0 k sys lower D Sys Cut U P)
as(b0&hp0&ws0&bs0&bo&item&Site0&Path&H&Limit&Bs0&Older&Work&Cache&Rest).
destruct Work as(_&_&_&nib&Nib&_).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End Qb1L.

Module Qb1M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfg QaX3 QaO4 Qhf Qbk Qa9 Qf2 Qaa QJ Qaf Qao Qax QaT QG Qfz QaP QcD Qag QT QN QU QcX Qbl Qp4 QY QcS Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QaYz.
Import SourceSemantics.
Import QaX2 Qdm QcE Qan Qad Qae QeU Qgz QgJ QaX4 Qaj Qha QZ Qaf9 QaV3 QaV4.
Theorem YejZ input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxJ h ->
exists hdr si pl arr n,
Yo h hdr/\w2n hdr<=w2n Yz/\Ycz h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoA h arr hdr n/\QaV3.YcjP h arr n pl/\
w2n si+96<=w2n pl/\w2n pl+136<=w2n hdr/\YxG start hdr(pl+n2w 32)%w/\w2n YG<=w2n si/\YxG start hdr si/\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(YcTC input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycpq input ctxt s0 k st D Reach)
as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) & (Size&arr&n&Arr&Num&Bound&Order&Fits& [Raw Ranges]) &Witness).
unfold Yo in H;rewrite H in Hp;injection Hp as<-.
destruct(header_binding_scan_data st h pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(Pos&Mem&Gl&Dom&Byte&Loc).
exists hdr,si,pl,arr,n;split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yp6 st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|split].
+apply(Ycq0 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+split;[unfold QaV3.YcjP;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
*right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
*split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia|exact Order]].
Qed.
End Qb1M.

Module Qb1N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc Qhe Qhg QgW Qgo Qai QQ7 Qg5 QaSZ QaSV QaSc QaX6 QaX7 QaX8 QaXA QaXB QfX Qe6 QaV QPa QaN Qgz QeU QaYm QaYn QaYp QaYi QhQ QaYx QaYy QaV3 QfS.
Theorem Yeja input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf0 en ->Yo en hdr ->w2n hdr<=w2n Yz ->Ycz en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxG start hdr arr) ->w2n arr+16*n<=w2n hdr ->
YoA en arr hdr n ->YcjP en arr n pl ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
YcjP fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr&len&P&L&R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yq;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=Yqj arr j)by(unfold Yqj,slot;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor&O).
assert(Ord:YxG start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(YcyI input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V(conj P(eq_ind_r(fun a=>memory en a=Word len)L Len))ltac:(lia)ltac:(lia)Ord Prior Saved Run Time)as(P2&L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qb1N.

Module Qb1O.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QaL4 QaHX QaHA QaJ8 QaLM QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLN QaH0 QaGe Qis Qa01 QaGz QG6 Qtw QaLO QaH3 QaH2 QaH1 Qa39 QaFB Qk2 Qgq Qmg Qo9 QaUd QaHb QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHg QaHf Qah Qa3 Qa0 QaUe QaUf QaHx QFN QaLL QaIv QaII QaHv QbK QaS.
Local Opaque guestAst evaluate_decls.
Import QaUg QaHe QaHd QaHc QaUj Qcb Qan Qav QaUo Qjb Qah QaB QaVA QaV4 QaVB QaVC Qbk QdE QaHE QaVg QaVk QaVj QaW2 QaW3 QaW4 QfC Qa9 QaNG QaVd QaX1 QaVb QaWz QaWM Qo4 QaWL QaWv QaX2 QaYj QaV3 Qaf9 QaYz Qfg.
Theorem Yejb input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem u ->
exists si pl bs,Ya u(strlit "si")si/\memory u si=Word pl/\Ya u(strlit "pl")pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\YaJ(w2n bs)(globals u) /\YKw u pl bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd3 Yem=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjr HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YcmC input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YcmE b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Ysp v(w2n fin)Yc8 Yc7 out)by(unfold Ysp;change(Ysp b(w2n fin)Yc8 Yc7 out);unfold Ysp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmG v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycms h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
destruct(Ycmt db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycxp z u _ Mz Fz Rz)as(bs&Block&Before).
destruct(Ycmu z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmv last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(Ycpq input ctxt s0 k u D Path)as(_&_&_&_&_&_&_&_&_&_&_&_&_&lo' &ws' &other&_&H&A&_).
rewrite Block in H;injection H as<-;exact A.
- apply(YYt b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl&rows&cnt&P&C&B&G&Top& [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import Qfg Qaa Qfz QaY QaYz Qaf9.
Theorem Yejc input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxJ h ->Ya h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YaJ(w2n bs)(globals h) /\YKw h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&At&Path).
destruct(Yejb input ctxt s0 k st D At)as(i&payload&bs&Si&O&P&B&Fl&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data st h payload arr n(YP _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_&Mem&G&_&_&Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as<-;rewrite Mem,O in Obj;injection Obj as<-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(YYt st h payload bs bs Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qb1O.

Module Qb1P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc Qhe Qhg QgW Qgo Qai QQ7 Qg5 QaSZ QaSV QaSc QaX6 QaX7 QaX8 QaXA QaXB QfX Qe6 QaV QPa QaN Qgz QeU QaYm QaYn QaYp QaYi QhQ QaYx QaYy QaV3 QfS Qcq.
Import extra.
Import Qb1M Qb1N QaV3.
Local Lemma Yejd {F}(s:state 64 F)f body params sh pc rt p:
code s=Yi ->FLOOKUP Yi f=Some([(strlit "si",One)],(body,sh)) ->
lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->
Ya(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate]. Qed.
Import Qb1O Qfg Qah.
Theorem Yeje input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start YxJ h ->
QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]Yf0 bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(Yf0,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory fin si=Word pl/\YaJ(w2n hdr)(globals fin) /\YKw fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(At:reached QG.entry_call start Yf0 en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YejZ input ctxt s0 k h D To)
as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values&Rows&Gap&Fit&PlOrder&Front&SiOrder&After).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs&Args&Lookup&_);rewrite A in Args;injection Args as<-.
assert(Param:Ya en(strlit "si")si)by(exact(Yejd h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(Yejc input ctxt s0 k h si pl D To Si Obj)as(bs&Block&Bfloor&FitB&row&cnt&Arow&Lcnt&Small&_&Ext&_).
rewrite Arr in Arow;injection Arow as<-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yap _ _(proj1 Qfg.block_pointer_after_init)(Yf0,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(YcyI input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- split;[eapply YcqO;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply Yq;pose proof(w2n_lt hdr);lia).
destruct(YcyI input ctxt s0 k _ fin hdr si pl arr n ret lower(pl+n2w 32)%w arr(n2w n)D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Arr(eq_ind_r(fun a=>memory h a=Word(n2w n))Count Off))ltac:(lia)ltac:(lia)PlOrder Prior Saved Run Time)as(P&L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(Yeja input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values Rows Prior Saved Run Time).
Qed.
End Qb1P.

Module Qb1Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc Qhe Qhg QgW Qgo Qai QQ7 Qg5 QaSZ QaSV QaSc QaX6 QaX7 QaX8 QaXA QaXB QfX Qe6 QaV QPa QaN Qgz QeU QaYm QaYn QaYp QaYi QhQ QaYx QaYy QaV3 QfS Qcq.
Import extra.
Import Qb1M Qb1N QaV3 Qb1P Qge QaXV QaY Qbx.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]Y9y YxJ YpT.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qfg Qah.
Theorem Yejf input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start YpT site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory site si=Word pl/\YaJ(w2n hdr)(globals site) /\YKw site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeF _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h&To&q&b& [= <-] &Bind&q2&u& [= <-] &Sk&_& <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as<-.
destruct(Yl4[seq_second]Y9y _ _ _ _ _ YpT h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)
as(pc&ls&rt&rv&fin&Act&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
destruct Act as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(Yeje input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si&pl&hdr&Block&Si&En&Front&Gap&Obj&Cap&Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
Qed.
End Qb1Q.

Module Qb1R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qa9 Qnd Qaa ProtectedGlobal Qan Qge QaXV Qg3 QcE Qai Qyu QaM QaXb.
Import Qaj Qau Qb1Q QaV3 Qfg Qah.
Theorem Yejg input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Ys7 t ->
Y8 t/\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaJ(w2n hdr)(globals t) /\YKw t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(YeF _ _ _ _ _ _(proj1 allocated_hash_route)(proj1 M)Root)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached YpT s Ys7 t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Yejf input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ To);lia)At)
as(si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Ptr&Low&Cap) &Rows).
destruct(Ycs1 start s lower M Base Prior Saved At ltac:(pose proof(YaE _ _ _ _ To);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(Ycs0 start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(Yl6 _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yl4[seq_second;binding_tail;seq_second;seq_second]Ycrw _ _ _ _ _ Ys7 s b U(proj1 Ms)Al)
as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAw _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YQ _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb4 b Yc8 Yc7 YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa3.Ybx(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa3.Ybx(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycrt b u(loc "hdr")(loc "bh")next fp sp Yc8 Yc7 YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycrw Ycrv Ys7)by(exact(proj2(proj2 U))).
pose proof(YQ _ _ _ _ Hash Mb)as Mu.
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yy t=Yy u)by(rewrite<-Mg;exact(Yf5 _ Ycrn _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold YaL;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)YpT _ _ _(proj1 Ms)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
apply(YYt s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1R.

Module Qb1S.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import QaYz Qaf Qaf9 QaYk QhQ QaX2 Qfz Qfg Qb1Q Qge QaXV Qf2.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->
reached QG.entry_call start goal t ->Ya t(strlit "si")si ->
exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeF _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (Yl6 _ _ _ _ _ _ _ U Frame(YP _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem Yejh input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ym4 s ->Ya s(strlit "si")si ->YhA start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(Ycps input ctxt s0 k st D Reach)
as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(Ycxq input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
End Qb1S.

Module Qb1T.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qfg Qah.
Theorem Yeji input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
reached QG.entry_call start Ym4 s ->
Y8 s/\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\Ya s(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory s si=Word pl/\YaJ(w2n hdr)(globals s) /\YKw s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached Ys7 b Ym4 s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(Yejg input ctxt s0 k b lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ To);lia)V)
as((hp&fp&sp&Ptr&Order) &si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Hp&Low&High) &Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(Yl6 _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl4[seq_second;seq_second;seq_second] (Ykz "validate_header")_ _ _ _ _ Ym4 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:Ycrg entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycro entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YQ _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ykz "validate_header")Ycrs Ym4)by(exact(proj2 U)).
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yy s=Yy mid)by(rewrite<-Mg;exact(Yf5 no_reads Yg5 _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold YaL;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Ys7 _ _ _(proj1 Mb)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
apply(YYt b s pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
End Qb1T.

Module Qd0.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import QaYz Qaf Qaf9 QaYk QhQ QaX2 Qfz Qfg Qb1Q Qge QaXV Qf2 Qb1S Qcd QdE Qh8 QcB.
Definition Ybc {F}(start:state 64 F)(pl:word 64):=forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl.
Theorem Yejj input ctxt s0 k s si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ym4 s ->Ya s(strlit "si")si ->w2n si+96<=w2n pl ->Ybc start pl.
Proof.
intros D start Root S Gap.
pose proof(Yejh input ctxt s0 k s si D Root S)as Digit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _(proj1(proj2 count_validation_path))C Root)as(v&V&_).
destruct(YeF _ _ _ _ _ _(proj1 allocated_hash_route)C V)as(a&A&_).
destruct(YeF _ _ _ _ _ _ header_hash_binding_route C A)as(h&H&_).
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&At&_).
destruct(Y5l input ctxt s0 k st D At)as(hp&ws&bs&item&_&_&_&_&_& (_&_& (digits&Hp&_) &_) &_&Order).
intros nib N;pose proof(Order nib digits N Hp);specialize(Digit digits Hp);lia.
Qed.
End Qd0.

Module Qb1U.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import QaYk QhQ QaX2 Qfz Qb1Q Qge Qf2 Qaf Qdb Qb1S Qb1T Qht QaZ2 QaXw Qg4 Qjp Qau QaXV QdJ Qd0 Qfg Qah.
Theorem Yejk input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock out ->
reached QG.entry_call start Yoo out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory out si=Word pl/\YaJ(w2n hdr)(globals out) /\YKw out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&q&t& [= <-] &Edge&_& <-).
assert(Next:reached Ym4 s Yoo t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(Yeji input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ Next);lia)Visit)
as((hp&fp&sp&P&O) &si&pl&hdr&Block&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &Rows).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YcyR start s Ym4 M(Yae _ _ _ D) (YGx _ _ D)eq_refl Visit)as(ws&HpW&W).
pose proof(Yejh input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsj start s M(Yae _ _ _ D)Visit)as Sc.
assert(Normal:evaluate(YJK,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(YbC _ _ _ _ _ Normal Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxh,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxh en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Normal)]]. }
pose proof(Ycug start en ws M At W)as Writes.
destruct(Ycsf en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
exists si,pl,hdr;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Ym4 _ _ _(proj1 Ms)eq_refl Next));exact Block|].
split;[exact(Yejj input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];apply(YYt s _ pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1U.

Module Qb1V.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qav Qdo QnF Qgh QcX QaZ1 QaZ3 Qfx Qaz Qb1U QaV3 Qd0 Qfg Qah.
Theorem Yejl input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Yy6 t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaJ(w2n hdr)(globals t) /\YKw t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(s&Site&Path).
pose proof(YdO _ _ _ _ _ Path)as At.
destruct(Yejk input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ At);lia)Site)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuk start s lower M(Yae _ _ _ D)Prior Saved Site ltac:(pose proof(YaE _ _ _ _ At);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YfH _ _ _ _ _(Ytx _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2j)Yoo s Yy6 t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2j(Ykz "execute_block")Yaul Yy6)by(exact(proj2(proj2 U))).
rewrite(Yl6 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycr0 s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Yoo _ _ _(proj1 Ms)eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+rewrite<-(f_equal snd Mg:globals last=globals t);refine(YpB _(YsE _)_(YbJD _) (before_mark(Ykz "execute_block")Yoo)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
+apply(YYt s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1V.

Module Qb1W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qck Qax Qb0 QaXD QcP Qc5 QaB QLU QmY QaS QaM QaXG QgR Qb1V QaV3 QaY Qai Qan Qaj Qau Qaa QaV Qa9.
Import SourceSemantics.
Local Lemma timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start YiK en ->
exists u,reached QG.entry_call start Yn5 u/\
clock en<=clock u/\globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Yf8 Ycr1 Ymj Ycr2 Decl Parents QG.entry_call start en YiK
(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT Ycr3(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycr4 p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[apply(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiK,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.

Import Qd0 Qfg Qah.
Theorem Yejm input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock en ->
reached QG.entry_call start YiK en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory en si=Word pl/\YaJ(w2n hdr)(globals en) /\YKw en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(timed_execute_caller start en M Root)as(c&Call&Time&G&Mem&_&S).
destruct(YeF _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(Yejl input ctxt s0 k c lower D Prior Saved ltac:(lia)Z)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj&Cap&Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
apply(YYt c en pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qb1W.

Module Qb1X.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qbf Qb1W QaXH QaG QgY QaX3 Qd0 Qfg Qah.
Theorem Yejn input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock out ->
reached QG.entry_call start Yas out ->
exists pl hdr arr n,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\w2n YG<=w2n pl/\Ya out(strlit "pl")pl/\Ya out(strlit "ntx")(n2w n) /\memory out(pl+n2w 32)%w=Word arr/\memory out(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\YaJ(w2n hdr)(globals out) /\YKw out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeF _ _ _ _ _ _(proj1 count_read_path)C Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached YiK en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(Yejm input ctxt s0 k en lower D Prior Saved ltac:(pose proof(YaE _ _ _ _ Path);lia)Entry)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj&Cap&Rows).
pose proof Rows as(_&arr&n&A&Count&Bound&More).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg0 _ _ _ V)as(w& ->);destruct(YKK en(strlit "si")0 w V)as(p&P&W);unfold Ya in P;rewrite Si in P;injection P as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yg0 _ _ _ V)as(w& ->);destruct(YKK _(strlit "pl")40 w V)as(p&P&W);unfold Ya in P;cbn[locals set_var set_locals]in P;rewrite FLOOKUP_UPDATE in P;injection P as<-;change(memory en(pl+n2w 40)%w=Word w)in W;rewrite Count in W;injection W as<- end.
exists pl,hdr,arr,n;split;[exact Block|].
split;[exact Nibble|].
split;[lia|].
split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|exact(conj A(conj Count(conj Bound(conj Cap Rows))))]].
Qed.
End Qb1X.

Module Qb1Y.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qbf Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qcz Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM.
Definition Yejo:=YNH[binding_tail;seq_second]Ycqr.
Example cleared_output_route:unique_route[seq_second;seq_second]Yejo Yas Yr4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qd0 Qfg Qah.
Theorem Yejp input ctxt s0 k last lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->
reached QG.entry_call start Yr4 last ->
exists pl hdr bo n,FLOOKUP(globals last)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\w2n YG<=w2n pl/\Ya last(strlit "pl")pl/\Ya last(strlit "ntx")(n2w n) /\memory last(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaJ(w2n bo+88)(globals last) /\YKw last pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeF _ _ _ _ _ _ cleared_output_route(proj1 M)Root)as(s&Begin&q&a& [= <-] &Ea&q2&b& [= <-] &Eb&_& <-).
assert(Path:reached Yas s Yr4 b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Ea]|exact Eb]).
assert(Time:lower<=clock s)by(pose proof(YaE _ _ _ _ Path);lia).
destruct(Yejn input ctxt s0 k s lower D Prior Saved Time Begin)as(pl&hdr&arr&n&Block&Nibble&PlLow&Pl&Ntx&Arr&Count&Bound& (old&Ptr&Low&High) &Rows).
assert(A:Y8 s).
{ refine(YkR YhT start s Yas lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M(Yae _ _ _ D)Prior Saved eq_refl Begin Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(bo&fp&sp&P&O);rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(Ytp,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(YpW,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Space).
pose proof(YQ _ _ _ _ Alloc Ms)as Ma.
assert(G:globals b=globals a)by(exact(Ycqq a b bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Clear)).
destruct(Ycyd s a b hdr bo fp sp Ms P O Low Alloc Clear)as(Pl' &_&Keep).
assert(Loc:locals b=locals a)by(destruct(YbC _ _ _ _ _ Clear Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Yas _ _ _(proj1 Ms)eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite Pl';exact Pl|split;[unfold Ya;rewrite Loc,(Yauj _ _ _ _ _ Alloc);exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite G;exact Bo|split;[exact Low|split]]].
+exists(Yab bo(n2w 88));rewrite G;exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa)))).
+apply(YYt s b pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1Y.

Module Qb1Z.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qcz Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM Qhk QaXx QaO Qgt QaK Qdd Qbf.
Definition Yejq:=spine_route(Ykz "bal_init")Yr4.
Example reflected_builder_route:unique_route Yejq(Ykz "bal_init")Yr4 Ywl.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition Yejr ds p:=forall F(s t:state 64 F)bo frame,
unique_route ds(Ykz "bal_init")p Ywl ->
follows_route ds p s Ywl t ->
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YaJ(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).

Local Lemma Yejs ds q off value:q<>Store(Yfn(strlit "bo")off)value ->off<88 ->Yejr ds q ->
Yejr(seq_second::ds)(Seq(Store(Yfn(strlit "bo")off)value)q).
Proof.
intros Diff Small IH F s t bo frame U(b&a& [= <-] &E&Path)M Bo Floor Below Held.
assert(W:evaluate(Store(Yfn(strlit "bo")off)value,s)=(None,a))by(inversion E;subst;try contradiction;assumption).
destruct(Ybj _ _ _ _ W)as(_&G).
apply(IH F a t bo frame(proj2 U)Path(YQ _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below).
apply(YbBp frame bo(memory s)(memory a));[|exact Below|exact Held].
intros addr H;apply(YrW s a(Yfn(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(Ydx _ _ _ _ Bo));[rewrite Yq;destruct Floor as(h&_&Hi&_);pose proof(w2n_lt h);lia|exact W|lia].
Qed.
Local Lemma Yejt ds q key sh args k:Yejr ds q ->
Yejr(binding_tail::ds)(DecCall key sh(YN8 k)args q).
Proof.
intros IH F s t bo frame U(b&a& [= <-] &E&Path)M Bo Floor Below Held.
destruct(Yl4 ds(Ykz "bal_init")_ _ _ _ _ Ywl _ _ U(proj1 M)E)as(pc&ls&rt&rv&mid&Call&Run& ->).
destruct(Ycuo k _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor ltac:(intros x H;specialize(Below x H);lia)Held Run)as(Floor' &Held').
pose proof(Ycuq k _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
eapply IH;[exact(proj2 U)|exact Path|exact(YQ _ _ _ _ Run M)|exact(eq_trans B Bo)|exact Floor'|exact Below|exact Held'].
Qed.
Theorem Yeju:Yejr Yejq Yr4.
Proof.
assert(Stop:Yejr[]Ywl)by(intros F s t bo frame _(_& <-)_ B G _ H;auto).
repeat first[exact Stop|apply Yejs;[discriminate|vm_compute;reflexivity|]|apply(Yejt _ _ _ _ _ BlockAllocate)|apply(Yejt _ _ _ _ _ BlockList)].
Qed.
End Qb1Z.

Module QCA.
Import Qan Qbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qdi Qbx QaXE QLU Qcn QaO QaS QZ Qwl Qae QbV QdR QcX QaB QgU QaXG QaXH Qch Qea Qbr QgR QaXS QaXI QaIv Qa0 QcS QaN Qe6 Qag QcD QaY Qa7 QU Qc5 Qa3 Qa1 Q7I QaXU Qcb QaXT Qhq QbJ Qab QbK.
Import extra.
Import Qah Qa9 Qnd Qaa ProtectedGlobal Qg3 QcE.
Import Qai Qaj Qb1R QaV3.
Import SourceSemantics.
Import Qb1W QaXH QaG QgY QaX3 Qb1X QLU Qcz Qai Qyu Qkh Qph QjW QaXF QaZ6 Qau QhM Qhk QaXx QaO Qgt QaK Qdd Qbf Qb1Y Qb1Z QbC QOG Qb5 Qfr Qgx Qd0 Qfg Qah.
Theorem Yejv input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Ywl t ->
exists pl hdr bo n,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\w2n YG<=w2n pl/\Ya t(strlit "pl")pl/\Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaJ(w2n bo+88)(globals t) /\YKw t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof reflected_builder_route as U.
destruct(YeF _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Yejp input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia)Visit)as(pl&hdr&bo&n&Block&Nibble&PlLow&Pl&Ntx&Count&Bound&Bo&Low&Cap&Rows).
destruct(Yeju _ s t bo(Ycup(w2n hdr)(memory s))U Path Ms Bo Cap ltac:(intros a Size;change(w2n a+8<=w2n hdr)in Size;lia)ltac:(intros addr H;reflexivity))as(Bt&Fl&Keep).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Yr4 _ _ _(proj1 Ms)eq_refl(YdO _ _ _ _ _ Path)));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite(Yl6 _ _ _ _(strlit "pl")_ _ U eq_refl(proj1 Ms)Path);exact Pl|split].
- unfold Ya;rewrite(Yl6 _ _ _ _(strlit "ntx")_ _ U eq_refl(proj1 Ms)Path);exact Ntx.
- change(forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)in Keep.
split;[rewrite Keep;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia]|split;[exact Bound|split;[exact Bt|split;[exact Low|split;[exact Fl|]]]]].
apply(YYt s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
Example first_beacon_builder_route:unique_route[seq_second;seq_second]YIh Ywl YaV.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yqe input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start YaV site ->
exists pl hdr(bo:word 64)n,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\w2n YG<=w2n pl/\Ya site(strlit "pl")pl/\Ya site(strlit "ntx")(n2w n) /\memory site(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n hdr+88<=dimword 64/\YKw site pl hdr/\YTc site(w2n bo+88).
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeF _ _ _ _ _ _ first_beacon_builder_route(proj1 M)Root)as(s&Visit&q&b& [= <-] &E&q2&u& [= <-] &Sk&_& <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Path:reached Ywl s YaV b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(YaE _ _ _ _ Path);lia).
destruct(Yejv input ctxt s0 k s lower D Prior Saved Time Visit)as(pl&hdr&bo&n&Block&Nibble&PlLow&Pl&Ntx&Count&Bound&Bo&Low&Cap&Rows).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycv7 start s lower M(Yae _ _ _ D)Prior Saved Visit Time)as A.
assert(Run:evaluate(YO0,s)=(None,b))by(inversion E;subst;assumption).
destruct(Ycyg s b(w2n bo+88)Ms A Cap Run)as(Builder&lo&End&Pl' &_&Keep).
assert(Loc:locals b=locals s)by(destruct(YbC _ _ _ _ _ Run Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yak _ _(proj1 Qfg.block_pointer_after_init)Ywl _ _ _(proj1 Ms)eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite Loc;exact Pl|split;[unfold Ya;rewrite Loc;exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite(proj2(Yak _ _(proj1 block_output_name_checked)Ywl _ _ _(proj1 Ms)eq_refl Path));exact Bo|]].
split;[exact Low|split;[destruct Cap as(hp&_&Floor&_);pose proof(w2n_lt hp);lia|split;[|exact Builder]]].
apply(YYt s b pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End QCA.

Module Qb1a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I QaXx Qgt Qg3 Qhk QmK QaY6 Qab QaG QY Qhc QbV Qb5 Qd6 QhO QaQ Qak Qae Qad Qbo Qbf QhS QmY QDh QIU QSL QyP Qf0 QaK QaO.
Definition Yejw {F}(s t:state 64 F)key(bo:word 64)limit:=
(forall j w,key<>j ->Ya s j w ->Ya t j w) /\
(forall a,w2n bo+88<=w2n a ->w2n a+8<=limit ->memory t a=memory s a).

Lemma Yejx {F} k key args pc ls sh(s fin t:state 64 F)
value bo limit fields off:
let st:=set_var key(ValWord value)(set_locals(locals s)fin)in
mapped s ->Yn9 s bo limit fields ->off+8<=88 ->
QJ.entry_call s(YN8 k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) ->
evaluate(Store(Yfn(strlit "bo")off)(Var Local key),st)=(None,t) ->
Yejw s t key bo limit.
Proof.
intros st M L Small Entry Run Store.
destruct L as(Bo&Fit&Floor&Fields).
destruct(Ycuo k s fin args pc ls sh(ValWord value)limit
(Ycup limit(memory s))M Entry Floor ltac:(auto)ltac:(intros a W;reflexivity)Run)as(_&Earlier).
assert(G:FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals fin)(strlit "bo")=Some(ValWord bo)).
rewrite(Ycuq k _ _ _ _ _ _ _(proj1 M)Entry Run)by auto;exact Bo. }
destruct(YbH st t _(Var Local key)_ value(Ydx _ _ _ _ G)
ltac:(apply YaS)Store)as(_&_&Other).
split.
- intros j w Ne H;unfold Ya;rewrite(proj1(Ybj _ _ _ _ Store)).
apply(Yat _ _ _ _ _ Ne);exact H.
- intros a Above Before;rewrite Other;[apply Earlier;exact Before|].
intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qb1a.

Module Qb1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I QaXx Qgt Qg3 Qhk QmK QaY6 Qab QaG QY Qhc QbV Qb5 Qd6 QhO QaQ Qak Qae Qad Qbo Qbf QhS QmY QDh QIU Qb1a.
Lemma Yejy {F} key args off q(s sys:state 64 F)bo limit fields(size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(YcxM key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->Yn9 s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes/\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t/\reached q t sysbody sys/\size bytes/\limit<=w2n base/\
Yn9 t bo(w2n base+w2n bytes)((off,base)::fields) /\ Yejw s t key bo limit.
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(YcxL BlockAllocate key args(YcxM key off q)s sys M eq_refl Path)
as(pc&ls&sh&value&fin&Ent&Run&At&Rest).
pose proof(YcxI BlockAllocate s fin args pc ls sh(ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>Yejx BlockAllocate key args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct Ent as(vs&Args&Look&_);destruct(Desc vs Args)as(bytes&Size& ->).
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(YN8 BlockAllocate)with(strlit "alloc")in Look;
rewrite Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdT en fin bytes(ValWord value)(proj1 M)eq_refl Run)
as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
destruct L as(_&Base& (p&Ptr&L&Max) &_);change(Yo s value)in H;
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
specialize(Grow Max).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:Yn9 st bo(w2n value+w2n bytes)fields).
{ destruct Kept as(B&_&_&Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists(Yab value bytes);split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yab value bytes)));
rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(YcxF st sys(Store(Yfn(strlit "bo")off)(Var Local key))q ltac:(discriminate)eq_refl
(path_mapped _ _ _ _ M At)Rest)as(t&RunStore&More&Visit).
destruct(YcxJ st t bo _ fields off(Var Local key)value Ls ltac:(apply YaS)ltac:(lia)Apart RunStore)
as((B&Fit&Floor&Old) &New).
specialize(Protect t RunStore).
exists t,value,bytes;split;[exact(Yn _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Size|split;[exact L|]]]].
split;[|exact Protect].
split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v[Pair|In];[injection Pair as<- <-;exact(conj Bound New)|exact(Old j v In)].
Qed.
Lemma Yejz {F} key args off q(s sys:state 64 F)bo limit fields(size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(YcxM key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->Yn9 s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes/\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t/\reached q t sysbody sys/\size bytes/\limit<=w2n base/\
Yn9 t bo(w2n base+w2n bytes)((off,base)::fields).
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(Yejy key args off q s sys bo limit fields size M Bound Apart L Desc Path)
as(t&base&bytes&A&B&Sz&Low&Fields&_).
exists t,base,bytes;exact(conj A(conj B(conj Sz(conj Low Fields)))).
Qed.
Theorem Yek0 {F}(s sys:state 64 F)bo:
mapped s ->Yn9 s bo(w2n bo+88)[(64,n2w 0)] ->reached Yr4 s sysbody sys ->
exists pub t rcs req count,reached Yr4 s YtC pub/\reached YtC pub sysbody sys/\Ya pub(strlit "ntx")count/\
reached Yr4 s YcxQ t/\reached YcxQ t sysbody sys/\
w2n bo+88<=w2n rcs/\w2n rcs+w2n(YGs count)<=w2n req/\
Yn9 t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros M L Path.
destruct(YcxN BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)
ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub&_&A&Ar&La&_).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[Ycqd]=Some vs ->exists bytes,
(exists n,Ya pub(strlit "ntx")n/\bytes=YGs n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(Ycqg pub vs Args)as(n&Ntx& ->);exists(YGs n);eauto. }
destruct(Yejz(strlit "rcs")[Ycqd]32 _ pub sys bo _[(64,n2w 0)]_
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b&rcs&bytes&B&Br& (n&Ntx& ->) &Space&Lb).
pose proof(Yn _ _ _ _ _ _ A B)as AB.
destruct(YcxN BlockList(strlit "logs")_ 40 YcxO b sys bo _[(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c&_&C&Cr&Lc&_).
pose proof(Yn _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128/\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as<-;eauto. }
destruct(Yejz(strlit "reqs")req_args 56 YcxQ c sys bo _[(32,rcs);(64,n2w 0)]_
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t&req&bytes&T&Rest& -> &End&Fields).
exists pub,t,rcs,req,n;exact(conj A(conj Ar(conj Ntx(conj(Yn _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))))).
Qed.
End Qb1b.

Module Qb1c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeD Qge QaY Q7I QaXx Qgt Qg3 Qhk QmK QaY6 Qab QaG QY Qhc QbV Qb5 QaQ Qak Qae Qad Qbo Qbf QhS QmY QDh QIU Qb1b QagG QaZF QhO Qd6 QZ Qai QaM.
Theorem Yek1 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists pub t bo rcs req count,reached QG.entry_call start YtC pub/\Ya pub(strlit "ntx")count/\
reached QG.entry_call start YcxQ t/\reached YcxQ t sysbody sys/\
w2n bo+88<=w2n rcs/\w2n rcs+w2n count*16+16<=w2n req/\
Yn9 t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut U P.
destruct(YcvA input ctxt s0 k sys lower D Sys Cut U P)
as(s&hdr&bo&hp&fp&sp&At&Path&Bo&Low&Room&Ptr&Ord&Tab&Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(F0:Yn9 s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(Yek0 s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub&t&rcs&req&count&Pub&Later&Count&T&Rest&Space&End&Fields).
pose proof(Yn _ _ _ _ _ _ At Pub)as Root.
pose proof(YdV9 input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(YaE _ _ _ _ Later);lia)Count)as Size.
assert(Bytes:w2n(YGs count)=w2n count*16+16).
{ unfold YGs,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small by lia;lia. }
rewrite Bytes in End;assert(Bound:w2n rcs+w2n count*16+16<=w2n req)by lia;exists pub,t,bo,rcs,req,count.
exact(conj Root(conj Count(conj(Yn _ _ _ _ _ _ At T)(conj Rest(conj Space(conj Bound Fields)))))).
Qed.
End Qb1c.
