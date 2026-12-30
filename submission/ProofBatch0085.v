From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0021 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0023 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0058 ProofBatch0063 ProofBatch0067 ProofBatch0066 ProofBatch0081 ProofBatch0032 ProofBatch0026 ProofBatch0045 ProofBatch0039 ProofBatch0034 ProofBatch0001 ProofBatch0041 ProofBatch0005 ProofBatch0043 ProofBatch0040 ProofBatch0082 ProofBatch0010 ProofBatch0084 ProofBatch0009 ProofBatch0038 ProofBatch0073 ProofBatch0046 ProofBatch0074 ProofBatch0079 ProofBatch0044 ProofBatch0051 ProofBatch0083 ProofBatch0062 ProofBatch0077 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0080 ProofBatch0078 ProofBatch0061 ProofBatch0072 ProofBatch0070 ProofBatch0029 ProofBatch0053 ProofBatch0049 ProofBatch0052 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0065 ProofBatch0060 ProofBatch0069 ProofBatch0027 ProofBatch0068 ProofBatch0019 ProofBatch0075.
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
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
From Galette.cakeml.semantics Require ast.
Module QbEW.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo Qag ProtectedGlobal QbX Qad.
Import Qdv Qak QeU QjV Qkz QkM QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki QbD Qlv Qbn Qah Qka QkX QiX.
Import QdE QQR QSA QmH QdV QVr QVA QSJ QVI QSC QAF Qi1 Qjo QpS QPz Qqe QBq Qad6 QGE Qgk QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 QbG QaG Qcc QnZ QBs QbY Qbl QbZ QNk QBe Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby.
Import Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF QoF Qdv Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn QkM Qqe QaU QeU QjV QaF.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qjn Qeq Qbe Qbu QbD6 QbCx QbAN QyR Qhv Qnq SiteTracker Qbn QJb Qj2 Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QbK QeF QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QbK QQ1 Qj4 Qpa Qac Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO QoS Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5.
Open Scope N_scope.
Import QbER Qqv Q8y QbEP QXS QbDX Qil QbES QaJ Qm9 Qbl QbS QaM Qzt.
Import QbZ FrameIterationWork Qbk Qpy Qje QaC Qf1.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbET QEe QRl QbES Qil.
Import Qam QU QJ QT QN QaC QQ Qac QCS QXX QyC Qdr Qbk QaJ FrameIterationWork Qf1 QzX Qaa QdL QbZ.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qbt QdL Qi7 QaP Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qe0 Qa6 QhI Qe3 Qlv QkX QiX.
Import QQR QSA.
Import QVr QVA QVI Qi1 Qjo QpS.
Import QbAD QBF QGX Qnz Qzq Qrg Qw4 QnZ QBs.
Import QNk QBe Qkf Qd5 QJg QLg QkD QcM Qav QOX QNR QxX QtV Qkx QqJ QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QjN Qbx Qai.
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qbb QdI Qi6 QaH Qos QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 QV5 QIT QPz QJw Qxb Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ Qaq Qkz QBq Qad6 QGE QDA QG1 QdH QdZ Qqn QkM Qqe QeU QjV.
Import Q5S Qkk QWw Qbd QaW QaA Qa9 QaI Qd6 QR8 QkJ QEM.
Import QbCw Q1L Qyw Qik Qd3 QwS QPS QbD7 QbCy QEL QCF Qo3 Qad QbI Qjn Qeq Qbe QbD6 QbCx QbAN QyR Qhv Qnq Qbn QJb Qqy Qfa Qye QC2 QlJ Qh7 QeF QEh QVc Qt2 QbDA Qe5 Qgx Qd2 Qvd QpL Qgk Qak QaZ QU QY QhO QcY Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qrl QaN Qbp Qcf QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qby QgQ Qaj QZ QiW QbD QnT QG QbG QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 Qkl Qbh Qbg QwR QCT QDI QdE QhF QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QQ1 Qj4 Qpa Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5 QbER Qqv Q8y QbEP QXS Qil QbES QbS QaM Qzt QbZ Qbk Qpy Qje QaC Qf1 QjI Qk7 Qbu QbU Qzh Qa8 QbV QaJ Qat QaE Qcg Q3g Qbl QiD Qce QcZ QcW QoT Qb5 QIe QVl QkF QYX QJE Qb0 QoS.
Import QzT Qh5 QFm FrameIterationWork Qes Qj2.
Import Qgv QxD QSD QAw QbDP Qgq QbDX QO6 QJ9 Qm9 Qba QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qaz Qnu QTR QCq QbK Qau Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker Qac.
Local Opaque Yh guestAst evaluate dispatcher.
Import QhO Qxd QBX Qmt QiO QeY QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import Qbt Qbk QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qam Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY QbZ QNk QJg QLg QkD Qcw Qai QcM Qbx QG Qaf Qav Qaj Qcg Qba Qct Qh4 QXM QDm.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx QN8 Qgw.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QbD Qkf QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ Qx5 QET QxW.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG Qag Qcc Qao QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QFm QkF FrameIterationWork QcW QAw.
Import QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt QdU Qdr Qfi QgQ QaO Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QJ QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qak QU Qap QdI Qi6 QaH QY Qa5 Qos QaY QaC QN QT QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV Qa8.
Import QHF QoF Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QcY Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QQ QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QZ Qab Qaa QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 QbDI Qrq QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV Qjz QbDO Qpi QDl Qd3 QyR QjI QaN QbU Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QbER Qqv Q8y QEe QcJ QaB QbG Qbf Qbg QR9 Qkx QqJ QwG Qa9a Qah Qbe QDf Ql3 Qcf QjF Qx7 Qbp.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qxd QBX Qmt QiO QeY Qbp QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo.
Import Qhy Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY.
Import QNk QJg QLg QkD Qcw Qai QcM Qbx Qav Qaj Qcg Qct Qh4 QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 QpS.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QKl QlM Qaqf QHE.
Import QFm QkF QcW QAw QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt Qdr Qfi QgQ Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qa5 Qos QaY QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 Qk5 QV5 QIT QpL QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw Q54 QbCv Q5K QbD8 Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QbD6 QbCx QbAN Qhv Qnq Qh5 Qqy Qfa QC2 QlJ QZ Qab QEh Qnj QVc Qt2 Qb0 QbDA Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QGi Qa61 Qcx Qe0 QbDI QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qpi QDl Qd3 Qx7 QyR QjI Qbe QaN Qcf Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf QbER Qqv Q8y QRl QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc.
Local Opaque Yh guestAst evaluate dispatcher.
 
Theorem call_step input ctxt s0 k lower bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall s,reached QG.entry_call start Yb7 s ->mapped s ->Yaya s) ->
(forall(h:state 64 HostMemory.HostMemory)ev rec tail l,reached QG.entry_call start(Yi guestFn_op_call)h ->forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_call))h(rjb h ev rec tail l bs tx msg fence first)site f args) ->
(forall(h:state 64 HostMemory.HostMemory)en ev,reached QG.entry_call start(Yi guestFn_op_call)h ->YF h ev ->reached(Yi guestFn_op_call)h(Yi guestFn_generic_call)en ->Yiw en ev) ->YfZ7(fun _ _=>True)start ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yi guestFn_frame_start)entry ->reached(Yi guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->Yed entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YwM en a) ->
(forall ev rec tail(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yi guestFn_frame_start)entry ->reached(Yi guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->YDC u bs tx msg fence first((ev,rec)::tail) ->YDC t' bs tx msg fence first((ev,rec)::tail)) ->forall(x y:state 64 HostMemory.HostMemory)j pc(b:word 8),reached QG.entry_call start Yb7 x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower+1<=clock y ->Yvp start x bs tx msg fence first ->source_work YI YU(dec_clock x)=Some j ->~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->w2n b=241 ->(forall ev,YF(dec_clock x)ev ->Yad(dec_clock x)ev) ->Yvp start y bs tx msg fence first.
Proof.
intros D start U P Layout Writers Fits Prot P1 P2 x y j pc b Loop On Step Time Live W NC Pc Fetch Op Placed.
assert(Op4:w2n b=241 \/w2n b=242 \/w2n b=244 \/w2n b=250)by(left;exact Op).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Cs0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeL x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(evaluate_clock _ _ _ _ Step)as Clk;change(clock y<=clock x-1)in Clk.
pose proof(YfYO start x bs tx msg fence first Live)as Rd.
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&Banks).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaM(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &Pk).
pose proof(CR ev rec tail Cs)as Cc.
assert(Geo:Yjo ev rec tail).
{ apply(Layout x Loop(path_mapped _ _ _ _ M Loop));exact(conj Ev(conj Cur(Yie(dec_clock x)x ev rec _ eq_refl Spill))). }
destruct(YmY(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yi3(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
assert(Bn:eval en Yaq=Some(ValWord(n2w(w2n b))))by(change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
pose proof(YkU YU(dec_clock x)(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Step W NC Pc)as SiteL.
destruct(YaL YI YA en)as(kk&W2).
pose proof(YiN _(dec_clock x)en u _(proj1 Men)SiteL Bn Call)as DL.
assert(Hop:Ya(YaZ en(n2w(w2n b)))(strlit "op")(n2w(w2n b))).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(Ymp start x Yb7(lower+1)M(Yae _ _ _ D)U P eq_refl Loop ltac:(lia))as Arena.
pose proof(Placed ev Ev)as Buf.
pose proof Xs as(_& (_&Tl&_) &_).
assert(Facts:forall h,Yl h=Yl(YaZ en(n2w(w2n b))) ->clock h<=clock(dec_clock x) ->mapped h/\YF h ev/\memory h=memory(dec_clock x) /\xinv ev rec tail l h/\Ycr h bs tx msg fence first((ev,rec)::tail) /\
Yad h ev/\Y8 h/\parked_packets h tail/\YfZ4 start h ev rec tail root stack).
{ intros h En Ch.
assert(Mem:memory h=memory(dec_clock x))by exact(f_equal(@memory 64 _)En).
assert(Gl:globals h=globals(dec_clock x))by exact(f_equal(@globals 64 _)En).
assert(Dom:memaddrs h=memaddrs(dec_clock x))by exact(f_equal(@memaddrs 64 _)En).
assert(Bh:be h=be(dec_clock x))by exact(f_equal(@be 64 _)En).
assert(MG:Yy h=Yy(dec_clock x))by(unfold Yy;rewrite Mem,Gl;reflexivity).
assert(Cdh:panSem.code h=panSem.code(dec_clock x))by exact(f_equal(@panSem.code 64 _)En).
split;[split;[rewrite Cdh;exact(proj1 Mx)|rewrite Dom;exact(proj2 Mx)]|].
split;[unfold YF in*;rewrite Gl;exact Ev|split;[exact Mem|split;[exact(Yhq(dec_clock x)h root stack ev rec tail l Nest MG Dom Xs)|]]].
split;[exact(Yku(dec_clock x)h _ _ _ _ _ _ Mem Gl Dom Bh Cc)|split;[exact(Yem(dec_clock x)h ev MG Buf)|]].
split;[unfold Y8,YaK in*;rewrite Gl;exact Arena|split;[exact(YfSz(dec_clock x)h root stack ev rec tail Nest Tl Mem Pk)|]].
exact(YfZ5 start(dec_clock x)h ev rec tail root stack MG Ch(conj L(conj Nest(conj Spill(conj Launch Banks))))). }
destruct(Yha en u _ kk(proj1 Men)Bn Call W2)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfZi YU(dec_clock x)(YaZ en(n2w(w2n b)))z(w2n b)rv Op4(proj1 Men)Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
assert(Fb:Yi(YaA(w2n b))=Yi guestFn_op_call)by(rewrite Op;reflexivity).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(YaE _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
pose proof(Ya6 _ _ _ _ _ _ _ _ AtH Step HRun)as Ty.
assert(SF:Yl y=Yl t)by(rewrite End;exact HEnd).
destruct(call_op input ctxt s0 k h t root stack ev rec tail l bs tx msg fence first value lower D RootG Mh Nest Geo(Writers h ev rec tail l RootG)Xh Chn Bfh Bah Pkh Xbh(fun en' R=>Fits h en' ev RootG Evh R)P1(P2 ev rec tail)
(Yae _ _ _ D)U P ltac:(lia)Prot HRun)as[Rj|Full].
+destruct Rj as(Xt&Ct&Ot).
assert(MGy:Yy y=Yy t)by(unfold Yy;rewrite(f_equal(@memory 64 _)SF:memory y=memory t),(f_equal(@globals 64 _)SF:globals y=globals t);reflexivity).
pose proof(Yhq t y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)SF)Xt)as Xy.
pose proof(Yku t y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)SF)(f_equal(@be 64 _)SF)Ct)as Cy.
assert(Oy:Yd1(dec_clock x)y ev rec)by(intros a A;rewrite(f_equal fst MGy:memory y=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
exact(YfYQ start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
+exact(YfZI start t y bs tx msg fence first SF ltac:(lia)Full).
- destruct(YfZj YU(dec_clock x)(YaZ en(n2w(w2n b)))z(w2n b)exn Op4(proj1 Men)Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
assert(Fb:Yi(YaA(w2n b))=Yi guestFn_op_call)by(rewrite Op;reflexivity).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(YaE _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
destruct(YfZq start h t root stack ev rec tail l bs tx msg fence first exn Cs0 RootG Mh Nest(Writers h ev rec tail l RootG)Xh Chn Bfh Bah HRun)as(Xt&Ct&Ot).
lazymatch type of Handler with evaluate(_,?st)=_=>set(uu:=st)in*end.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Run Men).
assert(Mu:mapped uu)by exact Mz.
assert(MGu:Yy uu=Yy t).
{ exact(f_equal(@Yy _)HEnd). }
assert(Du:memaddrs uu=memaddrs t)by exact(f_equal(@memaddrs 64 _)HEnd).
assert(Bu:be uu=be t)by exact(f_equal(@be 64 _)HEnd).
pose proof(Yhq t uu root stack ev rec tail l Nest MGu Du Xt)as Xu.
pose proof(Yku t uu _ _ _ _ _ _(f_equal fst MGu)(f_equal snd MGu)Du Bu Ct)as Cu.
assert(Ou:Yd1(dec_clock x)uu ev rec)by(intros a A;rewrite(f_equal fst MGu:memory uu=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
assert(Er:FLOOKUP(locals uu)(strlit "err")=Some exn).
{ unfold uu;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(YfZL(dec_clock x)uu u root stack ev rec tail l bs tx msg fence first exn Mu Nest Xu Cu Ou Er Handler)as(Xo&Co&Oo).
assert(MGy:Yy y=Yy u)by exact(f_equal(@Yy _)End).
pose proof(Yhq u y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)End)Xo)as Xy.
pose proof(Yku u y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Co)as Cy.
assert(Oy:Yd1(dec_clock x)y ev rec)by(intros a A;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Oo a A)).
exact(YfYQ start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
Qed.
 
End QbEW.
Module QYH.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6.
Open Scope N_scope.
Import finite_map.
Import QN Qk7 QJ Qa4 Qbf.
Local Opaque evaluate source_work Yh Yi.
Import asm.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6 QN Qk7 QJ Qa4 Qbf QDf QjF Qaw Qac QcH QU QEr QOn Qe3 Qach QGz Qpa Qcf QjI Qah Qab Qap QnW QeF Qe0 Qei Qbn Qaa QdV Qfb QR9 Q8y Qam.
Local Opaque evaluate source_work Yh Yi.
Definition Yjk(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_create") |_=>false end.
Definition create_args:=match prefix_target Yjk[] (Yi guestFn_op_create)with Some(DecCall _ _ _ a _)=>a|_=>[]end.
Example YfZr:prefix_target Yjk[] (Yi guestFn_op_create)=Some(DecCall(strlit "started")One(strlit "generic_create")create_args after_started).
Proof. vm_compute;reflexivity. Qed.
Lemma YfZs:FLOOKUP Yh(strlit "generic_create")=Some((match guestFn_generic_create with Function f=>params f|_=>[]end),(Yi guestFn_generic_create,One)).
Proof. vm_compute;reflexivity. Qed.
 
End QYH.
Module QbEX.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6.
Open Scope N_scope.
Import finite_map.
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qos QaC QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF.
Import Qbt Qbk QdL Qi7 QaP Qjx Qeh QaK FrameIterationWork.
Import QkP Qc0 Qbo Qag QbX Qf5.
Import Qhy Qao Qa6 QhI Qe3 Qlv QkX QiX Qnz QlM QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QoF Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qjn QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QbDF QbDJ QbDL Q0E Qrk QbDK QGi Qa61 Qa2 Qe0 QbDI Qrq Q1L QJb Qj2 QaB.
Import Qyw QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr Qpa QbDM QeN QbDC QkJ.
Import Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO QqV Ql8 QaY QeY Qyj Qks Qrl Qbp Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qbg Qpi QDl Qd3 Qqv Qx7 QyR QjI Qbe QaN Qcf QbU Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf QEe QYH.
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
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qos QaC QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF.
Import Qbt Qbk QdL Qi7 QaP Qjx Qeh QaK FrameIterationWork.
Import QkP Qc0 Qbo Qag QbX Qf5.
Import Qhy Qao Qa6 QhI Qe3 Qlv QkX QiX Qnz QlM QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QoF Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qjn QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QbDF QbDJ QbDL Q0E Qrk QbDK QGi Qa61 Qa2 Qe0 QbDI Qrq Q1L QJb Qj2 QaB.
Import Qyw QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr Qpa QbDM QeN QbDC QkJ.
Import Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO QqV Ql8 QaY QeY Qyj Qks Qrl Qbp Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qbg Qpi QDl Qd3 Qqv Qx7 QyR QjI Qbe QaN Qcf QbU Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf QEe QYH.
Local Opaque Yh guestAst evaluate dispatcher.
Definition YfZt f:=bool_decide(f=strlit "require_not_static") ||bool_decide(f=strlit "extend_memory_cost1") ||bool_decide(f=strlit "words_of").
Definition YfZu f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "compute_contract_address").
Definition YfZv f:=cc_bnd f||YfZt f||YfZu f.
Example create_prefix_checked:Yj9 YpH(effect_function YfZv 5)(before_mark Yjk(Yi guestFn_op_create))=true.
Proof. vm_compute;reflexivity. Qed.
 
End QbEX.
Module Qkd.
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
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qos QaC QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF.
Import Qbt Qbk QdL Qi7 QaP Qjx Qeh QaK FrameIterationWork.
Import QkP Qc0 Qbo Qag QbX Qf5.
Import Qhy Qao Qa6 QhI Qe3 Qlv QkX QiX Qnz QlM QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QoF Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qjn QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QbDF QbDJ QbDL Q0E Qrk QbDK QGi Qa61 Qa2 Qe0 QbDI Qrq Q1L QJb Qj2 QaB.
Import Qyw QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr Qpa QbDM QeN QbDC QkJ.
Import Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO QqV Ql8 QaY QeY Qyj Qks Qrl Qbp Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qbg Qpi QDl Qd3 Qqv Qx7 QyR QjI Qbe QaN Qcf QbU Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf.
Import asm.
Import QtM QEK QDQ QCL Qbh QwR QCT QDI QdE QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QBF QGX Qnz Qzq Qrg Qw4 QnZ QbY.
Import QNk QBe QJg QLg QkD Qcw Qai QcM Qbx Qav Qa1 Qaj Qcg Qct Qh4 QAF QOq QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 Qo1 QiW Qgp Qkl QpS QaP QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 Qay QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG Qab QbBQ QsL QqQ QBP Qks Qk5 QbDX QaF.
Import QzS QXR QyQ QAT QXf QRY QdO QaH Qad QkJ QbAD Q5S QG1 QdZ QdH QHF QOX QNR QxX QtV QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 Qat QaE QI0 QI2 QIA QKT QqK QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby Qqy Qbb QOd QaS Qae Qb0 QV7 QFm QkF Qgq QcW Qj2 Qfa Qh5 QAw QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 QjI Qk7 Qbu Qes QbK Qau.
Import Qzt.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF QbER Qqv Q8y QRl QUH QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s.
Import Base.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6 QN Qk7 QJ Qa4 Qbf QEe QYH.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QEe QRl QUH QJc QYH QbEX QCF.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition YfZw(g:funname)(p:prog 64):bool:=match p with Seq(If _(Seq(panLang.Call _ f _)_)panLang.Skip)_=>bool_decide(f=g) |_=>false end.
Definition gc_wr f:=bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive")
||bool_decide(f=strlit "account_deployable") ||bool_decide(f=strlit "increment_nonce").
Definition gc_bnd f:=YcH f||bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||gc_wr f.
Definition YfZx(p:prog 64):bool:=YfZX p||match p with panLang.Store a e=>Yvv[64;72;184]a e|_=>false end.
Definition YbF:=Yi guestFn_generic_create.
Definition gc_m1:=YfZw(strlit "stack_push").
Definition gc_m2:=YfZw(strlit "increment_nonce").
Definition gc_t1:=match prefix_target gc_m1[]YbF with Some q=>q|None=>panLang.Skip end.
Definition gc_c1:=match gc_t1 with Seq(If c _ _)_=>c|_=>panLang.Const(n2w 0)end.
Definition YfZy:=match gc_t1 with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition YgO:=match gc_t1 with Seq _ b=>b|_=>panLang.Skip end.
Definition gc_t2:=match prefix_target gc_m2[]YgO with Some q=>q|None=>panLang.Skip end.
Definition gc_c2:=match gc_t2 with Seq(If c _ _)_=>c|_=>panLang.Const(n2w 0)end.
Definition gc_col:=match gc_t2 with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition YcT:=match gc_t2 with Seq _ b=>b|_=>panLang.Skip end.
Example gc_cut1:prefix_target gc_m1[]YbF=Some gc_t1/\gc_t1=Seq(If gc_c1 YfZy panLang.Skip)YgO.
Proof. split;vm_compute;reflexivity. Qed.
Example gc_cut2:prefix_target gc_m2[]YgO=Some gc_t2/\gc_t2=Seq(If gc_c2 gc_col panLang.Skip)YcT.
Proof. split;vm_compute;reflexivity. Qed.
Example gc_checked:Yj9 YfZx(effect_function gc_bnd 5)(before_mark gc_m1 YbF)=true/\
Yj9 YfZx(effect_function gc_bnd 5)YfZy=true/\
Yj9 YfZx(effect_function gc_bnd 5)(before_mark gc_m2 YgO)=true/\
Yj9 YfZx(effect_function gc_bnd 5)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
 
Lemma Yjq {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->Yl t=Yl s ->rj_inv o ev rec tail l bs tx msg fence first s ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N E I.
apply(YUg o s t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)E)|exact(f_equal(@be 64 _)E)|exact I].
unfold Yy;rewrite(f_equal(@memory 64 _)E:memory t=memory s),(f_equal(@globals 64 _)E:globals t=globals s);reflexivity.
Qed.
 
 
 
End Qkd.
Module QWN.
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
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qos QaC QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF.
Import Qbt Qbk QdL Qi7 QaP Qjx Qeh QaK FrameIterationWork.
Import QkP Qc0 Qbo Qag QbX Qf5.
Import Qhy Qao Qa6 QhI Qe3 Qlv QkX QiX Qnz QlM QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QoF Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qjn QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QbDF QbDJ QbDL Q0E Qrk QbDK QGi Qa61 Qa2 Qe0 QbDI Qrq Q1L QJb Qj2 QaB.
Import Qyw QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr Qpa QbDM QeN QbDC QkJ.
Import Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO QqV Ql8 QaY QeY Qyj Qks Qrl Qbp Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qbg Qpi QDl Qd3 Qqv Qx7 QyR QjI Qbe QaN Qcf QbU Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf.
Import asm.
Import QtM QEK QDQ QCL Qbh QwR QCT QDI QdE QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QBF QGX Qnz Qzq Qrg Qw4 QnZ QbY.
Import QNk QBe QJg QLg QkD Qcw Qai QcM Qbx Qav Qa1 Qaj Qcg Qct Qh4 QAF QOq QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 Qo1 QiW Qgp Qkl QpS QaP QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 Qay QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG Qab QbBQ QsL QqQ QBP Qks Qk5 QbDX QaF.
Import QzS QXR QyQ QAT QXf QRY QdO QaH Qad QkJ QbAD Q5S QG1 QdZ QdH QHF QOX QNR QxX QtV QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 Qat QaE QI0 QI2 QIA QKT QqK QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby Qqy Qbb QOd QaS Qae Qb0 QV7 QFm QkF Qgq QcW Qj2 Qfa Qh5 QAw QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 QjI Qk7 Qbu Qes QbK Qau.
Import Qzt.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF QbER Qqv Q8y QRl QUH QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s.
Import Base.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6 QN Qk7 QJ Qa4 Qbf QEe QYH.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QEe QRl QUH QJc QYH QbEX QCF Qkd.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma dcall_ret {F} k sh f args q(s w:state 64 F)r:evaluate(DecCall k sh f args q,s)=(Some(panSem.Return r),w) ->exists b ls rt z v w',QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
shape_of v=sh/\shape_of v=rt/\
evaluate(q,set_var k v(set_locals(locals s)z))=(Some(panSem.Return r),w') /\Yl w=Yl w'.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag' exn|ev']|];try discriminate E.
destruct(andb _ _)eqn:Sb in E;[|discriminate E].
apply Bool.andb_true_iff in Sb as(S1&S2);apply bool_decide_spec in S1,S2.
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(q,_))as[r' w']eqn:Q;injection E as -> <-.
exists b,ls,rt,z,v,w';split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|split;[exact S1|split;[exact S2|split;[exact Q|reflexivity]]]]].
Qed.
Lemma YfZz {F} k sh f args q(s w:state 64 F)tag ex:evaluate(DecCall k sh f args q,s)=(Some(Exception tag ex),w) ->exists b ls rt z,QJ.entry_call s f args b ls rt/\
((evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag ex),z) /\Yl w=Yl z) \/exists v w',evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\shape_of v=sh/\shape_of v=rt/\
evaluate(q,set_var k v(set_locals(locals s)z))=(Some(Exception tag ex),w') /\Yl w=Yl w').
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
assert(En:QJ.entry_call s f args b ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]).
destruct o as[[| | | |v|tag' exn|ev']|];try discriminate E.
- destruct(andb _ _)eqn:Sb in E;[|discriminate E].
apply Bool.andb_true_iff in Sb as(S1&S2);apply bool_decide_spec in S1,S2.
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(q,_))as[r' w']eqn:Q;injection E as -> <-.
exists b,ls,rt,z;split;[exact En|right;exists v,w';split;[exact Bb|split;[exact S1|split;[exact S2|split;[exact Q|reflexivity]]]]].
- injection E as<- <- <-.
exists b,ls,rt,z;split;[exact En|left;split;[exact Bb|reflexivity]].
Qed.
Lemma Yfa0 {F}(u:state 64 F)b ls rt:code u=Yh ->QJ.entry_call u(strlit "generic_create")create_args b ls rt ->b=YbF.
Proof. intros C(vs&_&Look&_);exact(Yaj _ _ _ _ _ _ _ _ _ C YfZs Look). Qed.
Lemma frame_set_var {F}(z:state 64 F)k v l:Yl(set_var k v(set_locals l z))=Yl z.
Proof. reflexivity. Qed.
 
 
End QWN.
Module QbEY.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo Qag ProtectedGlobal QbX Qad.
Import Qdv Qak QeU QjV Qkz QkM QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki QbD Qlv Qbn Qah Qka QkX QiX.
Import QdE QQR QSA QmH QdV QVr QVA QSJ QVI QSC QAF Qi1 Qjo QpS QPz Qqe QBq Qad6 QGE Qgk QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 QbG QaG Qcc QnZ QBs QbY Qbl QbZ QNk QBe Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby.
Import Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF QoF Qdv Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn QkM Qqe QaU QeU QjV QaF.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qjn Qeq Qbe Qbu QbD6 QbCx QbAN QyR Qhv Qnq SiteTracker Qbn QJb Qj2 Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QbK QeF QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QbK QQ1 Qj4 Qpa Qac Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO QoS Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5.
Open Scope N_scope.
Import QbER Qqv Q8y QbEP QXS QbDX Qil QbES QaJ Qm9 Qbl QbS QaM Qzt.
Import QbZ FrameIterationWork Qbk Qpy Qje QaC Qf1.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbET QEe QRl QbES Qil.
Import Qam QU QJ QT QN QaC QQ Qac QCS QXX QyC Qdr Qbk QaJ FrameIterationWork Qf1 QzX Qaa QdL QbZ.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qbt QdL Qi7 QaP Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qe0 Qa6 QhI Qe3 Qlv QkX QiX.
Import QQR QSA.
Import QVr QVA QVI Qi1 Qjo QpS.
Import QbAD QBF QGX Qnz Qzq Qrg Qw4 QnZ QBs.
Import QNk QBe Qkf Qd5 QJg QLg QkD QcM Qav QOX QNR QxX QtV Qkx QqJ QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QjN Qbx Qai.
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qbb QdI Qi6 QaH Qos QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 QV5 QIT QPz QJw Qxb Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ Qaq Qkz QBq Qad6 QGE QDA QG1 QdH QdZ Qqn QkM Qqe QeU QjV.
Import Q5S Qkk QWw Qbd QaW QaA Qa9 QaI Qd6 QR8 QkJ QEM.
Import QbCw Q1L Qyw Qik Qd3 QwS QPS QbD7 QbCy QEL QCF Qo3 Qad QbI Qjn Qeq Qbe QbD6 QbCx QbAN QyR Qhv Qnq Qbn QJb Qqy Qfa Qye QC2 QlJ Qh7 QeF QEh QVc Qt2 QbDA Qe5 Qgx Qd2 Qvd QpL Qgk Qak QaZ QU QY QhO QcY Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qrl QaN Qbp Qcf QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qby QgQ Qaj QZ QiW QbD QnT QG QbG QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 Qkl Qbh Qbg QwR QCT QDI QdE QhF QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QQ1 Qj4 Qpa Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5 QbER Qqv Q8y QbEP QXS Qil QbES QbS QaM Qzt QbZ Qbk Qpy Qje QaC Qf1 QjI Qk7 Qbu QbU Qzh Qa8 QbV QaJ Qat QaE Qcg Q3g Qbl QiD Qce QcZ QcW QoT Qb5 QIe QVl QkF QYX QJE Qb0 QoS.
Import QzT Qh5 QFm FrameIterationWork Qes Qj2.
Import Qgv QxD QSD QAw QbDP Qgq QbDX QO6 QJ9 Qm9 Qba QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qaz Qnu QTR QCq QbK Qau Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker Qac.
Local Opaque Yh guestAst evaluate dispatcher.
Import QhO Qxd QBX Qmt QiO QeY QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import Qbt Qbk QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qam Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY QbZ QNk QJg QLg QkD Qcw Qai QcM Qbx QG Qaf Qav Qaj Qcg Qba Qct Qh4 QXM QDm.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx QN8 Qgw.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QbD Qkf QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ Qx5 QET QxW.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG Qag Qcc Qao QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QFm QkF FrameIterationWork QcW QAw.
Import QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt QdU Qdr Qfi QgQ QaO Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QJ QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qak QU Qap QdI Qi6 QaH QY Qa5 Qos QaY QaC QN QT QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV Qa8.
Import QHF QoF Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QcY Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QQ QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QZ Qab Qaa QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 QbDI Qrq QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV Qjz QbDO Qpi QDl Qd3 QyR QjI QaN QbU Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QbER Qqv Q8y QEe QcJ QaB QbG Qbf Qbg QR9 Qkx QqJ QwG Qa9a Qah Qbe QDf Ql3 Qcf QjF Qx7 Qbp.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qxd QBX Qmt QiO QeY Qbp QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo.
Import Qhy Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY.
Import QNk QJg QLg QkD Qcw Qai QcM Qbx Qav Qaj Qcg Qct Qh4 QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 QpS.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QKl QlM Qaqf QHE.
Import QFm QkF QcW QAw QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt Qdr Qfi QgQ Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qa5 Qos QaY QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 Qk5 QV5 QIT QpL QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw Q54 QbCv Q5K QbD8 Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QbD6 QbCx QbAN Qhv Qnq Qh5 Qqy Qfa QC2 QlJ QZ Qab QEh Qnj QVc Qt2 Qb0 QbDA Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QGi Qa61 Qcx Qe0 QbDI QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qpi QDl Qd3 Qx7 QyR QjI Qbe QaN Qcf Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf QbER Qqv Q8y QRl QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbEW Qkd QWN QbEX QYH.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma Yfa1 {F} root(start s z:state 64 F)op ret:op=240 \/op=245 ->code s=Yh ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(Yi(YaA op))en/\
Yl en=Yl s/\evaluate(Yi(YaA op),en)=(Some(panSem.Return value),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf(YY2 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YFM _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YkY _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yqx _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yh(YY2 op)=Some([], (Yi(YaA op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(YY2 op)[](Yi(YaA op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma Yfa2 {F} root(start s z:state 64 F)op exn:op=240 \/op=245 ->code s=Yh ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(Yi(YaA op))en/\
Yl en=Yl s/\evaluate(Yi(YaA op),en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf(YY2 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YFM _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YkY _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yh(YY2 op) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yh(YY2 op)=Some([], (Yi(YaA op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Entry:QJ.entry_call s(YY2 op)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=Yi(YaA op)).
{ assert(Look:lookup_code(code s)(YY2 op)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yaj _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yi(YaA op),en))as[[res|]u]eqn:Body in Run;
[destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
 
 
End QbEY.
Module QbEZ.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo Qag ProtectedGlobal QbX Qad.
Import Qdv Qak QeU QjV Qkz QkM QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki QbD Qlv Qbn Qah Qka QkX QiX.
Import QdE QQR QSA QmH QdV QVr QVA QSJ QVI QSC QAF Qi1 Qjo QpS QPz Qqe QBq Qad6 QGE Qgk QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 QbG QaG Qcc QnZ QBs QbY Qbl QbZ QNk QBe Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby.
Import Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF QoF Qdv Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn QkM Qqe QaU QeU QjV QaF.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qjn Qeq Qbe Qbu QbD6 QbCx QbAN QyR Qhv Qnq SiteTracker Qbn QJb Qj2 Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QbK QeF QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QbK QQ1 Qj4 Qpa Qac Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO QoS Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5.
Open Scope N_scope.
Import QbER Qqv Q8y QbEP QXS QbDX Qil QbES QaJ Qm9 Qbl QbS QaM Qzt.
Import QbZ FrameIterationWork Qbk Qpy Qje QaC Qf1.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbET QEe QRl QbES Qil.
Import Qam QU QJ QT QN QaC QQ Qac QCS QXX QyC Qdr Qbk QaJ FrameIterationWork Qf1 QzX Qaa QdL QbZ.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qbt QdL Qi7 QaP Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qe0 Qa6 QhI Qe3 Qlv QkX QiX.
Import QQR QSA.
Import QVr QVA QVI Qi1 Qjo QpS.
Import QbAD QBF QGX Qnz Qzq Qrg Qw4 QnZ QBs.
Import QNk QBe Qkf Qd5 QJg QLg QkD QcM Qav QOX QNR QxX QtV Qkx QqJ QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QjN Qbx Qai.
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qbb QdI Qi6 QaH Qos QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 QV5 QIT QPz QJw Qxb Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ Qaq Qkz QBq Qad6 QGE QDA QG1 QdH QdZ Qqn QkM Qqe QeU QjV.
Import Q5S Qkk QWw Qbd QaW QaA Qa9 QaI Qd6 QR8 QkJ QEM.
Import QbCw Q1L Qyw Qik Qd3 QwS QPS QbD7 QbCy QEL QCF Qo3 Qad QbI Qjn Qeq Qbe QbD6 QbCx QbAN QyR Qhv Qnq Qbn QJb Qqy Qfa Qye QC2 QlJ Qh7 QeF QEh QVc Qt2 QbDA Qe5 Qgx Qd2 Qvd QpL Qgk Qak QaZ QU QY QhO QcY Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qrl QaN Qbp Qcf QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qby QgQ Qaj QZ QiW QbD QnT QG QbG QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 Qkl Qbh Qbg QwR QCT QDI QdE QhF QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QQ1 Qj4 Qpa Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5 QbER Qqv Q8y QbEP QXS Qil QbES QbS QaM Qzt QbZ Qbk Qpy Qje QaC Qf1 QjI Qk7 Qbu QbU Qzh Qa8 QbV QaJ Qat QaE Qcg Q3g Qbl QiD Qce QcZ QcW QoT Qb5 QIe QVl QkF QYX QJE Qb0 QoS.
Import QzT Qh5 QFm FrameIterationWork Qes Qj2.
Import Qgv QxD QSD QAw QbDP Qgq QbDX QO6 QJ9 Qm9 Qba QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qaz Qnu QTR QCq QbK Qau Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker Qac.
Local Opaque Yh guestAst evaluate dispatcher.
Import QhO Qxd QBX Qmt QiO QeY QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import Qbt Qbk QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qam Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY QbZ QNk QJg QLg QkD Qcw Qai QcM Qbx QG Qaf Qav Qaj Qcg Qba Qct Qh4 QXM QDm.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx QN8 Qgw.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QbD Qkf QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ Qx5 QET QxW.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG Qag Qcc Qao QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QFm QkF FrameIterationWork QcW QAw.
Import QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt QdU Qdr Qfi QgQ QaO Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QJ QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qak QU Qap QdI Qi6 QaH QY Qa5 Qos QaY QaC QN QT QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV Qa8.
Import QHF QoF Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QcY Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QQ QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QZ Qab Qaa QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 QbDI Qrq QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV Qjz QbDO Qpi QDl Qd3 QyR QjI QaN QbU Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QbER Qqv Q8y QEe QcJ QaB QbG Qbf Qbg QR9 Qkx QqJ QwG Qa9a Qah Qbe QDf Ql3 Qcf QjF Qx7 Qbp.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qxd QBX Qmt QiO QeY Qbp QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo.
Import Qhy Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY.
Import QNk QJg QLg QkD Qcw Qai QcM Qbx Qav Qaj Qcg Qct Qh4 QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 QpS.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QKl QlM Qaqf QHE.
Import QFm QkF QcW QAw QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt Qdr Qfi QgQ Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qa5 Qos QaY QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 Qk5 QV5 QIT QpL QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw Q54 QbCv Q5K QbD8 Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QbD6 QbCx QbAN Qhv Qnq Qh5 Qqy Qfa QC2 QlJ QZ Qab QEh Qnj QVc Qt2 Qb0 QbDA Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QGi Qa61 Qcx Qe0 QbDI QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qpi QDl Qd3 Qx7 QyR QjI Qbe QaN Qcf Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf QbER Qqv Q8y QRl QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbEW Qkd QWN QbEX QYH.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbEY.
Local Opaque Yh guestAst evaluate dispatcher.
Definition Yfa3:=match prefix_target Yjk[] (Yi guestFn_op_create2)with Some(DecCall _ _ _ a _)=>a|_=>[]end.
Example create2_cut:prefix_target Yjk[] (Yi guestFn_op_create2)=Some(DecCall(strlit "started")One(strlit "generic_create")Yfa3 after_started).
Proof. vm_compute;reflexivity. Qed.
Definition Yfa4 f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_create2_contract_address").
Definition Yfa5 f:=cc_bnd f||YfZt f||Yfa4 f.
Example create2_prefix_checked:Yj9 YpH(effect_function Yfa5 5)(before_mark Yjk(Yi guestFn_op_create2))=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma Yfa6 {F}(u:state 64 F)b ls rt:code u=Yh ->QJ.entry_call u(strlit "generic_create")Yfa3 b ls rt ->b=YbF.
Proof. intros C(vs&_&Look&_);exact(Yaj _ _ _ _ _ _ _ _ _ C YfZs Look). Qed.
 
End QbEZ.
Module QFy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qkk QfQ QoS QbO Qaq Qip QzS QOd QbV Qa8 Qs5 QEM QDA QG1 QiJ QHF QdH Qb0 Qce QdZ Qqn.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP Qc0 QbX Qf5 Qak QY Qhy Qe0 Qam Qao Qbg Qa6 QhI Qe3 Qaf Qe5 QbD QaJ Qlv QaE Qat QkX QiX Qnz QdE QQR QSA QdV QVr QVA QVI QBe Qi1 Qjo QpS Qa8 Qd5.
Import QoF Qdv Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH QdZ Qgk QkM Qqe QaU QeU QjV QaF Qgx Qd2 Q5S Qkk.
Import Qbo.
Import QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM Qxb Qqn Qrk Qby.
Import QaZ Qgd QYr Q0M Q1b Qag Qce Qaqf QHE Qaqg QGX Qzq QcW QbZ Qvd QWw QeN QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 Qau QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qaw Qjn Qeq Qbe Qbu QQ QbD6 QbCx QbAN QyR Qay Qhv Qnq SiteTracker Qbn Qah QJb Qj2 Qgq Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QZ QbK QeF Qab Qaa QEh Qnj QVc Qt2 Qb0.
Import SourceSemantics.
Import QbDA Qil Qac Qvd QbDF QbDJ QbDL Q0E.
Import QbDK QGi Qa61 Qa2 Qe0 QbDI Qrq Q1L QJb.
Import QaB.
Import Qyw QbK QyR QjI Qk7 Qot QhN Qkh Qbe Qye Qi2 QbU QeF Qbu QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr Qpa QbDM QbDC.
Import QT QN QpL Qgk Qak QaZ QU QY QhO QcY Qap Qxd QBX Qmt QiO QaL Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qab Qby Qcx QgQ QZ Qgp QiW QbD QnT QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QaF.
Import QbDN QdV QR9 Qjz QwG Qfb QbDO QjF Qbg Qpi QDl Qd3 QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qcc QnZ Qce QBs QbY Qbl Qqn QHE QbZ Qa5 QNk QBe Qrk Qt2 Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics Parameters.
Import QtM QEK QDQ QCL QbY Qbh QwR QCT QDI QdE QhF QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QbDT Qxv QjW Q5J QjA QbDV Qj8 Qab QqQ QBP Qks Qk5.
Import QbET QbES QzX QdL Qat QaE Qcg Q3g QcW QoT Qb5 QIe QVl QYX QJE QzT Qh5 Qj2 Qgv QxD QSD Qgq QO6 QJ9 Qm9 QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qaz Qnu QTR QCq Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker.
Import QNj Qpa QPc QadU QiJ Qs5 QDA QEM QG1 Qae QbBQ QoS QoD QsL QV7.
Import QFm Qct Qh4 QAF QOq Qmv QXM Qgx QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QdG QbAy QbAx.
Import QlO Qqy QMZ Qby QuG Qno Qc7 Qqn QAw Qo1 QiW Qgp Qkl QpS Qce QaP Qa5 QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QdZ Qrk QfQ QkF QbDX QSf Qb0 QaF.
Import QOd QzS QXR QyQ QAT QXf QRY QdO QaH QaS Qad QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 Qk7 Qbu Qes QbK Qau.
Import Qzt QyR QjI QaN Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF Qx7 Qbp QbER Q8y QRl QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc QbEW QWN QbEX QYH QbEY QbEZ Qkd Qyw Qfa QwS Qqv.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
 
Lemma YJy {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->Yaz s ev rec ->Yaz t ev rec.
Proof.
intros(Lo&Roof&_)Gap Gk Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybh in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off).
{ intros off Small;apply Mem;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Yaa in*.
change(YYL(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.
 
Lemma Yfa7 {F}(x y:state 64 F)root stack ev rec tail l(sp:word 64):nested_frames root stack((ev,rec)::tail) ->memaddrs y=memaddrs x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall low,YaJ low(globals x) ->YaJ low(globals y)) ->w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory y a=memory x a) ->(forall a,Yed x ev a ->memory y a=memory x a) ->
(forall p r b len,List.In(p,r)tail ->Yev x p b len ->forall a,YB b len a ->memory y a=memory x a) ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N Dom Gk Grow SpRec High Own Seg(Sx&Px&Plx&L88).
destruct(YaN _ _ _ N)as((Fe&Gap&Rs) &_).
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YRg x ev rec tail Px)as(hp&Hp).
assert(Hev:forall a,w2n rec<=w2n a ->memory y a=memory x a)by(intros a A;apply High;lia).
split;[exact(YJy x y ev rec Fe Gap Gk Hev Sx)|split].
- apply(YSD x y root stack ev rec tail hp N Px Hp Dom Grow);[|intros a A;apply High;lia|exact Seg].
exact Own.
- assert(G88:Yj y ev 88=Yj x ev 88).
{ unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(G8:Yj y ev 8=Yj x ev 8).
{ unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(G232:Yj y ev 232=Yj x ev 232).
{ unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros b0 c Bb Cc;rewrite G8 in Bb;rewrite G232 in Cc;exact(Plx b0 c Bb Cc)|rewrite G88;exact L88].
Qed.
End QFy.
Module QxJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh.
Import Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 Qoy QnQ QTb QAu QeQ Qa9 QgT Qbd QNG Qaix Qar.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbd QcK Qbs Qbh QaI Qaq Qas QaQ Qae Qbq QaW Qad.
Import SourceSemantics Parameters.
Import Qcy Qcs Qag Qav Qan Qaj QdA QaM Qaiw QfX QQ Qcz Qai Qaf Qao QJ Qcn QNq QaI QN QdC QG Qae Qgr Qkn Qgc Qad Qgn Qaq.
Import SourceSemantics.
Import QQK Qcy Qj5 Qcz Qdu Qjg Qm2 Qii QW5 QcK Qbs QaV Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qc0 Qaq QaI Qfh Ql7 Qbo.
Import Ast HostMemory.
Import Qb21 QaB QT QU Qav Qan Qaj Qvc QQ Qab QbJ Qgl Qac Qah QJ Qfc QgG Qaa Qbh QaI QN QdC Qqq QG Qae Qbo Qad Qam.
Import asm.
Import Qat QaE QpL Qgk Qak QaZ QhO QcY Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qaa Qau Qcx QgQ Qaj Qgp QiW QbD QnT QG QbG QCz Qqi QtM QEK QDQ QCL.
Import Qa2 QcZ Qo1 Qkl Qce Qbg QCT QDI QdE QiZ QDE Qag ProtectedGlobal.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qbu QD0 QSl QTw QeQ QcQ QbF QbY QaF Qadd Qb9 QVz Qfh Qa9 Qp2 Qade QjS QHH QAu Qacz QtF Qad0 QfF QuY.
Import Qbd QY QZ QaH Qaw Qas Qae QaW Qcp QTb QaB QT QU QQ Qn5 Qab QJ Qac QN QaQ Qad QnK Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qb1 Qgr QcK QiS QgH Qbq.
Import Qaao Qacw Qby Qaip Qoy Qaih Qail QQD QaA Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QxH QBY Qb7 Qym QgJ Qbm QTi QI7 Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Qaz Q1J QwN Qr1 Qgl QNG QML QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 QnQ Qain Qaig Qaif QCD.
Import Parameters SourceSemantics.
Import QN QT QaR Ql7 QP2 QoD Qa9 QaA QaW Qbd QmI QZ QaH QY QaI Qas Qa3 QaQ Qaq Qae Qad Qiv QiN Qaif Qaih Qaig Qail Qcp QPA Qaip QNG Q3A Qaj8 Qain Qaim Qm3 Qb9J Qb9K QTb QgT QU2 Qs4 QXJ Qgl Qbh Qbo QPQ Q5I QSw.
Import extra.
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QhS QfU QfF QmC Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH QDz Qc9 QeB Qa7 Qan Qab Qdg QaS Qdl QaVg QdK QaYA QqW Qrh QpV Qxj QxM Qjg Qcz QaYB Qii QbS QNq QNe QOL QQK Qxn Q5I.
Open Scope N_scope.
Import QbS QNe QOL QQK QNq QajG Qb9L QWq Qxn Q5I QSw Qs4 QPQ Qbh Qbo Qgl QgT QU2 QXJ.
 
Theorem Yfa8 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)row name key:Y7 s bs tx msg fence first owns ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(YdZ(record_offset row)name,s)=(None,t) ->forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Ylk s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybd en hp item).
{ pose proof(YkI s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Ykr en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(Yfk _ _)Apart b len Own)Cell).
Qed.
Theorem Yfa9 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)ret:Y7 s bs tx msg fence first owns ->mapped s ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(YoV s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybd en hp item).
{ pose proof(YkI s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Ykr en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(Yfk _ _)Apart b len Own)Cell).
Qed.
 
Definition tracked(owns:word 64->N->Prop)(bs a:word 64):=w2n bs<=w2n a/\exists b len,owns b len/\YB b len a.
Definition frozen {F}(owns:word 64->N->Prop)bs(s0 u:state 64 F):=forall a,tracked owns bs a ->memory u a=memory s0 a.
Lemma frozen_frame {F} owns bs(s0 u v:state 64 F):Yl v=Yl u ->frozen owns bs s0 u ->frozen owns bs s0 v.
Proof. intros E Fz a T;rewrite<-(Fz a T);exact(f_equal(fun st:state 64 F=>memory st a)E). Qed.
Lemma frozen_owned {F} owns bs(s0 u v:state 64 F):(forall b len a,owns b len ->YB b len a ->memory v a=memory u a) ->frozen owns bs s0 u ->frozen owns bs s0 v.
Proof. intros K Fz a(Lo&b&len&O&C);rewrite(K b len a O C);exact(Fz a(conj Lo(ex_intro _ b(ex_intro _ len(conj O C))))). Qed.
Theorem tri_block_lookup_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->frozen owns bs s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YeW s bs key ->Ya s(strlit "addr")key ->YGF root start(fun u=>RM u/\RO u/\frozen owns bs s0 u) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycm s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(Yhg s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns bs s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycm s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(Yhg s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns bs s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(Yio s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Y7B mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf5t mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(YdcR mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(Yf5u mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns bs s0 mark marked(Yfa9 mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycm marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(Yhg marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns bs s0 marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycm done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(Yhg done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns bs s0 done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=YmT(Yi guestFn_get_account_optional).
Theorem tri_optional_account_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start(Yi guestFn_get_account_optional)s ->RM s ->RO s ->frozen owns bs s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->YGF root start(fun u=>RM u/\RO u/\frozen owns bs s0 u) ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf5k true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(frozen_owned owns bs s0 s u(Yfa8 s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(YZS s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycm u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(Yhg u t _ _ _ _ _ _ Same RuO)(frozen_frame owns bs s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycm u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(Yhg u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns bs s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf5k false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(frozen_owned owns bs s0 mark marked(Yfa8 mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(YZS mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yio u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(tri_block_lookup_tables root start marked last s0 key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YDM mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycm last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(Yhg last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns bs s0 last t Exit Lf))).
Qed.
Lemma tracked_below {F}(u:state 64 F)bs tx msg fence first owns hp a:Y7 u bs tx msg fence first owns ->Yo u hp ->tracked owns bs a ->w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp(_&b&len&O&C1&C2).
unfold Yo in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_&_&E);lia.
Qed.
 
Lemma witness_tri input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YGF(Yi guestFn_get_account)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns bs s0 u).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf60 input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
 
End QxJ.
Module QbEa.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QAI Qa6 QxH QBY Qb7 Qym QgJ Qbm Qc0 QTi Q7P Q6x QZC Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw Qbh Qaz Q1J QML QXJ QO4 QU2 QPA Q9d Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 Qb9O QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QNe QaI QgT QwN Qr1 Qgl QNG QeI Qaiy Qaj1 Qb9M Qb9I Qb9N QnQ QZ9 QN QT Qaw Qad Qae QQ QU Qbc QBA Qtq Qfu Qam QxK QAc Qc5 QbJ QaB QaS Qag Qqq QHX Q28 Q1U Qfj Qdk QvJ.
Import SourceSemantics Parameters.
Import Qaf QG Qav QJ QQ Qac QacT QgG Qbu.
Import extra.
Import QJ QaN QaC Qaw Qac QU Qar.
Import Base.
Import words alignment.
Import panSem.
Import Qbh Qas QaQ QaW Qcs Qav Qan Qaj QdA QaM Qaiw QfX QQ Qai Qao Qcn QNq QdC Qae Qgr Qkn Qgc Qad Qgn.
Import QQK Qcy QT Qag QaT Qa7 Qj5 Qbi Qcz Qdu Qaf QJ Qjg QN QG Qm2 Qii QW5 QcK Qbd Qbs QbQ Qaz QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qaq QaI Qfh Ql7 Qbo.
Import Ast HostMemory.
Import Qb21 QaB QT QU Qav Qan Qaj Qvc QQ Qab QbJ Qgl Qac Qah QJ Qfc QgG Qaa Qbh QaI QN QdC Qqq QG Qae Qbo Qad Qam.
Import asm.
Import Qat QaE QpL Qgk Qak QaZ QhO QcY Qa8 Qxd QBX Qmt QiO QaL Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf QeD Qe8 QkU Qth QuB QC3 QDj Qaa Qau Qcx QgQ Qaj Qgp QiW QbD QnT QbG QCz Qqi QtM QEK QDQ QCL.
Import Qa2 QcZ Qo1 Qkl Qce Qbg QwR QCT QDI QdE Qb5 QiZ QDE ProtectedGlobal.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy.
Import QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QD0 QSl QbF QbY QaF QcK Qadd Qb9 QVz Qfh Qa9 Qp2 Qade QjS QHH QAu Qacz QtF Qad0 QnQ QfV.
Import QG QbQ QcC QeW Qdn QfU Qgj Qg8 Qjf QCg Qdy QdO Qgg Qc6 QaG QqE Qp5 Qdi QfF Qbm Qfs Qv2 Qly Qfp Qb3 Qag QvB Qfn QaX QiH QAe Qdm QeK Qgh Qbc Qam Q0O QLV Qbe Qah Qaf QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC QTw QcQ QzI Qa3 QuY QeQ Q3A Q71 Qr1 QwN.
Import Qbd QY QZ QaH Qaw Qaq Qas Qae QaW Qcp QTb Qeb QaB Qcy QT QU QO4 QU2 QgT QQ Qn5 QML Qab Qgl QiQ QJ Qac QN QaQ QXJ Qad QnK QaA QgH Qbq QsV Qaao Qacw Qbh QhF QaI Quw Qby Qap QNG Qaip Qoy Qaih Qail Qain Qaig Qaif QCD.
Import Parameters SourceSemantics.
Import QaR Ql7 QP2 QoD Qa9 QaA QaW QmI QaI Qas Qa3 QiN Qaif Qaih Qaig Qail Qcp QPA Qaip QNG Q3A Qaj8 Qain Qaim Qm3 Qb9J Qb9K QTb QgT QU2 Qs4 QXJ Qgl Qbh Qbo QPQ QSw QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QhS QfU QfF QmC Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH QDz Qc9 QeB Qa7 Qan Qab Qdg QaS Qdl QaVg QdK QaYA QqW Qrh QpV Qxj QxM Qjg Qcz QaYB Qii QbS QNq QNe QOL QQK Qxn Q5I.
Open Scope N_scope.
Import Qb9P Qb9O QOQ QgG Qqq QOL QbS.
Local Opaque Yh guestAst evaluate.
 
Theorem YfaA input ctxt s0 k st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_lookup_tail st ->Yao st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last addr=memory st addr.
Proof.
intros D start Root Tables Key Sp Cap Floor U P Run Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Ypq _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Key Run)as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycm st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yl m));rewrite Entry;exact Ms).
pose proof(Yf5X m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(Yf62 m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&h&H&Fit).
assert(Hb:Yo before h)by(change(Yo(Yl before)h);rewrite Next;exact H).
assert(G:forall k,List.In k Yw1 ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Wsys.
destruct(indexed_witness_nibble_order input ctxt s0 k before D Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold Yw1;cbn[List.map List.In];tauto]).
pose proof(Ye0g input ctxt s0 k before done_ rv nib addr h sp lower D Wsys Floor Hb Fit S Cap U P ltac:(lia)Nib ltac:(change(w2n Yz)with scratchStart in Lim;lia)Read)as W.
change(memory(Yl last)addr=memory(Yl st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yl before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
Local Definition optional_tail_h:=YmT(Yi guestFn_get_account_optional).
 
Theorem YfaB input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account_optional)en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true en tx target ->Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")optional_tail_h en result rv eq_refl Run)as(after&Mark&Tail).
pose proof(account_mark_step true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(Ydc0 en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Yddn en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yw1)by(unfold Yw1;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yi guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yya _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycm after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Ydc0 m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Yddn m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya6 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YfaA input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
 
End QbEa.
Module QS1.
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
Import QN QT.
Import QbH Qa2 ProtectedGlobal Qdj QaK Qah Qat QaE.
Import panSem.
Import QyF QajD QJe Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7 QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav.
Import Qi3 QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import Qag Qcs Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB Qge QdS QoM QcG Qdx Qi3 Qgm QdU Qdr Qac Qaw Qfi QgQ QaO Qou Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF.
Import QT QN QU Qbt Qbk QdL Qi7 QaP Qap Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QkP Qc0 QbX Qf5 Qak QY Qhy Qe0 Qam Qao Qbg Qa6 QhI Qe3 Qaf Qe5 QbD QaJ Qlv QaE Qat QkX QiX Qnz QdE QQR QSA QdV QVr QVA QVI QBe Qi1 Qjo QpS Qa8 Qd5.
Import QoF Qdv Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH QdZ Qgk QkM Qqe QaU QeU QjV QaF Qgx Qd2 Q5S Qkk.
Import Qbo.
Import QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM Qxb Qqn Qrk Qby.
Import QaZ Qgd QYr Q0M Q1b Qag Qce Qaqf QHE Qaqg QGX Qzq QcW QbZ Qvd QWw QeN QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 Qau QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qaw Qjn Qeq Qbe Qbu QQ QbD6 QbCx QbAN QyR Qay Qhv Qnq SiteTracker Qbn Qah QJb Qj2 Qgq Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QZ QbK QeF Qab Qaa QEh Qnj QVc Qt2 Qb0.
Import SourceSemantics.
Import QbDA Qil Qac Qvd QbDF QbDJ QbDL Q0E.
Import QbDK QGi Qa61 Qa2 Qe0 QbDI Qrq Q1L QJb.
Import QaB.
Import Qyw QbK QyR QjI Qk7 Qot QhN Qkh Qbe Qye Qi2 QbU QeF Qbu QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr Qpa QbDM QbDC.
Import QT QN QpL Qgk Qak QaZ QU QY QhO QcY Qap Qxd QBX Qmt QiO QaL Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qab Qby Qcx QgQ QZ Qgp QiW QbD QnT QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QaF.
Import QbDN QdV QR9 Qjz QwG Qfb QbDO QjF Qbg Qpi QDl Qd3 QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qcc QnZ Qce QBs QbY Qbl Qqn QHE QbZ Qa5 QNk QBe Qrk Qt2 Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics Parameters.
Import QtM QEK QDQ QCL QbY Qbh QwR QCT QDI QdE QhF QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QbDT Qxv QjW Q5J QjA QbDV Qj8 Qab QqQ QBP Qks Qk5.
Import QbET QbES QzX QdL Qat QaE Qcg Q3g QcW QoT Qb5 QIe QVl QYX QJE QzT Qh5 Qj2 Qgv QxD QSD Qgq QO6 QJ9 Qm9 QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qaz Qnu QTR QCq Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker.
Import QNj Qpa QPc QadU QiJ Qs5 QDA QEM QG1 Qae QbBQ QoS QoD QsL QV7.
Import QFm Qct Qh4 QAF QOq Qmv QXM Qgx QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QdG QbAy QbAx.
Import QlO Qqy QMZ Qby QuG Qno Qc7 Qqn QAw Qo1 QiW Qgp Qkl QpS Qce QaP Qa5 QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QdZ Qrk QfQ QkF QbDX QSf Qb0 QaF.
Import QOd QzS QXR QyQ QAT QXf QRY QdO QaH QaS Qad QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 Qk7 Qbu Qes QbK Qau.
Import Qzt QyR QjI QaN Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF Qx7 Qbp QbER Q8y QRl QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc QbEW QWN QbEX QYH QbEY QbEZ Qkd Qyw Qfa QwS Qqv.
Open Scope N_scope.
Import Qg2 QRg Qcn QFy.
Local Opaque Yh guestAst evaluate.
 
Example get_account_frame_globals:call_global_check(strlit "ev")(enabled(YFr(strlit "ev")))(Yi guestFn_get_account)=true/\
call_global_check(strlit "cur_cont")(enabled(YFr(strlit "cur_cont")))(Yi guestFn_get_account)=true/\
call_global_check(strlit "evm_empty")(enabled(YFr(strlit "evm_empty")))(Yi guestFn_get_account)=true/\
call_global_check(strlit "frame_mem_ptr")(enabled(YFr(strlit "frame_mem_ptr")))(Yi guestFn_get_account)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_scratch_check:arena_check Yde6(Yi guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_account_heap_checks:YjY[] (Yi guestFn_get_account)=true/\Yhm(Yi guestFn_get_account)=true/\
excludes_site Yl1 Ymb(Yi guestFn_get_account)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YKR {F}(s t:state 64 F)sp v:mapped s ->YlP sp(globals s) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return v),t) ->YlP sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoE Yqn(@YsC(YlP sp)F) (@YCP(YlP sp)(YUm sp)F)Yde5 Yde3(Yde4 sp))as Env.
exact(YpQ _(YUm sp)_ Env _ get_account_scratch_check s t _ M Sp Run Logic.I).
Qed.
Theorem Ys7 {F}(s t:state 64 F)r:code s=Yh ->evaluate(Yi guestFn_get_account,s)=(r,t) ->forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct get_account_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbI _ _(@YmU F _)_ G1 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G2 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G3 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G4 s t r C Run).
Qed.
Theorem YfaC {F}(s t:state 64 F)low ret:code s=Yh ->YaJ low(globals s) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run;destruct get_account_heap_checks as(A&B&Cc).
exact(Yhw _ s t low ret C A B Cc Init Run).
Qed.
End QS1.
Module Qjh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qb21 QaB QT QU Qav Qan Qaj Qvc QQ Qab QbJ Qgl Qac Qah QJ Qfc QgG Qaa Qbh QaI QN QdC Qqq QG Qae Qbo Qad Qam Qaq.
Import words.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh.
Import Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 Qoy QnQ QTb QAu QeQ Qa9 QgT Qbd QNG Qaix Qar.
Import Base.
Import panSem.
Import QaA Qbd QcK Qbs Qbh Qaq Qas QaQ Qbq QaW Qcy Qcs Qag Qav Qan Qaj QdA QaM Qaiw QfX QQ Qcz Qai Qaf Qao QJ Qcn QNq QaI QN QdC QG Qae Qgr Qkn Qgc Qad Qgn.
Import SourceSemantics.
Import QQK Qcy Qj5 Qcz Qdu Qjg Qm2 Qii QW5 QcK Qbs QaV Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qc0 Qaq QaI Qfh Ql7 Qbo.
Import asm.
Import Qat QaE QpL Qgk Qak QaZ QhO QcY Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qaa Qau Qcx QgQ Qaj Qgp QiW QbD QnT QG QbG QCz Qqi QtM QEK QDQ QCL.
Import Qa2 QcZ Qo1 Qkl Qce Qbg QCT QDI QdE QiZ QDE Qag ProtectedGlobal.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qbu QD0 QSl QTw QeQ QcQ QbF QbY QaF Qadd Qb9 QVz Qfh Qa9 Qp2 Qade QjS QHH QAu Qacz QtF Qad0 QfF QuY.
Import Qbd QY QZ QaH Qaw Qas Qae QaW Qcp QTb QaB QT QU QQ Qn5 Qab QJ Qac QN QaQ Qad QnK Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qb1 Qgr QcK QiS QgH Qbq.
Import Qaao Qacw Qby Qaip Qoy Qaih Qail QQD QaA Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QxH QBY Qb7 Qym QgJ Qbm QTi QI7 Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Qaz Q1J QwN Qr1 Qgl QNG QML QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 QnQ Qain Qaig Qaif QCD.
Import Parameters SourceSemantics.
Import QN QT QaR Ql7 QP2 QoD Qa9 QaA QaW Qbd QmI QZ QaH QY QaI Qas Qa3 QaQ Qaq Qae Qad Qiv QiN Qaif Qaih Qaig Qail Qcp QPA Qaip QNG Q3A Qaj8 Qain Qaim Qm3 Qb9J Qb9K QTb QgT QU2 Qs4 QXJ Qgl Qbh Qbo QPQ Q5I QSw.
Import extra.
Import Qah QcD QaO QaP QbI QaG QZ Qg1 Qfs QdR Qdd QaL Qbf Qc1 Qlj QbN QgO Qai QbE QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO QlI Qiw Qjm Qdn Qgj QiU QhS QfU QfF QmC Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ Qak Qd4 QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 Qcd Qau QbH QDz Qc9 QeB Qa7 Qan Qab Qdg Qdl QaVg QdK QaYA QqW Qrh QpV Qxj QxM Qjg Qcz QaYB Qii.
Import QQK QNq QajG Qb9L QWq Qxn Q5I QSw Qs4 QPQ Qbh Qbo QU2 QXJ.
Import QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QNe QaI QgT QwN Qr1 Qgl QNG QeI Qaiy Qaj1 Qb9M Qb9I Qb9N QnQ QZ9 QN QT Qad Qae Qbc QBA Qtq Qfu Qam QxK QAc Qc5 QbJ QaB QaS Qag QHX Q28 Q1U Qfj Qdk QvJ Qaf QG Qav QQ QacT Qbu QJ QaN QaC Qaw Qac QU Qb9P Qb9O QOQ QgG Qqq QOL QbS.
Import option.
Import Qa2 ProtectedGlobal Qdj QaK Qah QaE.
Import QyF QajD QJe Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7 QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QaZ Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qj1 QmV QG Qaj Qav.
Import QfX QfR QsC Qbr.
Import QbX Qaf Qbt ProtectedGlobal.
Import Qag Qcs Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qv6 QMQ QiU Qfl Qy8 Qrj Qqs Qan Qkc QcU QGs Qam Qcd Qmd Qc4 QfE QeB Qge QdS QoM QcG Qdx Qi3 Qgm QdU Qdr Qaw Qfi QgQ QaO Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qae QaCn Qad QeP QlC QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY Qa5 QZ Qos QaY QaC QN QT QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import Qb9w Qb9z Q7A Q2j QbAA Qip.
Import Qi7 Qjx QaK QkP Qc0.
Import Qhy Qa6 QhI Qe3 Qlv QkX QiX.
Import QdE QQR QSA.
Import QVr QVA QVI Qi1.
Import Qki Qei Qx9 QW2 QV5 QIT QpL QPz QJw.
Import QmH Qae9 QSC QSJ Qkz Qad6 QGE QkM Qqe.
Import Qbo.
Import QI0 QI2 QIA QKT QqK QKl QlM.
Import QYr Q0M Q1b Qaqf Qaqg QWw Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8.
Import QbCw Qik QbD7 QbCy QCF QbI Qjn QbD6 QbCx QbAN Qhv Qnq QlJ QVc QbDA Qvd QbDF QbDJ QbDL Q0E Qyj.
Import QbDK QGi Qa61 QbDI QqV Q1L.
Import Qot QhN Qkh Qye QhK Qh7 QEr QbDM.
Import QnW Qk9 QbDN Qjz QbDO Qpi QDl QbAD Q5S QdH.
Import QGX Qnz Qzq Qrg Qw4 Qxb QnZ QbY QHE QNk QBe QJg QkD QcM Qa1 QHF QOX QNR QxX QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qd2.
Import QjN Qkk Qaq Qbx Qai.
Import QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QbDT Qxv QjW Q5J QjA QbDV Qj8 QqQ QBP Qks Qk5.
Import QbET QbES QzX QdL Qat QaE Qcg Q3g QcW QoT Qb5 QIe QVl QYX QJE QzT QxD QSD.
Import Qm9 QbDa Q3W QaR Qm3 Q45 QTY QbDb QSg Qaz QTR QCq Qcw QnC QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker.
Import QNj Qpa QPc QadU QiJ Qs5 QDA QEM QG1 Qae QbBQ QoS QoD QsL QV7.
Import QFm Qct Qh4 QAF QOq Qmv QXM Qgx QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QdG QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 QAw Qo1 QiW Qgp Qkl QpS QaP QBs Qka.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl QaZ MessageFields.
Import QbS QaM Qzh QfQ QkF QbDX QSf.
Import QOd QzS QXR QyQ QAT QXf QRY QdO QaH QaS Qad QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 Qk7 Qes.
Import Qzt QjI QaN Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QR9 QqJ QwG Qa9a QDf Ql3 Qcf QjF Qx7 Qbp QbER Q8y QRl QcJ QaB Qbf Qbg.
Import Qvt QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QdU QxW Qam Qx5 Qgw QbG QET QN8 Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QN9 Qpy Qje Qhr Qac.
Import QaU Qag Qrx QbX Qkf Qa9Q QnJ Qbk QaJ Qa9R.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W QiD QbU QpU Qjo QLT Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui Qa2 QQo Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc QbEW QWN QbEX QYH QbEY QbEZ Qkd Qyw Qfa QwS Qqv Qg2 QRg Qcn QFy.
Import Qwt QadH Qxk Q7B Qav Qaj QdK QjC QrB QbCQ Qbe QRn Qa0 Ql8 QpY QbCS QbCR QLg QeF Qe0 QbCV Q51 QHL Qil Qwk QbCW Quh QCS Qbu QJ9 Q9N.
Import QBq Qgk Qbt ProtectedGlobal.
Import QbCP QVb QjV Qkx.
Import Qak Qgd QaFW Qx3 FrameIterationWork QbZ Qeh Qdr.
Import QQ5 Qaw QEh QQV Qsk QaC Qyk Qa8t QB2 QeU QbCN QadG QNC QbCO QJb QdN QO6 QbCf QbCg QbCe QbCb QbCd QkJ Qgv Qt2 QEL QoF QMT QtV QBF Qnu QC2 QbCp QEN QyR QN QT QU QcL Q69 QZ QY Qap QQ QGz QnY QbK QdZ Qby Qf9 Qau Qce QbD QaY Qa5 Qih QaG QaF Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qd3 Qbb Qa8 Qar3 Q35 Q53 Q5A QJ Qaf Qab Qcx QaL Qbl QhO QcY QPT QbCk QbCl Qo3 QQd.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qjd Qjj Qia QqB QXs Q7H Q8v Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2 QbBV.
Import Q93 QG QY Qe2 QdL Qrn Qb4 QaK Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY QnZ QF9 Qac QaB Qay Qam.
Import Qnz QaJ QeF Qab Qpy FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIl QoR QHQ Qrg Qwj Qtm Qce Qk3 Qcl QaT QcP QbE Qbx Qrv Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf Qbg QlL Qc8 Qch Qsa Qai.
Import QbBo QTY QbBr Qaj Qav QcO QbBs Qmp QbBu QbBy QbBz QbC0 QbC2 Qh7 QOI QbC1 Qau Qk5 QbC3 QiC QbC5 QbC6 Qo3 QaU Qbu Qao Q3W QbBt QbC7.
Import Qbe QlM Qki QiX QkX QdZ Qa2 Qka ProtectedGlobal QbD.
Import QT QN QJ Qap QZ QU QdV QhK QqK QbK QdE QaF QQ Qil Q9c QbC8 QbC9 QbC4 QyR QDl Qpi Qd3 QbCA Qmg QhI Qe3 QbCB QbCE Qhv Qa0 Quh Qak Qbl QcY Qcx QhO QXX Qgd Qsk QEh QI8 QCS Q35 Q53 QM1 Qby Qe7.
Import Qeq SiteTracker QjO.
Import QnC Qpm QdI QbCq QbCG QQX Qye QVc QC2 QlJ Qih QbCJ Qwk QHL QO6 QwS QPS QoS QfQ QOd QG1 Qkk QiJ QeN Qes Qfa QbO Qbq QaI QaA Qbh QgJ Qaz Qbb Qk2 QqS QbBp Qaq QcK QaR Qnu Q45 Qi2.
Import list.
Import QbCr QqK QbCs QbCt QbCu QTy Qgx Qd2 QUJ Qb0 Qbu QzT Qcr QeN QaR Qes QbO Qfa QDA QiJ Qs5 QG1 QwS QPS QoS QfQ QOd QkK QqD QIY QFV Qa0 QaZ QlQ Qqj Qec QLE QnG Qfi QyX QoA Qo8 Qsg QsR QbR Qqd Qoe QcB Qat QaE QbM QaY QeY.
Import QjU QpU.
Import QhO Qiy Qau Qhi Qio QaO QfN.
Import QcZ QYC Qk5 QQJ QFf Qgp QaC Q1I Qno QT5.
Import Q3f QaS QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ QZb QAT.
Import ffi.
Import QBW QbU QwF Qd5 Qsk Qx3 QbZ QG3 Qvz Qeh Qfe Qto QcY Qa8 QCo QCp Qba QFH QGK Qju Qyi QiD.
Import ProtectedGlobal Qde QGD QGh Qf9.
Import Qi1 Qjo QbV QGW QIN QzM QaJ Qui QqB QaK Qb4 QdM Qbf Qaf QG Qaj Qam Qbt QbX Qbu Qao Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QhO QbY Q2V QJ2 QLs Q3o QTt QnO Q36 QZb Q3O Q0k Q4l Q2k QLN QT5 QLO Qf7 QbA2 QYV Qzg QbH Qdk Qf4 Qip QbA5 Q7A QzS QmI.
Import QsU QLv QPN QG1 Qb9l QbA6.
Import Q2l QbO Qbl Qcq QaD QgU Qab Qbs Qgl Qi5 Qbh QcK Qdc Qa3 Qfh Qn0 Qd6 QbAC QRV QAT QXR.
Import QWw Qpz FrameIterationWork QaS.
Import Qs5 QEM QDA QoT Qm3 QoD QiJ QiZ Qgp Qa2 Qby QbD Qmv Qgw QsL QV7 Qah QJ QbAF Qgx Qf5 QxC Qd2 QdG QaU QbBQ QlO Qag QkT Qcc Qvd Qbo QbAS QbAR QbG QbAA QPm QaR Qat QaE Qxa QeP QbM Ql2 QgQ Qg1 QgA Qos Qbc Qa0 Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qs6 Qx0 QaCj Qly Qy5 Qef Q6e QRY QcH Q6M Q5Q QaBh QaP QxJ QbEa QS1 QFy QO6 Qkk QoS QeN Q2P QfQ QyQ QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import QNs Qlk QFf Qv9 QQ Qau Qad QdA Qss QjL QWv Qe5 QaA Qbd QY QjS QNG QgT QaH Qa9 Qac Qb9 QbQ QaI Qaq Qas QaQ Qae Qbq QaW QeQ Qcp.
Open Scope N_scope.
Import QbEa QPQ QxJ QbI Qfc QeI QgB.
Local Opaque Yh guestAst evaluate.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Example optional_decl_k:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YMa input ctxt initial k root scope s t ret(R:state 64 HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start root scope ->reached root scope(Yi guestFn_get_account)s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n YG<=w2n hp<=w2n Yz) ->
(forall u v hp next,R u ->table_heap_frame u v hp next ->R v) ->
(forall en last v,reached root scope(Yi guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->R en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Visit))as Ms.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:R mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached root scope Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp&Ptr&Align&Low&High).
destruct(returning_empty_account_heap_frame start b u hp Map(Qav.Yae _ _ _ D)
(Yn _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next&Alloc&_).
exact(Transfer b u hp next Tb Alloc).
Qed.
Theorem tri_account_tables_k input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
reached QG.entry_call start root scope ->reached root scope(Yi guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->YGF root scope(fun u=>RM u/\RO u/\frozen owns bs s u) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YMa input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns bs s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycm u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(Yhg u v bs tx msg fence first owns E B)(frozen_frame owns bs s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(Ytw u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yio s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(tri_optional_account_tables root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Y3i input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true s tx key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Cs.
destruct(Yd9T input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite Yv1 in Run1.
assert(R0:reached(Yi guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqz Ygj panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yv1;exact(reached_root _ _)).
destruct(YKa _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(account_key_phase_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(YfaB input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
Theorem YNN input ctxt initial k en z ret lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->YeW en bs key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D start At U P Run Low N(Lx& (owns&Rt&Res) &Ox)RM Sponge key Kp Kb Ka Sp SpLo SpRec.
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst initial D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YqH en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yi guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y3i input ctxt initial k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp A ltac:(lia)U P Run Low)).
pose proof RM as(hp0&old&fresh&warm&H0&Al0&Hi0&BsTx&TxF&Fence&Msg&First&_).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YB b len a ->memory z a=memory en a).
{ intros b len a Ob Mb Cw;apply Fz;split;[unfold YB in Cw;lia|exists b,len;split;[left;exact Ob|exact Cw]]. }
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r/\YBU en p r).
{ intros p r[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(YeM en ev rec Act))).
- destruct(YlG _ _ _ _ _ N p r I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YeM en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yj en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite T in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&E);lia. }
destruct(YRg en ev rec tail Px)as(hp&Hp).
 
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Ys7 en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKR en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
split.
- apply(Yfa7 en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low A;exact(YfaC en z low ret(proj1 Men)A Run).
+intros a A;destruct(YyH en ev rec hp a(YeM en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*destruct(YJH en ev rec hp a(YeM en ev rec Act)Fe Hp A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yj en p 136=panSem.Word tab)by(unfold Yj in*;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YBY en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
 
Lemma Yf5 {F}(s:state 64 F)bs tx key:YbZ s bs tx ->Yd6 s bs tx key ->account_key_phase true s tx key/\YeW s bs key.
Proof.
intros(Ar&Bi)[(Hi&Fit)|(Ha&Hb)];split.
- left;exact(conj Ar(conj Hi Fit)).
- left;exact(conj Bi(conj Hi Fit)).
- right;exact Ha.
- right;exact Hb.
Qed.
End Qjh.
Module Qij.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import QbH Qmd QvU QT Qag Qav QUe Qax QaT Qaj QcG Qa7 Qaww Qbi Qbj QaZ Qcd QcU QQ Qab Qaf Qao QJ QfC QaS QbE QbC Qaa Q8D Qjg QN QG Qj1 QeL Qda Qae Qam Qay Qau Qanm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YfaD(p:prog 64):=match p with|panLang.Call(Some(Some(Global,k),None))f _=>bool_decide(k=strlit "ws" /\f=strlit "alloc")
|_=>false end.
Example ws_key_marks:forallb(YaG YfaD Y1E)(functions guestAst)=true/\
forallb(YaG YfaD writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfaE {F}(s t u:state 64 F)p:mapped s ->Y8 s ->evaluate(YQK,s)=(None,t) ->reached YEj t p u ->YfaD p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeL7 s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yal _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ynf YEj t(w2n key+128)Ct _ YfaD(proj2 ws_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YfaF {F} p q(e u:state 64 F)target:code e=Yh ->excludes_site YfaD Y1E p=true ->YfaD target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 ws_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma YfaG {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YfaD Y1E a&&arena_check Yy6 a)xs=true ->mapped e ->Y8 e ->YfaD p=true ->reached(YPS xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\
FLOOKUP(globals(YSp e(List.app xs[YQK])))Yef=Some(ValWord key) /\
FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YfaF YQK YEj e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YfaE e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YSp;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YfaF a(YPS rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YQ _ _ _ _ Run M)(Yv9 Yy6 YIE _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YSp;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem YfaH {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YfaD p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y5I start))Yef=Some(ValWord key) /\
FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf3(YPS Y7M))en p u)in Tail.
destruct(YfaF Yf3 _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YfaG Y7M mid u p ltac:(vm_compute;reflexivity)(YQ _ _ _ _ Mem M)(Yx1 en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y5I,YSp;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Import SourceSemantics.
Import Ast.
Import Parameters.
Local Transparent Yh.
Example ws_pointer_after_init:forallb(Qag.entry_ok(strlit "ws")Ydm)(functions guestAst)=true/\keeps_key(strlit "ws")Ydm Yeo=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfaI input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->exists kb ws,FLOOKUP(globals st)Yef=Some(ValWord kb) /\
FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws) /\w2n kb+128<=w2n ws.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D). }
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:Yeo<>discard "state_init" YGK)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YP _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkH _ _ _ _ Returned). }
destruct(Yduk(set_locals ls(dec_clock pre))last v(path_mapped _ _ _ _ M At) (YbL0 input ctxt s0 k D _ At)Run)as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
assert(Alloc:reached QG.entry_call start(Yls(strlit "ws")40)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct(YfaH start _(Yls(strlit "ws")40)M(Yae _ _ _ D)eq_refl Alloc)as(kb&_&_&_&Key&base&H&BoundKey&_).
unfold Yo in Incoming;rewrite Incoming in H;injection H as<-.
exists kb,ws;split;[|exact(conj(proj1 Own)BoundKey)].
change(FLOOKUP(globals last)Yef=Some(ValWord kb)).
rewrite(Yar _ _(proj1(proj2(proj2 evm_startup_checks))) (Yi guestFn_state_init,set_locals ls(dec_clock pre)) (proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run).
exact Key.
Qed.
Theorem YfaJ input ctxt s0 k sys p s kb ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys p s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n kb+128<=w2n ws.
Proof.
intros D start Root Path Key World.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ Reach)as Cs.
pose proof(Yn _ _ _ _ _ _ From Path)as Site.
destruct(YfaI input ctxt s0 k st D Reach)as(key&world&Key' &World' &Room).
rewrite(proj2(Yal _ _(proj1(proj2(proj2 evm_startup_checks)))Yeo st p s Cs eq_refl Site)),Key' in Key.
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st p s Cs(proj2 ws_pointer_after_init)Site)),World' in World.
injection Key as<-;injection World as<-;exact Room.
Qed.
End Qij.
Module QbEb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qau Qad Qaw Qa0x Qpc Qay QJO QrU Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QT Qa15 Qak QZ QaL QaG Q6K Qa16 Q78.
Import Ast.
Import Parameters.
Import QaY Qa1B Qa1A Qa0b QbJ Qa1I Qa1E Qa18 Qa0Z Qa0X QnG Qa0Y Qa0 QfN Qa1J Qa1D Q6K Qa10 Qa19 Qa1Y Qau QfT QcJ QiY Qa7M Qa7O Qa7F QaNL Qa7P QaNM Qa0y QaNN QlD QaS Qa3M QbH Qdk QZ Qae.
Import alignment.
Import QaNO Qip Qf4.
Theorem YfaK {F} (s t:state 64 F)hp fp sp v:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(Yi guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->exists stop,Yo t stop/\ aligned 3 stop/\ w2n hp<=w2n stop<=scratchStart.
Proof.
intros M P O E.
destruct(YcQj s t hp fp sp v M P O E)as(stop&Ptr&Bound).
exists stop;split;[exact Ptr|split;[|exact Bound]].
assert(Global:YER(globals t));[|destruct Global as(other&Eq&Al);rewrite Ptr in Eq;now injection Eq as<-].
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&empty&z&u&Args&L&Run&Rest& ->).
rewrite(proj1 M)in L.
assert(Pre:QrU.framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(YaFi _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y38 _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _<-.
exists hp;split;[destruct Post as(_&_& (Hz&_) &_);exact Hz|exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))].
- destruct(Ybb _ _ _ _ _ _ _ _ DB)as(vs1&pc1&ls1&rt1&r&looked&u1&A1&L1&R1&Next& ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(YaFk _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1&O1&P1&Below&High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ybb _ _ _ _ _ _ _ _ Decode)as(vs2&pc2&ls2&rt2&nd&parsed&u2&A2&L2&R2&Cache& ->).
assert(D:FLOOKUP Yh(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yi guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(YcQi:=entry)in R2 end.
destruct(Yadi YcQi parsed hp fp sp _ M1 P1 O1 R2)as(h&Pt&Ot).
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Al:YER(globals start)).
{ exists h;split;[exact(proj1 Pt)|destruct Ot as(_&_&_&_&_&A&_);exact A]. }
assert(Env:@YsC YER F Ybcc).
{ exact(YoE Yqn(@YsC YER F)
(@YCP YER Y82 F)_ _ YbkA). }
exact(YpQ _ Y82 _ Env(Seq YcQf(panLang.Return(Var Local(strlit "nd"))))eq_refl start u2 _(YQ _ YcQi _ _ R2 M1)Al Cache Logic.I).
Qed.
End QbEb.
Module QbEc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm.
Import QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
 
Import QES QmI.
Import QN QQ SiteTracker QJ Qao QU QaI QtH QgU QA1 QaD Qad Qaw QeA Qbb QaZ Qi6 QdI QbB Qbe Qah QEY Qi5 Qjq Qj0 Qeq QtW Qd0 QcA QzJ QZ QlJ.
Import alignment.
Import Qd6 Qcd QpB QfH QaP QeA Qan Qsq QeU Qih QnV Qmg Qay Qak QhK Qbb Qbe QES QLr Qbd QBQ.
Import QCy QGZ QGc QAS Qn6 Qb5 Qby QaA Qap QlP Qax Qbr QIS QzE QN FirstDirectRows QgH QaW QaQ Qar Qa6 Qbv QaD.
Open Scope N_scope.
Import QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR QmI QZ Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4 Qxm.
Import QEY Qac QaA QbF Qcm Qbs QaR Qb9.
Import QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QaB QDo QNa QAu QHH QyJ QNo QGS QOu Qa9 QaH QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QBg QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QazR QazQ QMj Qaq Qd6 Qbh Qcp QiN Qsq QaI QkZ QaD QQ.
Import QQj QQW QO9 QxL Qas QajH QeQ Qoy Qb0M Qlx Qb9D Qaxs QcF QdB QnQ QOK Qb9E Qb4z QazS Qb0L Qag QtA Qci QcR QaNN QbEb Qaxo.
Local Opaque Yh guestAst evaluate.
Section CacheKeep.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64)
(rn:word 64)(prior L:list table_instance)(hp:word 64)(old fresh warm:list table_instance)(stop:word 64).
Let G:=L++(old++fresh)++warm.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis W:Yeuw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm.
Hypothesis Pt:Yo t stop.
Hypothesis At:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yz.
Hypothesis Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Hypothesis Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts").
Hypothesis Kj:FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Hypothesis Kl:FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal").
Hypothesis Kc:FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap").
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall b len x,Yeux bs tx log fence first G b len ->YB b len x ->memory t x=memory s x.
Lemma YfaL b len:Yeux bs tx log fence first G b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
pose proof W as(N&Cap&D&Tg&Lay&O&E&Cv).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
intros[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&Iq&Sg)]]]].
- exact(Bnd bs 80 ltac:(unfold YS,Yah,Ydo,Ybq;left;left;left;split;reflexivity)).
- exact(Bnd tx 72 ltac:(unfold YS,Yah,Ydo,Ybq;left;right;split;reflexivity)).
- exact(Bnd fence(w2n first-w2n fence)ltac:(unfold YS,Yah,Ydo,Ybq;right;split;reflexivity)).
- exact(Bnd log YJ ltac:(unfold YS,Yah,Ydo,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity)).
- destruct(proj1(proj1 Gr q Iq))as(Bq&Wq&Wide&Rep);exact(Ycw s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
Lemma YfaM:Yeuw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop old fresh warm.
Proof.
pose proof W as(N&Cap&D&Tg&Lay&O&E&Cv).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(KG:forall q b len x,List.In q G ->YZ q b len ->YB b len x ->memory t x=memory s x).
{ intros q b len x Iq Sg C;exact(Keep b len x(or_intror(or_intror(or_intror(or_intror(ex_intro _ q(conj Iq Sg))))))C). }
assert(Kfix:forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/(b=log/\len=YJ)) ->YB b len x ->memory t x=memory s x).
{ intros b len x Rg C;apply(Keep b len x);[|exact C].
destruct Rg as[E0|[E0|[E0|E0]]];[left;exact E0|right;left;exact E0|right;right;left;exact E0|right;right;right;left;exact E0]. }
destruct(Yeuy s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L stop Lay Gr Ne Pt At Span Gbs Gts Dom Byt
ltac:(intros b len x Rg C;destruct Rg as[E0|[E0|[E0|(q&Iq&Sg)]]];
[exact(Kfix b len x(or_introl E0)C)|exact(Kfix b len x(or_intror(or_introl E0))C)|exact(Kfix b len x(or_intror(or_intror(or_introl E0)))C)|exact(KG q b len x Iq Sg C)]))as(Lay' &E').
apply(Yeuz s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp stop prior L H Pt At Span Dom Byt)with(rn:=rn)(o2:=old)(f2:=fresh)(w2:=warm);
[| | |exact N|exact Cap|exact D|exact Tg|exact(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))|exact O|exact Cv|exact Lay'|exact E'
|exact Kj|exact Kl|exact Kc|exact Gbs|exact Gts|exact Before|exact After].
- intros a[C|[C|[C|C]]].
+exact(Kfix bs 80 a(or_introl(conj eq_refl eq_refl))C).
+exact(Kfix tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C).
+apply(Kfix fence(w2n first-w2n fence)a(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YB in*;lia.
+exact(Kfix log YJ a(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))C).
- intros off q b len a Io Gc Trq Sg C.
apply(KG q b len a);[apply in_or_app;right;exact(Yedm s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off q Lay
ltac:(cbn in Io|-*;tauto)Gc(proj1 Trq))|exact Sg|exact C].
- intros outer rws q b len a Reg Id Dir Iq Sg C.
pose proof Dir as(_&Slot&_&_&H0&_&_&_&Sd&_).
pose proof(Yc3 s hp _ H H0)as E0;subst.
destruct Sd as(TrO&_&Rws&_).
destruct Iq as[->|Iq].
+apply(KG outer b len a);[apply in_or_app;right;exact(Yedm s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO))|exact Sg|exact C].
+destruct(Rws q Iq)as(Trq& (Wq&_) &_&_).
assert(Rgq:Yf8 prior(Yx q))by(apply Reg;exists q;auto).
destruct(Cv _ Rgq)as(q' &Iq' &Eq').
assert(Iq'G:List.In q' G)by(apply in_or_app;left;exact Iq').
pose proof(Ya8 s hp hp q q'(proj1 Trq)(proj1(proj1 Gr q' Iq'G))(eq_sym Eq'))as Eqq;subst q'.
exact(KG q b len a Iq'G Sg C).
Qed.
End CacheKeep.
Fixpoint dcone_of(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>dcone_of k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qci.callees(YnD f))a)acc acc)end.
 
End QbEc.
Module QbEd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm.
Import QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
 
Import QES QmI.
Import QN QQ SiteTracker QJ Qao QU QaI QtH QgU QA1 QaD Qad Qaw QeA Qbb QaZ Qi6 QdI QbB Qbe Qah QEY Qi5 Qjq Qj0 Qeq QtW Qd0 QcA QzJ QZ QlJ.
Import alignment.
Import Qd6 Qcd QpB QfH QaP QeA Qan Qsq QeU Qih QnV Qmg Qay Qak QhK Qbb Qbe QES QLr Qbd QBQ.
Import QCy QGZ QGc QAS Qn6 Qb5 Qby QaA Qap QlP Qax Qbr QIS QzE QN FirstDirectRows QgH QaW QaQ Qar Qa6 Qbv QaD.
Open Scope N_scope.
Import QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI QZ Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4 Qxm.
Import QEY Qac QaA QbF Qcm Qbs QaR Qb9.
Import QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QaB QDo QNa QAu QHH QyJ QNo QGS QOu Qa9 QaH QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QBg QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QazR QazQ QMj Qaq Qd6 Qbh Qcp QiN Qsq QaI QkZ QaD QQ.
Import QQj QQW QO9 QxL Qas QajH QeQ Qoy Qb0M Qlx Qb9D Qaxs QcF QdB QnQ QOK Qb9E Qb4z QazS Qb0L QbEc Qaxo Qa3.
Local Opaque Yh guestAst evaluate.
Lemma cache_transfer {F}(x y:state 64 F)hp ws item:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->YbX x hp ws item ->YbX y hp ws item.
Proof.
intros E D B(Binding& (Domain&WordAt) &Size&Older&Ready).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
split;[rewrite Gg;exact Binding|split].
- split;[rewrite D;exact Domain|unfold Yj in*;rewrite Mm;exact WordAt].
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfL x y hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)Width eq_refl D B _).
intros b len a _ _;rewrite Mm;reflexivity.
Qed.
Import QFU QQ QZ QaH Qfb QanC FirstDirectRows Qah QaB Qhv Qnq Qau QaU QcR.
Lemma ws_slot_eval {F}(e:state 64 F)hp ws item:YbX e hp ws item ->eval e(panLang.Load One(Op asm.Add[Var Global(strlit "ws");panLang.Const(n2w 32)]))=Some(ValWord(Yx item)).
Proof.
intros(Binding& (Domain&WordAt) &_).
cbn. rewrite Binding. cbn.
assert(Z:(n2w 32+n2w 0)%w=(n2w 32:word 64))by(vm_compute;reflexivity). rewrite Z.
unfold Yj in WordAt. destruct(classical_dec _)as[_|No];[rewrite WordAt;reflexivity|exfalso;exact(No Domain)].
Qed.
Example trie_tables:FLOOKUP Yh(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yi guestFn_decode_witness_to_mpt,One)) /\
FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)) /\
arithmetic_reader 8(strlit "htab_get")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
End QbEd.
Module QcI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QY QT Qag QU Qax QbEd QZ QQ Qah Qoy QaI QN Qaq Qas QnQ Qne Qae Qa3 Qad QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import alignment.
 
Definition YnZ ws item b n:=
(b=ws/\n=40) \/YZ item b n.
Definition YaC {F}(s:state 64 F)ws item:=exists hp,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
sourceBase<=w2n ws/\YbX s hp ws item.
Lemma Yqc {F}(s t:state 64 F)ws item:YaC s ws item ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YaC t ws item.
Proof.
intros(hp&H&A&Cap&Low&Ready)E D B.
exists hp;split;[unfold Yo;rewrite(f_equal snd E:globals t=globals s);exact H|].
exact(conj A(conj Cap(conj Low(cache_transfer s t hp ws item E D B Ready)))).
Qed.
Lemma Yk3 {F}(s:state 64 F)hp ws item:sourceBase<=w2n ws ->YbX s hp ws item ->forall b len,YnZ ws item b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros Low(_&_&_&Earlier&Base&Width&Wide&Contents).
pose proof(Yhi s hp _ _ _ _ Contents Base Wide)as Bounds.
intros b len[(-> & ->)|Seg];[|exact(Bounds b len Seg)].
destruct(Bounds(Yx item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Room).
unfold sourceBase in Low;lia.
Qed.
Lemma Yiz {F}(s t:state 64 F)hp stop ws item:YbX s hp ws item ->w2n hp<=w2n stop ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,YnZ ws item b len ->YB b len a ->memory t a=memory s a) ->YbX t stop ws item.
Proof.
intros(Binding& (Domain&WordAt) &Size&Older&Base&Width&Wide&Contents)Grow G D B Keep.
split;[now rewrite G|split].
- split;[now rewrite D|unfold Yj in*;rewrite(Keep ws 40 _(or_introl(conj eq_refl eq_refl)));[exact WordAt|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt(Yx item));lia);lia.
- split;[exact Size|split;[exact Older|]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfL s t hp stop _ _ _(table_lanes item)_ Contents Grow Width eq_refl D B _).
intros b len a Seg C;exact(Keep b len a(or_intror Seg)C).
Qed.
Local Example setter_ws:keeps_key(strlit "ws")Ynm(Yi guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfaN {F}(s t:state 64 F)hp ws item r key value ret:YaC s ws item ->Yo s hp ->Ybd s hp r ->Yaw(YnZ ws item)r ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaC t ws item.
Proof.
intros(h&H&A&Cap&Low&Cache)Ptr Ready Apart M T K V Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YoX s t hp ret M Ptr A Cap Run)as(_&stop&P&Al&Grow&Lim).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|split;[exact Low|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yiz s t hp stop ws item Cache Grow _ D B _).
- exact(Yar _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a R C;destruct(Yk3 s hp ws item Low Cache b len R)as(L&Size&Fit).
exact(Ykr s t hp r key value ret Ready Ptr Cap M T K V Run b len a L Size Fit(proj1(Yfk _ _)Apart b len R)C).
Qed.
End QcI.
Module QbEe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Qaar Qe0 Qbu QDU Qbn QdN QaU QeF QKl Qao.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qbe Qah QcD QdN Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf Qe0 QhU Qak QkZ Qaaq QiY QaG.
Import QOP.
Section Restore.
Context {F:Type}(P:state 64 F->Prop).
Hypothesis transport:forall(s t:state 64 F),memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(List.map strlit["cur_cont";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->P s ->P t.
End Restore.
End QbEe.
Module QbEf.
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
Import QT QN QJ Qaf Qaa QQ QY QZ QU Qab Qae Qad QdY QbEe Qaar QcR QzI Qkt Qfh Qa3 Qaq QvT QiF QdT Qfb QaU Qbu Qao QiA Qbh QaI QaV Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YfaO {F}(s t:state 64 F)hp row ret a:Ybd s hp row ->w2n hp<=w2n Yz ->panSem.code s=Yh ->Ya s(strlit "t")(Yx row) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Limit C T Run High;apply(YvN s t row hp ret Ready C T Run).
intros(b&n&Seg&L&H);destruct Ready as(Base&Width&Wide&Contents).
pose proof(Ycw s hp _ _ _ _ Contents Base Wide b n Seg)as(_&_&Bound);lia.
Qed.
End QbEf.
Module QbEg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QbEf Qb00 QU QaD QQ Qa9 Qab Qac QJ QzI QEY QaI QTW QN Qas QaQ Qae QaW Qad.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
 
Lemma YfaP {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value(Map:mapped start)
(Layout:Yao s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros V Visit Run a High.
destruct(YeXL root start s t bs pl rows n bo arr tx log builder msg fence first
tab key value ret Map Layout Before After Log Cap T K V Visit Run)as(en&last&v&Seen&Eval&End&Live&Table&Key&Value&Old&Older).
destruct(YyY en bs pl rows n bo arr tx log builder msg fence first
spec tab Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field))as(hp&row&Hp&Hi&Address&_&Ready&_).
subst tab;change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YLl en last hp row key value v Ready Hp Hi(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
Lemma YfaQ {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret(Map:mapped start)
(Layout:Yao s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Visit Run a High.
destruct(Yecy root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&Older)].
- exact(f_equal(fun z=>fst z a)Early).
- destruct(YyY en bs pl rows n bo arr tx log builder msg fence first
spec tab Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field))as(hp&row&Hp&Hi&Address&_&Ready&_).
subst tab;change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YfaO en last hp row v a Ready Hi(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Older a High).
Qed.
End QbEg.
Module QbEh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbEg Qsq QIS FirstDirectRows Qh2 QvT QiF QJ QT QQ QaI QaQ QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example journal_parameters:sget(QiF.params(strlit "jset"))(strlit "key")=Some One/\
sget(QiF.params(strlit "jset"))(strlit "value")=Some One/\
sget(QiF.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfaR {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:YeXd u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run.
destruct(YeXY u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YhM u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIS.YeXa)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(YfaP _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIS.YeXb)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(YfaQ _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run).
Qed.
End QbEh.
Module QbEi.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YfaS {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yi guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(YeXf e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeH g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcD u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(YfaR u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret
Owner Before After Kind Enter Run).
Qed.
End QbEi.
Module QbEj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import QbEi Qvl Qay Qamr QaC.
Import ListNotations.
Lemma YwB {F} root(e s t:state 64 F)k sh f args q ret:lreach root e(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists b ls rt val z last,QJ.entry_call s f args b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
lreach root e q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\
t=YcQ s last k.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:D;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Body;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Run;injection E as<- <-.
assert(En:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,last;split;[exact En|split;[exact Body|]].
split;[eapply lrs;[exact L|eapply l_cont;eassumption]|auto].
Qed.
Definition YAj:=Yi guestFn_set_transient_storage.
Definition YfaT {F}(e:state 64 F):=forall u t g args ret,lreach YAj e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Lemma YfaU {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->YfaT e.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
exact(YfaS e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I).
Qed.
End QbEj.
Module QbEk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import QbEi Qvl Qay Qamr QaC.
Import ListNotations.
Import QbEj Qab Qav4 QLr QdI Qad QzI Qh2 QvT QCy FirstDirectRows Qap Qb5 Qar.
Local Example mark_shapes:sget(QiF.params(strlit "htab_set"))(strlit "key")=Some One/\
sget(QiF.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfaV {F}(x z:state 64 F)args b ls rt v lo buf:mapped x ->QJ.entry_call x(strlit "htab_set")args b ls rt ->QLr.builder_table_at(set_locals ls(dec_clock x))lo buf ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M En(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&o&row&tab&R&Member&Slot&T&_)Run.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qvl.YeZ0)as ->.
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct(YeGN _ bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)as(hp&r&H&Limit& <- &Ready&_).
exact(YLl _ z hp r key value v Ready H Limit M T K V Run).
Qed.
 
Lemma YfaW {F}(s t:state 64 F)sk inputs args tail ret lo buf:let call:=panLang.Call(Some(None,None))(strlit "htab_set")args in
let root:=DecCall(strlit "k")One(strlit "sk_make")inputs(Seq call tail)in
mapped s ->FLOOKUP(globals s)sk_key=Some(ValWord sk) ->w2n sk+52<=scratchStart ->
(forall x b ls rt,lreach root s call x ->QJ.entry_call x(strlit "htab_set")args b ls rt ->QLr.builder_table_at(set_locals ls(dec_clock x))lo buf) ->evaluate(root,s)=(Some(panSem.Return ret),t) ->exists mid last,lreach root s tail mid/\evaluate(tail,mid)=(Some(panSem.Return ret),last) /\
memory t=memory last/\ (forall a,scratchStart<=w2n a ->memory mid a=memory s a).
Proof.
intros call root M Sk Fit Ready Run.
destruct(YwB root s s t _ _ _ _ _ ret(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&L&Post& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YDa)as ->.
destruct(Yjw(set_locals ls(dec_clock s))z sk v(proj1 M)Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Body)as(_&Words).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in*.
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|]]].
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbE _ _ x mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
assert(Enter:QJ.entry_call x(strlit "htab_set")args b2 ls2 rt2).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Mark))). }
intros a High;exact(eq_trans(YfaV x y args b2 ls2 rt2 rv lo buf Mx Enter(Ready _ _ _ _ Site Enter)E a High)
(Words a(or_intror(N.le_trans _ _ _ Fit High)))).
Qed.
Theorem YfaX {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->Ybg s ev msg ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->evaluate(Yi guestFn_warm_storage_key,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M R Ev Fr Links Sk Order Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;destruct Order;lia).
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(YfaW s t _ _ _ _ ret(Ypr builder)(Yp6 builder tx)M Sk Fit
ltac:(intros x b ls rt Site En;exact(YeYE s x _ _ _ b ls rt ev bs pl rows n bo arr tx log builder msg fence first _ _
M R Ev Fr Links Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)En))Run)as(mid&last&_&End&Same&High).
rewrite Same,(proj1(YeZ1 _ _ _ _ End));exact High.
Qed.
End QbEk.
Module QbEl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import QbEi Qvl Qay Qamr QaC.
Import ListNotations.
Import QbEj Qab Qav4 QLr QdI Qad QzI Qh2 QvT QCy FirstDirectRows Qap Qb5 Qar.
Import Qah QbEk QbBg QdN QhC Qbe Qbn Qaa Qa2 Qg2.
Definition Yfz:=Yi guestFn_get_storage.
Definition YBs:prog 64:=match Yfz with|DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition YfaY f:=f=strlit "record_pre_state_read" \/f=strlit "ws_get_storage".
Definition YfaZ f:=arithmetic_reader 8 f||bool_decide(f=strlit "record_pre_state_read") ||bool_decide(f=strlit "ws_get_storage").
Example storage_read_checked:YeN Yqe YfaZ YBs=true.
Proof. vm_compute;reflexivity. Qed.
 
Definition storage_read_frames {F}(s:state 64 F) (floor:N):=forall site x f args b ls rt z v,lreach Yfz s site x ->YN site f args ->YfaY f ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,floor<=w2n a ->memory z a=memory x a.
Lemma Yfaa {F}(s mid last:state 64 F)floor ret:mapped s ->storage_read_frames s floor ->lreach Yfz s YBs mid ->evaluate(YBs,mid)=(Some(panSem.Return ret),last) ->forall a,floor<=w2n a ->memory last a=memory mid a.
Proof.
intros M Frames Reach Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>forall a,floor<=w2n a ->memory x a=memory mid a).
assert(Same:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(YfJh YBs mid P Same YfaZ _ Mm storage_read_checked
_ last(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow a High.
assert(Full:lreach Yfz s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(Yc2 _ _ _ _(proj1 M)Full)as C.
unfold YfaZ in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/YfaY f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
rewrite<-(H a High).
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:YeH f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
exact(Frames site x f args b ls rt z v Full Here Writer En Body a High).
Qed.
Theorem Yfab {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->scratchStart<=floor ->storage_read_frames s floor ->evaluate(Yfz,s)=(Some(panSem.Return ret),t) ->forall a,floor<=w2n a ->memory t a=memory s a.
Proof.
intros M R Sk Order Low Frames Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;destruct Order;lia).
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YfaW s t _ _ _ _ ret(Ypr builder)(Yp6 builder tx)M Sk Fit
ltac:(intros x b ls rt Site En;exact(YeXw s x _ _ _ b ls rt bs pl rows n bo arr tx log builder msg fence first _ _
M R Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)En))Run)as(mid&last&Site&End&Same&High).
intros a A;rewrite Same,(Yfaa s mid last floor ret M Frames Site End a A).
exact(High a(N.le_trans _ _ _ Low A)).
Qed.
End QbEl.
Module QZ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qbe QcI QbEl Qbd QY QT QU Qhv QdI FirstDirectRows Qb9C QzE Qvl QZ Qh2 Qd6 QQ Qa6 Qbb Qab Qj0 QiF Qao Qah Ql7 Qoy Qjq Qbh QaI QN Qaq Qas QnQ QvT SiteTracker Qaz Qbv QaQ Qae Qfv Qbq Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import alignment.
Section Cache.
Variables(ws:word 64)(item:table_instance).
Definition Yfac old fresh:=forall r,List.In r(old++fresh) ->Yaw(YnZ ws item)r.
Definition Yfad {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=YaC s ws item/\
exists hp old fresh warm,Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
Yfac old fresh.
Definition Yfae {F}(s:state 64 F):=YaC s ws item/\
exists hp bs q,Yaw(YnZ ws item)q/\Yo s hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
Yj s bs 72=Word(Yx q) /\table_stride q=24/\Ybd s hp q.
Lemma Yfaf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yfad s bs pl rows n bo arr tx log builder msg fence first ->Yj s tx 24=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yfae t.
Proof.
intros(Cache&hp&old&fresh&warm& (H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Sep)Slot M T K V Run.
destruct(Ybn _ _ _ _ YaF Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
destruct(Ybn _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))as(us&r&vs&Er& (_&Cell) &_).
change(Yj s tx 24=Word(Yx r))in Cell;rewrite Cell in Slot;injection Slot as<-.
change(Yj s bs 72=Word(Yx q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yx r<>Yx q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite<-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready&Apart).
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
destruct(YoX s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
split;[exact(YfaN s t hp ws item r key value ret Cache H Ready(Sep r(in_or_app _ _ _(or_intror Ir)))M T K V Run)|].
exists stop,bs,q;split;[exact(Sep q(in_or_app _ _ _(or_introl Iq)))|].
split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")Yw1));exact Bs|].
pose proof(Ykr s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A&B&C).
unfold Yj in*;rewrite(Keep bs 80 _ A B C(proj1(Yfk _ _)Apart bs 80 Own));[exact Field|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YlA s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(Ycw s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(Yfk _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.
Local Example mark_shapes:sget(QiF.params(strlit "htab_set"))(strlit "key")=Some One/\
sget(QiF.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfag {F}(s t:state 64 F):Yfae s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yfae t.
Proof.
intros(Cache&hp&bs&q&Sep&H&L&B&G&Str&Low&Width&Wide&Rep)Mem Gl D End.
split;[apply(Yqc s t ws item Cache);[unfold Yy;now rewrite Mem,Gl|exact D|exact End]|].
exists hp,bs,q;split;[exact Sep|];unfold Yo,Yj in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(YlA s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.
Lemma Yfah {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped x ->Yfad x bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yf5Q,x)=(None,z) ->Yfae z.
Proof.
intros M R Run.
pose proof R as(Cache&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeXr x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qvl.YeZ0)as ->.
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
assert(R':Yfad(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact(Yqc x(set_locals ls(dec_clock x))ws item Cache eq_refl eq_refl eq_refl)|].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Cap&_).
exact(YqZ x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout P Al(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
refine(Yfag y(set_locals(locals x)y) (Yfaf(set_locals ls(dec_clock x))y bs pl rows n bo arr tx log builder msg fence first tab key value v
R' Slot M T K V Body)eq_refl eq_refl eq_refl eq_refl).
Qed.
Lemma Yfai {F}(x z:state 64 F)v:mapped x ->Yfae x ->evaluate(Yi guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->YaC z ws item.
Proof.
intros M(Cache&hp&bs&q&Sep&H&L&Bs&Cell&Str&Ready)Run.
cbn[Yi guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
destruct(YeZ1 _ _ _ _ End)as(Mem&Gl&Dom&Byte&_).
apply(Yqc mid z ws item);[|unfold Yy;now rewrite Mem,Gl|exact Dom|exact Byte].
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeXr x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qvl.YeZ0)as ->.
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybd(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(YlA x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
refine(Yqc y(set_locals(locals x)y)ws item _ eq_refl eq_refl eq_refl).
exact(YfaN(set_locals ls(dec_clock x))y hp ws item q key value rv(Yqc x(set_locals ls(dec_clock x))ws item Cache eq_refl eq_refl eq_refl)H R Sep M T K V Body).
Qed.
Lemma Yfaj {F}(x y:state 64 F)p:code x=Yh ->Yfae x ->YlJ(arithmetic_reader 8)p=true ->evaluate(p,x)=(None,y) ->code y=Yh/\Yfae y.
Proof.
intros C Ready Check Run.
pose proof(Yf7 _(YbV 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(Yfag x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma Yfak {F}(x y:state 64 F)dst args:code x=Yh ->Yfae x ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->code y=Yh/\Yfae y.
Proof.
intros C Ready Run.
destruct(Yrh _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(YbV 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(Yfag x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
End Cache.
Definition Yfal ws item bs:=forall b len,YnZ ws item b len ->YV b len(YE bs)64.
Lemma Yfam {F}(x y:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first:Yfad ws item x bs pl rows n bo arr tx log builder msg fence first ->Yfal ws item bs ->Yak bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->YdH x y(w2n(YE bs))52 ->Yfad ws item y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &hp&old&fresh&warm&Layout&Sep)Clear(Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yo;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(Yiz x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);unfold YB,YV in*;apply W;lia.
- exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yo y hp)by(unfold Yo;rewrite G;exact P).
refine(YqZ x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout
Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YB in C;try lia.
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold YV in Away;lia.
Qed.
Theorem Yfan {F}(s y:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first p args:mapped s ->Yfal ws item bs ->Yfad ws item s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->lreach Yfz s p y ->YN p(strlit "ws_get_storage")args ->YaC y ws item.
Proof.
intros M Clear R Sk Order L Here.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as My.
cbn[Yfz Yi guestFn_get_storage body]in L.
apply YgU in L;destruct L as[[E0 _]|(b&ls&rt&v&z&En&Body&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YDa)as ->.
destruct(Yjw(set_locals ls(dec_clock s))z(YE bs)v(proj1 M)Sk
ltac:(pose proof(w2n_lt tx);destruct Order;lia)Body)as(Gkey&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dkey&_&Bkey&_).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(Yfam s x ws item bs pl rows n bo arr tx log builder msg fence first R Clear Order
Gkey Dkey Bkey Words)as Rx.
assert(Mx:mapped x)by exact(YQ _ _ _ _ Body M).
apply YeD in L;destruct L as[[E0 _]|[L|(u&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YmK;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(Yfah ws item x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(YQ _ _ _ _ Mark Mx))as Cu.
apply YgU in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(Yfag ws item u x2 U Me Gl D B)as U2.
change(code x2=Yh)in C.
do 3(apply YeD in L;destruct L as[[E0 _]|[L|(next&Run&L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply YmK;[|exact L|exact Here];vm_compute;reflexivity|match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(Yfak ws item _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(Yfaj ws item _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
apply YeD in L;destruct L as[[E0 _]|[L|(after&Mark2&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YmK;[|exact L|exact Here];vm_compute;reflexivity. }
apply YgU in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
2:{ exfalso;eapply YmK;[|exact Last|exact Here];vm_compute;reflexivity. }
destruct(call_none _ _ x2 after Mark2)as(b3&ls3&rt3&rv&fin&En3&E& ->).
assert(Fn:FLOOKUP Yh(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yi guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En3 Fn)as ->.
assert(M2:mapped x2).
{ split;[exact C|].
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_).
exact(eq_trans(eq_sym(Dom:memaddrs fin=memaddrs x2))(proj2 My)). }
refine(Yqc fin(set_locals(locals x2)fin)ws item _ eq_refl eq_refl eq_refl).
exact(Yfai ws item(set_locals ls3(dec_clock x2))fin rv M2(Yfag ws item x2(set_locals ls3(dec_clock x2))U2 eq_refl eq_refl eq_refl eq_refl)E).
Qed.
End QZ4.
Module Qjp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QZ4 QcI Qbd QcK QT QU Qd6 QQ Qa6 Qa9 QPm Ql7 Qoy Qb8E Qbh QaI QN Qaq Qas QnQ Qaz Qae Qbq QaW Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import alignment.
 
Theorem Yfao {F}(s t:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YaC s ws item ->Yfac ws item old fresh ->List.In r warm ->Yaw(YnZ ws item)r ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yfad ws item t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Cache Sep In Apart M T K V Run Post.
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(Items r R)as(Ready&Regions).
split;[exact(YfaN s t hp ws item r key value ret Cache H Ready Apart M T K V Run)|].
destruct Post as(stop&olds&freshs&warms&Layout).
pose proof Layout as(P&_&_&_&_&_&_&_&_&_&Bl' &Tx' &_&Gr&_).
exists stop,olds,freshs,warms;split;[exact Layout|].
destruct(YoX s t hp ret M H Al Lim Run)as(_&stop' &Pt&_&Grow&_).
unfold Yo in Pt,P;rewrite P in Pt;injection Pt as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(Ykr s t hp r key value ret Ready H Lim M T K V Run)as Keep.
assert(Words:forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len O a C;destruct(Bounds b len O)as(L&Size&Fit).
exact(Keep b len a L Size Fit(proj1(Yfk _ _)Regions b len O)C). }
assert(Ready':forall q,List.In q(old++fresh) ->Ybd t stop q).
{ intros q I.
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(YlA s t hp stop _ _ _(table_lanes q)_ Rep Grow Width eq_refl D B _).
intros b len cell S C.
destruct(Ycw s hp _ _ _ _ Rep Low Wide b len S)as(L&Len&Top).
assert(Ne:Yx r<>Yx q)by(intro Eq;exact(Yf2W _ _ q r ND I In(eq_sym Eq))).
exact(Keep b len cell L Len Top(proj1(Yfk _ _)(Pairs r q R Q Ne)b len S)C). }
assert(Bl2:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|exact(Words bs 80 ltac:(left;left;left;auto))]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tx2:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|exact(Words tx 72 ltac:(left;right;auto))]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Final:forall q,List.In q(olds++freshs) ->Ybd t stop q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))).
rewrite<-(Yvz t stop stop bs _ old olds Bl2 Bl'
(fun q I=>Ready' q(in_or_app _ _ _(or_introl I)))(fun q I=>Final q(in_or_app _ _ _(or_introl I)))).
rewrite<-(Yvz t stop stop tx _ fresh freshs Tx2 Tx'
(fun q I=>Ready' q(in_or_app _ _ _(or_intror I)))(fun q I=>Final q(in_or_app _ _ _(or_intror I)))).
exact Sep.
Qed.
Definition YbG {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:=YaC s ws item/\Yfal ws item bs/\
(forall b len,YnZ ws item b len ->YV b len kb 32) /\
exists hp old fresh warm,Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
(forall r,List.In r((old++fresh)++warm) ->Yaw(YnZ ws item)r).
Lemma Yfap {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yfad ws item s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(L&_&_&hp&old&fresh&warm&R&A).
split;[exact L|exists hp,old,fresh,warm;split;[exact R|]].
intros q I;apply A;apply in_or_app;now left.
Qed.
Lemma Yfaq {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=w2n Yz ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a) ->YbG y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &Clear&Buf&hp&old&fresh&warm&Layout&Sep)K88 Fit(Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yo;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(Yiz x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);specialize(Buf b len R).
destruct(Yk3 x h ws item Low Ready b len R)as(_&_&End).
unfold YB,YV in*;apply W;lia.
- split;[exact Clear|split;[exact Buf|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yo y hp)by(unfold Yo;rewrite G;exact P).
refine(YqZ x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout
Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a Cell;pose proof(Ytc x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a Cell)as End.
destruct Cell as[C|[C|[C|(r&b&len&I&S&C)]]];unfold YB in C;try solve[apply W;lia].
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away.
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early S)as Before.
unfold YV in Away,Before;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia.
Qed.
End Qjp.
Module QbEm.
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
Import Qxq Qr8 Qt6 Qas.
Open Scope N_scope.
 
Lemma Yfar prior(L:list table_instance):exists keep,forall q,List.In q keep<->List.In q L/\Yf8 prior(Yx q).
Proof.
induction L as[|q L[keep IH]].
- exists nil;cbn;tauto.
- destruct(classic(Yf8 prior(Yx q)))as[H|H].
+exists(q::keep)%list;intro r;cbn;rewrite IH;split.
*intros[<-|R];tauto.
*tauto.
+exists keep;intro r;rewrite IH;cbn;split;[tauto|].
intros([<-|I] &R);tauto.
Qed.
Lemma Yfas {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:YjM s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists L,Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\
(forall q,List.In q L ->lo<=w2n(Yx q) /\
exists prior,Yrx s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\
Yf8 prior(Yx q)).
Proof.
intros(prior&State&Floor).
pose proof State as(rn&rows0&Key&Cap&Dir&Hist&RM&OH&Ext&Cover).
destruct(Yfar prior rows0)as(L&I).
exists L;split.
2:{ intros q InL;apply I in InL as(_&R);split;[exact(Floor _ R)|exists prior;auto]. }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+intros q Hit;exact(Each q(Sub q Hit)).
+intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.
End QbEm.
Module QbEn.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QNe QaI QgT QwN Qr1 Qgl QNG QeI Qaiy Qaj1 Qb9M Qb9I Qb9N QnQ.
Local Opaque guestAst Yh evaluate.
Import QAc Qdk QaS Qb9L QZ9.
Theorem Yfat {scope:prog 64} input ctxt s0 k sys en st last target rv addr lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->Yao st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->w2n fence<=w2n addr ->w2n addr+8<=w2n first ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Low End Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
destruct(Ypq _ _ st last target rv Site(proj1 Ms)Key Run)as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycm st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yl m));rewrite Entry;exact Ms).
pose proof(Yf5y m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YB;lia))as MarkHigh.
destruct(Yf62 m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&_).
assert(G:forall k,List.In k Yw1 ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(Yn _ _ _ _ _ _ Active AtW)as Wsys.
destruct(Ycx3 input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(YaO _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(Initial:YaJ(w2n first)(globals m)).
{ exists hp;split;[change(Yo(Yl m)hp);rewrite Entry;exact Hp|lia]. }
destruct(YpQ _(YsP(w2n first))_(YbVc(w2n first)) (Yi guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)m fin _ Me Initial Mark Logic.I)as(h&H&Bound&Fit).
assert(Hb:Yo before h)by(change(Yo(Yl before)h);rewrite Next;exact H).
pose proof(Yn _ _ _ _ _ _ Root AtW)as All.
assert(W:memory done_ addr=memory before addr).
{ apply(YjW before done_ addr rv(YP _ _(proj1 M)_ _ All));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ h nib addr lower rv D All Hb Fit);assumption||lia. }
change(memory(Yl last)addr=memory(Yl st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yl before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End QbEn.
Module QbEo.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QxH QBY Qb7 Qym QgJ Qbm Qc0 QTi QI7 Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Qaz Q1J QwN Qr1 Qgl QNG QML QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 QnQ.
Local Opaque guestAst Yh evaluate.
Import Qaj8 QajG QZ9 QbEn.
Theorem Yfau {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(YmT(Yi guestFn_get_account_optional))after ->Yao mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->w2n fence<=w2n addr ->w2n addr+8<=w2n first ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YmT(Yi guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Low End Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(YdeB mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YB;lia))as H1.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(Yya _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycm after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(YdeB m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YB;lia))as H2.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yfat input ctxt s0 k sys en z last target v addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Low End Floor U P Time Read)as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End QbEo.
Module QbEp.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QxH QBY Qb7 Qym QgJ Qbm Qc0 QTi QI7 Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Qaz Q1J QwN Qr1 Qgl QNG QML QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 QnQ.
Local Opaque guestAst Yh evaluate.
Import Qaj5 Q9d Q8m.
Theorem Yfav {scope:prog 64} input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->let buf:=YE bs in YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->Yd6 ex bs tx target ->Yl mark=Yl ex ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->YfR after tx buf ->reached scope ex(YmT(Yi guestFn_get_account_optional))after ->evaluate(YmT(Yi guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->YdR result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf(Tables&C&Tx&Bx)Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High&Fit)|(A&B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Ydbt mark after bs pl rows n bo arr tx log builder msg fence first target(Ycm ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y2F ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y6K mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycm ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Ynp ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yya _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycm;[exact Hit|exact Ra]|exact(conj(Yi9 after result _ _ Hit Ca)(YdO after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycm after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydbt m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y2F after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y2E m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi9 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y6K m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Ynp after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Yddi input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycm;[exact Final|exact Rf]|exact(conj(Yi9 last result _ _ Final Cf)(YdO last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(YdcV true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycm ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YKg true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(YdcS mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycm ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YDY ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yya _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycm;[exact Hit|exact Ra]|exact(conj(Yi9 after result _ _ Hit Ca)(YdO after result _ _ Hit(conj(Yddb false after tx target Aa)(Yddc after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycm after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdcV false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YKg false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y2E m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi9 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(YdcS m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YDY after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Yddd input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycm;[exact Final|exact Rf]|exact(conj(Yi9 last result _ _ Final Cf)(YdO last result _ _ Final Ifin))].
}
Qed.
Import Qby QajJ Qyh Qfq Qb9P QbEo QiH.
End QbEp.
Module QbEq.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QhF QeQ Qby Qbh Qcp Qap QTi Qb9M QZ9.
Theorem Yfaw {scope:prog 64} input ctxt s0 k sys dispatch en last lower bs child hp sp a b rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys scope dispatch ->reached scope dispatch after_block_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yo en hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->w2n bs<=w2n(Yx a) ->w2n bs<=w2n(Yx b) ->YH child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YeV en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YeV last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Sp Cap(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run Time.
pose proof(Yn _ _ _ _ _ _ Active Site)as W;pose proof(Yn _ _ _ _ _ _ Sys W)as Root.
destruct(Ycx3 input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(Yx r) ->YaP en hp r ->YaP last hp r).
{ intros r Low R;apply(Yeq en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Rep) &_).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof Lay as((HR&NR&OR) &KL&KN&_).
intros base len addr Seg(Lo&Hi);pose proof(Ycw en hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(YjW en last addr rv(YP _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia)Nib ltac:(lia)ltac:(lia)U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->Yaa(memory last)child f=Yaa(memory en)child f).
{ intros f Fld;unfold Yaa;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base&Width&Wide&Rep) &_).
destruct(Ycw en hp _ _ _ _ Rep Base Wide(Yx a)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
apply(Ye0g input ctxt s0 k en last rv nib _ hp sp lower D Root High Heap Limit Sp);[|exact U|exact P|exact Time|exact Nib|change(w2n hp<=scratchStart)in Limit;lia|exact Run].
destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia. }
unfold YeV;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbEq.
Module QbEr.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QNe QaI QgT QwN Qr1 Qgl QNG QeI Qaiy Qaj1 Qb9M Qb9I Qb9N QnQ.
Local Opaque guestAst Yh evaluate.
Import QAc Qdk QaS Qb9L Quw QajH QwR QhF Qb5 Qap QZ9 QbEq.
Theorem Yfax {scope:prog 64} input ctxt s0 k sys dispatch st last target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys scope dispatch ->reached scope dispatch block_lookup_tail st ->Yao st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->YeV st floor child a b ->Ybg st child msg ->w2n bs<=w2n(Yx a) ->w2n bs<=w2n(Yx b) ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->exists next,YeV last next child a b.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Fr Rows Links LA LB Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Active)Site)as Ms.
destruct(Ypq _ _ st last target rv Site(proj1 Ms)Key Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exists floor;exact(Yiv st last _ _ _ _ Eq Rows).
- pose proof(Ycm st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Ynw st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
destruct(YEA en bs pl rows n bo arr tx log builder msg fence first child floor a b Re(Yiv st en _ _ _ _ Entry Rows)(proj1 Le)(proj2 Le))as(hp&Hp&Al&Hi&Reb).
pose proof(YdD1 en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Re Hp Fr Reb(proj1 Le)(proj2 Le)K Mark)as Rf.
assert(Initial:YaJ(w2n hp)(globals en))by(exists hp;exact(conj Hp(conj(N.le_refl _)Hi))).
destruct(YpQ _(YsP(w2n hp))_(YbVc(w2n hp)) (Yi guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)en fin _ Me Initial Mark Logic.I)as(h&H&Bound&Fit).
assert(Hb:Yo before h)by(change(Yo(Yl before)h);rewrite Next;exact H).
destruct(Yf62 en fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&_).
assert(G:forall k,List.In k Yw1 ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&BG&_).
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold Yw1;cbn[List.map List.In];tauto]).
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Active AtW))as Time;rewrite Read in Time;cbn[snd]in Time.
pose proof(Yfaw input ctxt s0 k sys dispatch before done_ lower bs child h sp a b rv D Sys Active AtW U P(eq_trans(G _(or_introl eq_refl))BG)Hb Fit Floor LA LB Fr S Cap(Yiv fin before _ _ _ _ Next(YdeC fin hp h child a b Rf Bound))Read ltac:(lia))as Done.
exists h;exact(Yiv done_ last _ _ _ _ Exit Done).
Qed.
End QbEr.
Module QbEs.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QxH QBY Qb7 Qym QgJ Qbm Qc0 QTi QI7 Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Qaz Q1J QwN Qr1 Qgl QNG QML QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 QnQ.
Local Opaque guestAst Yh evaluate.
Import Qaj8 Quw QajH QwR QhF Qb5 Qap QZ9 QbEr.
Theorem Yfay {scope:prog 64} input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(YmT(Yi guestFn_get_account_optional))after ->Yao mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(YdZ 8 "addr",mark)=(None,after) ->FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->Ybg mark child msg ->YeV mark floor child a b ->w2n bs<=w2n(Yx a) ->w2n bs<=w2n(Yx b) ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YmT(Yi guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->exists next,YeV result next child a b.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Fr Links Rows LA LB Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
destruct(YEA mark bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(h&H&Al&Lim&Rm0).
set(row:=Build_record_table 8 20 24 32).
pose proof(YdD0 mark after bs pl rows n bo arr tx log builder msg fence first h child a b row target "addr" M R H Fr Rm0(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as RowA.
pose proof(YdeE mark after bs pl rows n bo arr tx log builder msg fence first row "addr" target child R(or_introl eq_refl)M Key Mark Fr Links)as LinkA.
pose proof(Yddn mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yw1)by(unfold Yw1;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(Yya _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- exists h;exact(Yiv after result _ _ _ _ Hit RowA).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycm after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Ynw after m _ _(f_equal(@memory _ _)Fm)LinkA)as Lm.
destruct(YEA m bs pl rows n bo arr tx log builder msg fence first child h a b Rm(Yiv after m _ _ _ _ Fm RowA) (proj1 Lm)(proj2 Lm))as(hm&Hm&Am&Fitm&Rm').
pose proof(YdD0 m z bs pl rows n bo arr tx log builder msg fence first hm child a b row target "addr" M2 Rm Hm Fr Rm' (proj1 Lm)(proj2 Lm)(or_introl eq_refl)K2 Write)as RowZ.
pose proof(YdeE m z bs pl rows n bo arr tx log builder msg fence first row "addr" target child Rm(or_introl eq_refl)M2 K2 Write Fr Lm)as Lz.
pose proof(Yddn m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
destruct(Yfax input ctxt s0 k sys en z last target v child hm a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Fr RowZ Lz LA LB Floor U P Time Read)as(next&RowsT).
exists next;exact(Yiv last result _ _ _ _ Final RowsT).
Qed.
End QbEs.
Module Qmj.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qd6 QRV QqS Qaq Qfq Qad Qae.
Open Scope N_scope.
 
Lemma YIi {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a.
Proof.
intros(_&_&_&Block&Tx&Msg&_&_&_&_&_&_&_&Group&_)a[B|[T|[M|(r&b&len&I&Seg&W)]]];unfold YB in*;try lia.
destruct(proj1 Group r I)as(Ready&Apart).
pose proof(Yki bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yet6 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
lia.
Qed.
Theorem Yfaz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yet s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Ix H P Al Span BG TG D B Keep.
destruct(YAV s bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L).
pose proof(proj1 L)as Layout.
pose proof(proj1 Layout)as Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(proj2(YdgO s t bs pl rows n bo arr tx log builder msg fence first
hp stop old fresh warm L P Al Span BG TG D B _)).
intros a Cell;apply Keep.
- exact(YIi s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
- exact(Ytc s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.
End Qmj.
Module Qro.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga QTi Qap Qby Qgl Quw Qad3 Q6X Qa6 QgJ Qbb QaI Qaq Qad4 QhF Qcp QeQ Qb5 Qbh Qa3 QwR QqS.
Lemma Yfb0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YeV s floor child a b ->Ybg s child msg ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->YeV t hp child a b/\Ybg t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YEA s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h&H&Al&Lim&R').
assert(h=hp)by(unfold Yo in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdD4 s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&BT&TF&Fence&Top&First&_).
assert(h=hp)by(change(Yo s h)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yki bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,YaP s hp r ->Yaw owns r ->YaP t hp r).
{ intros r Row Sep;apply(Yeq s t hp r Row Dom Byte);intros base len addr Seg(Start&End).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(Ycw s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(Yet6 s hp r bs base len Ready Seg(Sep _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->Yaa(memory t)child i=Yaa(memory s)child i)by(intros i I;unfold Yaa;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split;[unfold YeV;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybg in*;rewrite !C,!M by auto;exact L.
Qed.
End Qro.
Module QbEt.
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
Import Qah QQ Qaa QG.
Import SourceSemantics.
Import Qab Qaj QaQ QZ QG.
Local Opaque guestAst Yh.
Import lemmas.
Import Qav QY QU QZ Qab Qah.
Import Qan QaB Qac Qaz.
Import alignment.
Import Qeb.
Import alignment.
Import Qa6 Qap Qb5 Qaz QwN QgB.
Local Opaque guestAst Yh evaluate.
Import QbEp Qby QajJ Qyh Qfq Qb9P QbEo QbEs QdE.
Theorem Yfb1 input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let opt:=Yi guestFn_get_account_optional in
reached QG.entry_call start main sys ->reached main sys opt en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yet en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->YH child ->Ydc en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->Yet t bs pl rows n bo arr tx log builder msg fence first/\
Ydc t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order(Ix&Handles)Key Mode Fr(_& (floor&Rows) &Links)Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
pose proof Ix as(R&Cache&Ac&Bl).
assert(Phase:Qb9P.account_key_phase true en tx target).
{ destruct Mode as[(Hi&Fit)|(Ar&Br)];[left;auto|now right]. }
unfold opt in Run;rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")_ _ _ _ eq_refl Run)as(after&Mark&Tail).
assert(A:reached opt en(YmT opt)after).
{ unfold opt at 1;rewrite(proj1 installed_account_marks);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Mark)]. }
pose proof(Y2E en after bs pl rows n bo arr tx log builder msg fence first(YE bs) (Build_record_table 8 20 24 32) "addr" target R Cache(or_introl eq_refl)eq_refl Me Key Mark)as Ca.
pose proof(Yfav input ctxt s0 k sys en en after t rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode eq_refl Key Mark Ca A Tail)as It.
pose proof R as(hp&_&_&_&Hp&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
assert(W:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory en)msg off).
{ intros off Fit;unfold Yaa;apply f_equal;apply(Yfau input ctxt s0 k sys en en after t target rv(msg+n2w off)%w lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark);try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold QajJ.ordered_message_handles in*.
split;[split;[exact It|unfold QajJ.ordered_message_handles;rewrite !W by lia;exact Handles]|].
split;[exact(proj1 It)|split].
- apply(Yfay input ctxt s0 k sys en en after t target rv child floor rowA rowB sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark Sp Cap Fr Links Rows);try assumption.
+rewrite(proj1 Rows),(proj1 Links);exact(proj1 Handles).
+rewrite(proj1(proj2 Rows)),(proj2 Links);exact(proj2 Handles).
- assert(Keep:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory en)child off).
{ intros off Bound;unfold Yaa;apply f_equal.
apply(Yf64 input ctxt s0 k sys en en after t target rv(child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark Sp);try assumption;destruct Fr as(F&B&_);change scratchEnd with 2965299200 in B;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybg;rewrite !Keep by lia;rewrite !W by lia;exact Links.
Qed.
Import Qb21 QaB QT QU Qav Qan Qaj QQ Qab QbJ Qac Qah QJ Qfc QgG Qaa QN Qqq QG Qbo.
Open Scope N_scope.
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Local Example optional_decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import QbI QG6 QOQ Qmj Qro.
Theorem Yfb2 input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let opt:=Yi guestFn_get_account in
reached QG.entry_call start main sys ->reached main sys opt en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yet en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->YH child ->Ydc en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->Yet t bs pl rows n bo arr tx log builder msg fence first/\
Ydc t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key Mode Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd9T input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
unfold opt in Site,Run;rewrite Yv1 in Site,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
destruct(Yfb1 input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB
D Sys Read U P Time Floor Order(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)K(YCV en e bs tx target Mode eq_refl eq_refl eq_refl)Fr(Yol en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links)Sp Cap Get0)as(Iz&G& (floor&Rows) &L).
pose proof G as(hp&_&_&_&Ptr&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in*.
destruct(YaD empty_test final_account b last rv eq_refl Tail)as(u&Test&End).
assert(Eq:Yl t=Yl u)by exact(eq_trans Frame(YjL _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map(Qav.Yae _ _ _ D)
(Yn _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia)Empty)as(next&H&_).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top&Hframe);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(Yfaz z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte(fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu(f_equal(@Yy HostMemory)Eq)
(f_equal(@memaddrs 64 HostMemory)Eq)(f_equal(@be 64 HostMemory)Eq))as It.
split;[exact It|split;[exact(proj1(proj1 It))|]].
assert(Slots:forall off,off=168 \/off=176 ->Yj t child off=Yj z child off).
{ intros off Dis;unfold Yj;apply HighK;destruct Fr as(F&B&_);change scratchEnd with 2965299200 in B;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yfb0 z t bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB hp G Ptr Rows L(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal(@be 64 HostMemory)Eq)Byte)
(fun a _ Bound=>eq_trans(f_equal(fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt&Lt).
split;[exists hp;exact Rt|exact Lt].
Qed.
End QbEt.
Module QbEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce Qyh Qfq QakM Qaj QbG QnW QVH Qil QuX Qo3 QwG QqJ Qa6.
Import Parameters SourceSemantics.
Lemma indexed_stack_writer {F} root(start:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped start ->YH ev ->forall site f args,YcH f=true ->YN site f args ->YcF root start(fun x=>Yee x ev rec bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YBf f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAi x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAh(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAg(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdgE x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdgF(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdgG(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
Import Qb4D.
Definition blob_effect:=Qb4D.blob_effect.
Definition Yet9:=Qb4D.Yet9.
Local Opaque guestAst.
End QbEu.
Module Q1y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce Qgd Q9c Qsk QEh QnW.
Import lemmas.
Import Qaj QG Qil Qyh QVH Qde Qnm QwG QbEu Qbl.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Definition YtF:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Const(n2w 5)].
Definition Yfb3(e:exp 64):exp 64:=panLang.Load One(Op asm.Add[e;panLang.Const(n2w 32)]).
Definition YHZ:=Yfb3(Ya9(strlit "ev")112).
Definition balance_tail:prog 64:=match Yi guestFn_op_selfbalance with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example balance_shape:Yi guestFn_op_selfbalance=Seq YtF(DecCall(strlit "a")One(strlit "get_account")[YHZ]balance_tail).
Proof. reflexivity. Qed.
Lemma Y9o {F}(s t:state 64 F)ev r addr:mapped s ->YF s ev ->(forall i,List.In i Y5U ->addr<>(ev+n2w i)%w) ->evaluate(YtF,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Sep Run;destruct mark_slot_programs as(Calls&Globals).
pose proof(YBO YtF s ev(Ydx Y7Y)Y5U addr(proj1 M)Ev(Yy0 _ _ Globals) (Ywq _ _ Calls)eq_refl Sep)as Safe.
exact(Yg3 YtF s addr(proj1 M)Safe(YtF,s)(reached_root _ _)eq_refl r t Run).
Qed.
Lemma Yfb4 {F}(s:state 64 F)ev msg target vs:mapped s ->YH ev ->YF s ev ->Yj s ev 112=Word msg ->Yj s msg 32=Word target ->extra.OPT_MMAP(eval s)[YHZ]=Some vs ->vs=[ValWord target].
Proof.
intros M Fr Ev Ptr Field;pose proof(YLf s _ _ _(YdC s _ ev 112 Ev)(Ycg s ev 112 M Fr ltac:(lia)eq_refl)Ptr)as Msg.
change(eval s(Ya9(strlit "ev")112)=Some(ValWord msg))in Msg.
unfold YHZ,Yfb3;cbn[extra.OPT_MMAP eval];rewrite Msg;cbn[extra.OPT_MMAP];change(match mem_load One(msg+(n2w 32+n2w 0))%w(memaddrs s) (memory s) (structs s)with Some v=>Some[v]|None=>None end=Some vs ->vs=[ValWord target]).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(memory s(msg+n2w 32)%w=Word target)in Field;rewrite Field;intros[= <-];reflexivity|discriminate].
Qed.
End Q1y.
Module QbEv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce Qgd Q9c Qsk QEh QnW Qaj QG Qil Qyh QVH Qde Qnm QwG QbEu Qbl.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Import Qa5 Qan Qai QbE Qau Q1y.
 
Theorem Yfb5 {F} root(start s t:state 64 F)ev msg target r(P:state 64 F->Prop):reached root start(Yi guestFn_op_selfbalance)s ->mapped s ->YH ev ->w2n msg+40<=scratchStart ->Yj s ev 112=Word msg ->Yj s msg 32=Word target ->
(forall x,P x ->YF x ev) ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall stmt x y o fuel,Yeh(effect_function YcH fuel)stmt=true ->mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaX o ->P y) ->
(forall en z v,reached root start(Yi guestFn_get_account)en ->Ya en(strlit "addr")target ->P en ->evaluate(Yi guestFn_get_account,en)=(Some(Return v),z) ->P z) ->P s ->evaluate(Yi guestFn_op_selfbalance,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YtF,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase YtF s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase YtF s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YQ _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yj mid ev 112=Word msg).
{ unfold Yj;rewrite(Y9o s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid msg 32=Word target).
{ unfold Yj;rewrite(Y9o s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHZ]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHZ])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(Yfb4 mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yi guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHZ](Yi guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yi guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yi guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yi guestFn_get_account,en))in Run.
destruct(evaluate(Yi guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YQ _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(YhT(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbEv.
Module QGf.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo Qag ProtectedGlobal QbX Qad.
Import Qdv Qak QeU QjV Qkz QkM QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki QbD Qlv Qbn Qah Qka QkX QiX.
Import QdE QQR QSA QmH QdV QVr QVA QSJ QVI QSC QAF Qi1 Qjo QpS QPz Qqe QBq Qad6 QGE Qgk QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 QbG QaG Qcc QnZ QBs QbY Qbl QbZ QNk QBe Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby.
Import Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF QoF Qdv Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn QkM Qqe QaU QeU QjV QaF.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qjn Qeq Qbe Qbu QbD6 QbCx QbAN QyR Qhv Qnq SiteTracker Qbn QJb Qj2 Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QbK QeF QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QbK QQ1 Qj4 Qpa Qac Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO QoS Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5.
Open Scope N_scope.
Import QbER Qqv Q8y QbEP QXS QbDX Qil QbES QaJ Qm9 Qbl QbS QaM Qzt.
Import QbZ FrameIterationWork Qbk Qpy Qje QaC Qf1.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbET QEe QRl QbES Qil.
Import Qam QU QJ QT QN QaC QQ Qac QCS QXX QyC Qdr Qbk QaJ FrameIterationWork Qf1 QzX Qaa QdL QbZ.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qbt QdL Qi7 QaP Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qe0 Qa6 QhI Qe3 Qlv QkX QiX.
Import QQR QSA.
Import QVr QVA QVI Qi1 Qjo QpS.
Import QbAD QBF QGX Qnz Qzq Qrg Qw4 QnZ QBs.
Import QNk QBe Qkf Qd5 QJg QLg QkD QcM Qav QOX QNR QxX QtV Qkx QqJ QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QjN Qbx Qai.
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qbb QdI Qi6 QaH Qos QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 QV5 QIT QPz QJw Qxb Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ Qaq Qkz QBq Qad6 QGE QDA QG1 QdH QdZ Qqn QkM Qqe QeU QjV.
Import Q5S Qkk QWw Qbd QaW QaA Qa9 QaI Qd6 QR8 QkJ QEM.
Import QbCw Q1L Qyw Qik Qd3 QwS QPS QbD7 QbCy QEL QCF Qo3 Qad QbI Qjn Qeq Qbe QbD6 QbCx QbAN QyR Qhv Qnq Qbn QJb Qqy Qfa Qye QC2 QlJ Qh7 QeF QEh QVc Qt2 QbDA Qe5 Qgx Qd2 Qvd QpL Qgk Qak QaZ QU QY QhO QcY Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qrl QaN Qbp Qcf QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qby QgQ Qaj QZ QiW QbD QnT QG QbG QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 Qkl Qbh Qbg QwR QCT QDI QdE QhF QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QQ1 Qj4 Qpa Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5 QbER Qqv Q8y QbEP QXS Qil QbES QbS QaM Qzt QbZ Qbk Qpy Qje QaC Qf1 QjI Qk7 Qbu QbU Qzh Qa8 QbV QaJ Qat QaE Qcg Q3g Qbl QiD Qce QcZ QcW QoT Qb5 QIe QVl QkF QYX QJE Qb0 QoS.
Import QzT Qh5 QFm FrameIterationWork Qes Qj2.
Import Qgv QxD QSD QAw QbDP Qgq QbDX QO6 QJ9 Qm9 Qba QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qaz Qnu QTR QCq QbK Qau Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker Qac.
Local Opaque Yh guestAst evaluate dispatcher.
Import QhO Qxd QBX Qmt QiO QeY QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import Qbt Qbk QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qam Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY QbZ QNk QJg QLg QkD Qcw Qai QcM Qbx QG Qaf Qav Qaj Qcg Qba Qct Qh4 QXM QDm.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx QN8 Qgw.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QbD Qkf QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ Qx5 QET QxW.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG Qag Qcc Qao QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QFm QkF FrameIterationWork QcW QAw.
Import QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt QdU Qdr Qfi QgQ QaO Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QJ QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qak QU Qap QdI Qi6 QaH QY Qa5 Qos QaY QaC QN QT QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV Qa8.
Import QHF QoF Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QcY Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QQ QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QZ Qab Qaa QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 QbDI Qrq QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV Qjz QbDO Qpi QDl Qd3 QyR QjI QaN QbU Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QbER Qqv Q8y QEe QcJ QaB QbG Qbf Qbg QR9 Qkx QqJ QwG Qa9a Qah Qbe QDf Ql3 Qcf QjF Qx7 Qbp.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qxd QBX Qmt QiO QeY Qbp QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo.
Import Qhy Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY.
Import QNk QJg QLg QkD Qcw Qai QcM Qbx Qav Qaj Qcg Qct Qh4 QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 QpS.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QKl QlM Qaqf QHE.
Import QFm QkF QcW QAw QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt Qdr Qfi QgQ Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qa5 Qos QaY QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 Qk5 QV5 QIT QpL QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw Q54 QbCv Q5K QbD8 Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QbD6 QbCx QbAN Qhv Qnq Qh5 Qqy Qfa QC2 QlJ QZ Qab QEh Qnj QVc Qt2 Qb0 QbDA Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QGi Qa61 Qcx Qe0 QbDI QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qpi QDl Qd3 Qx7 QyR QjI Qbe QaN Qcf Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf QbER Qqv Q8y QRl QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbEW Qkd QWN QbEX QYH.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbEY QbEZ Qkd.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YzH {F} root(start s z:state 64 F)op fname hbody ret:
(exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->FLOOKUP Yh(fname)=Some([], (hbody,One)) ->code s=Yh ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(hbody)en/\
Yl en=Yl s/\evaluate(hbody,en)=(Some(panSem.Return value),t) /\Yl z=Yl t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n&R).
pose proof(YFM _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YkY _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yqx _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Tick:clock s<>0).
{ pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(fname)[](hbody)ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YzG {F} root(start s z:state 64 F)op fname hbody exn:
(exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->FLOOKUP Yh(fname)=Some([], (hbody,One)) ->code s=Yh ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(hbody)en/\
Yl en=Yl s/\evaluate(hbody,en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n&R).
pose proof(YFM _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YkY _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yh(fname) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Entry:QJ.entry_call s(fname)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=hbody).
{ assert(Look:lookup_code(code s)(fname)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yaj _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(hbody,en))as[[res|]u]eqn:Body in Run;
[destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
 
Definition YA5:list N:=[71;49;59;63;60;84;93].
Definition Yt7(op:N):decl 64:=match op with|71=>guestFn_op_selfbalance|49=>guestFn_op_balance|59=>guestFn_op_extcodesize|63=>guestFn_op_extcodehash|60=>guestFn_op_extcodecopy|84=>guestFn_op_sload|_=>guestFn_op_tstore end.
Definition Yfb6(op:N):mlstring:=match op with|71=>strlit "op_selfbalance"|49=>strlit "op_balance"|59=>strlit "op_extcodesize"|63=>strlit "op_extcodehash"
|60=>strlit "op_extcodecopy"|84=>strlit "op_sload"|_=>strlit "op_tstore" end.
Lemma YFW op:List.In op YA5 ->exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf(Yfb6 op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];eexists;reflexivity. Qed.
Lemma YFV op:List.In op YA5 ->FLOOKUP Yh(Yfb6 op)=Some([], (Yi(Yt7 op),One)).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
 
 
End QGf.
Module QbEw.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo Qag ProtectedGlobal QbX Qad.
Import Qdv Qak QeU QjV Qkz QkM QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki QbD Qlv Qbn Qah Qka QkX QiX.
Import QdE QQR QSA QmH QdV QVr QVA QSJ QVI QSC QAF Qi1 Qjo QpS QPz Qqe QBq Qad6 QGE Qgk QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 QbG QaG Qcc QnZ QBs QbY Qbl QbZ QNk QBe Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby.
Import Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF QoF Qdv Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn QkM Qqe QaU QeU QjV QaF.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qjn Qeq Qbe Qbu QbD6 QbCx QbAN QyR Qhv Qnq SiteTracker Qbn QJb Qj2 Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QbK QeF QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QbK QQ1 Qj4 Qpa Qac Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO QoS Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5.
Open Scope N_scope.
Import QbER Qqv Q8y QbEP QXS QbDX Qil QbES QaJ Qm9 Qbl QbS QaM Qzt.
Import QbZ FrameIterationWork Qbk Qpy Qje QaC Qf1.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbET QEe QRl QbES Qil.
Import Qam QU QJ QT QN QaC QQ Qac QCS QXX QyC Qdr Qbk QaJ FrameIterationWork Qf1 QzX Qaa QdL QbZ.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qbt QdL Qi7 QaP Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qe0 Qa6 QhI Qe3 Qlv QkX QiX.
Import QQR QSA.
Import QVr QVA QVI Qi1 Qjo QpS.
Import QbAD QBF QGX Qnz Qzq Qrg Qw4 QnZ QBs.
Import QNk QBe Qkf Qd5 QJg QLg QkD QcM Qav QOX QNR QxX QtV Qkx QqJ QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QjN Qbx Qai.
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qbb QdI Qi6 QaH Qos QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 QV5 QIT QPz QJw Qxb Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ Qaq Qkz QBq Qad6 QGE QDA QG1 QdH QdZ Qqn QkM Qqe QeU QjV.
Import Q5S Qkk QWw Qbd QaW QaA Qa9 QaI Qd6 QR8 QkJ QEM.
Import QbCw Q1L Qyw Qik Qd3 QwS QPS QbD7 QbCy QEL QCF Qo3 Qad QbI Qjn Qeq Qbe QbD6 QbCx QbAN QyR Qhv Qnq Qbn QJb Qqy Qfa Qye QC2 QlJ Qh7 QeF QEh QVc Qt2 QbDA Qe5 Qgx Qd2 Qvd QpL Qgk Qak QaZ QU QY QhO QcY Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qrl QaN Qbp Qcf QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qby QgQ Qaj QZ QiW QbD QnT QG QbG QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 Qkl Qbh Qbg QwR QCT QDI QdE QhF QDE ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QbDQ QaiM QQ1 Qj4 Qpa Qah QadU QBt QdV Qfq Qb43 Qdv QbDC QbDS QbO Qcx Qo1 Qap QiZ Qgp Qbf QV7 QbDT Qxv QjW Qmv Qs5 Q5J QjA QaS QbDV Qj8 QdG QaU QN QT QJ Qag Qcc QaF Qaa Qab Qao QbBQ QsL QqQ QbDW QBP Qks QeN QfQ QSf QQ Qk5 QbER Qqv Q8y QbEP QXS Qil QbES QbS QaM Qzt QbZ Qbk Qpy Qje QaC Qf1 QjI Qk7 Qbu QbU Qzh Qa8 QbV QaJ Qat QaE Qcg Q3g Qbl QiD Qce QcZ QcW QoT Qb5 QIe QVl QkF QYX QJE Qb0 QoS.
Import QzT Qh5 QFm FrameIterationWork Qes Qj2.
Import Qgv QxD QSD QAw QbDP Qgq QbDX QO6 QJ9 Qm9 Qba QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qaz Qnu QTR QCq QbK Qau Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker Qac.
Local Opaque Yh guestAst evaluate dispatcher.
Import QhO Qxd QBX Qmt QiO QeY QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import Qbt Qbk QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo QbX.
Import Qhy Qam Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY QbZ QNk QJg QLg QkD Qcw Qai QcM Qbx QG Qaf Qav Qaj Qcg Qba Qct Qh4 QXM QDm.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx QN8 Qgw.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QbD Qkf QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ Qx5 QET QxW.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG Qag Qcc Qao QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QdA QKl QlM Qaqf QHE.
Import QFm QkF FrameIterationWork QcW QAw.
Import QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt QdU Qdr Qfi QgQ QaO Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QJ QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA Qak QU Qap QdI Qi6 QaH QY Qa5 Qos QaY QaC QN QT QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV Qa8.
Import QHF QoF Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QcY Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QQ QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QZ Qab Qaa QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 QbDI Qrq QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV Qjz QbDO Qpi QDl Qd3 QyR QjI QaN QbU Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QbER Qqv Q8y QEe QcJ QaB QbG Qbf Qbg QR9 Qkx QqJ QwG Qa9a Qah Qbe QDf Ql3 Qcf QjF Qx7 Qbp.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qxd QBX Qmt QiO QeY Qbp QcD QB6 Qa4 QeD QcH Qe8 QkU Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL QwR QCT QDI QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QNj QPc QadU QoD.
Import QdL Qi7 Qjx Qeh QaK QkP Qc0 Qbo.
Import Qhy Qa6 QhI Qe3 Qlv QkX QiX QBF QGX Qzq Qrg Qw4 QnZ QbY.
Import QNk QJg QLg QkD Qcw Qai QcM Qbx Qav Qaj Qcg Qct Qh4 QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 QiW Qgp Qkl QaP QBs.
Import Qeg QAn QyC QkY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Q5J QjA QbDV Qj8 QdG QbBQ QsL QBP QbDX.
Import Qnz QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 QpS.
Import QbAD QOX QNR QxX QtV QI8 Qtm QbAE Qaqo QCx Qf5 QI0 QI2 QIA QKT QqK QKl QlM Qaqf QHE.
Import QFm QkF QcW QAw QjN.
Import QbEP QbDP QbDW QXS QbEQ QoB QMi Qj4.
Import Qzt Qdr Qfi QgQ Qec QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qa5 Qos QaY QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS.
Import QHF QoF Qki Qei Qx9 QW2 Qk5 QV5 QIT QpL QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn Qgk QkM Qqe QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw Q54 QbCv Q5K QbD8 Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qaw Qjn QbD6 QbCx QbAN Qhv Qnq Qh5 Qqy Qfa QC2 QlJ QZ Qab QEh Qnj QVc Qt2 Qb0 QbDA Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qvd QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QGi Qa61 Qcx Qe0 QbDI QqV Q1L QJb Qj2.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import QEr Qpa QbDM QeN QbDC QkJ.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qpi QDl Qd3 Qx7 QyR QjI Qbe QaN Qcf Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf QbER Qqv Q8y QRl QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbEW Qkd QWN QbEX QYH.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbEY QbEZ Qkd QGf.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition Yfb7:list N:=[85;255].
Definition YuI(op:N):decl 64:=match op with 85=>guestFn_op_sstore|_=>guestFn_op_selfdestruct end.
Definition Yfb8(op:N):mlstring:=match op with 85=>strlit "op_sstore" |_=>strlit "op_selfdestruct" end.
Lemma YUp op:List.In op Yfb7 ->exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf(Yfb8 op))).
Proof. intros[<-|[<-|[]]];eexists;reflexivity. Qed.
Lemma YUo op:List.In op Yfb7 ->FLOOKUP Yh(Yfb8 op)=Some([], (Yi(YuI op),One)).
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Lemma Yfb9 {F}(x z o:state 64 F)root stack ev rec tail l bs tx msg fence first a e r:Yvv[96;104]a e=true ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros Sq N(Lx&Cx&Ox)Run Flow.
pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaN _ _ _ N)as((Fe&_) &_).
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B0&_).
refine(YfYe x z o root stack ev rec tail l bs tx msg fence first N(proj2(Ybl _ _ _ _ Run))D B0 _ Lx Cx Ox).
intros addr Aw;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
 
End QbEw.
Module QbEx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs QadD QadE QadF QdN QVq Qbw Qax QaAB QbU Q51 QWe Qar0 QEL Qce QoF Qt2 Qqy Qj2 Qgq Qrk Qqn QYO Qbe Qc8.
Import SourceSemantics.
Import QuX QbBx QbBd Q7B Qxk QdK QjC QrB Qo3 QaMk Qkx QaS Qaj Qav Qag.
 
Import QbDa Q3W QbCU.
 
Definition YfbA(f:mlstring):=division_boundary f||bool_decide(f=strlit "u256_addmod") ||bool_decide(f=strlit "calculate_blob_gas_price").
Definition YfbB op:=YwC YfbA 5 op.
Import Q3W Qgv QkJ Q9N Qd2 Qgx QUJ Qb0 QdK Qil QCS QaJ.
 
Lemma YfbC input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec a v ws site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YH ev ->w2n rec+104<=w2n ev ->YlY ev rec a ->FLOOKUP(globals s)Yhy=Some(ValWord ws) ->w2n ws+640<=w2n a ->YfbA f=true ->YN site f args ->YcF YA s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Ws Fa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold YfbA,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(YCq YA s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yi guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yi guestFn_u256_divmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU9 input ctxt s0 k divide_words _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhy YKp YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y6q x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFR x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFR x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yi guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yi guestFn_u256_mulmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU9 input ctxt s0 k multiply_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhy YKp YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y6q x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFR x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFR x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yi guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yi guestFn_u256_addmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU9 input ctxt s0 k add_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhy YKp YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y6q x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFR x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFR x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yh(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yi guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yi guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU9 input ctxt s0 k blob_price _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhy YKp YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y6q x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFR x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFR x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
Qed.
 
Theorem YfbD input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a ws op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YfbB op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->YlY ev rec a ->YeF ev rec a ->FLOOKUP(globals s)Yhy=Some(ValWord ws) ->w2n ws+640<=w2n a ->cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Ws Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=YaZ s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YfbB,YwC in Check;destruct(YfU op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiN YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YFM _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkY _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yux YA s P Transport _(Yo1 _ _ P Transport YfbA(fun site f args B H=>YfbC input ctxt s0 k s ev rec a(memory s a)ws site f args D Root Fr Gap Cls Ws Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaL YI YA s)as(kk&W).
destruct(Yha s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Lemma YfbE input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec l ws site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)Yhy=Some(ValWord ws) ->YfbA f=true ->YN site f args ->YcF YA s(fun x=>placeP x ev rec l)site f args.
Proof.
intros D start Root Fr Gap Ws B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold YfbA,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(Y3R YA s ev rec l Ms Fr Gap site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yi guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yi guestFn_u256_divmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU9 input ctxt s0 k divide_words _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhy YKp YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y6q x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFR x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFR x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YFR x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yi guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yi guestFn_u256_mulmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU9 input ctxt s0 k multiply_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhy YKp YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y6q x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFR x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFR x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YFR x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yi guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yi guestFn_u256_addmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU9 input ctxt s0 k add_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhy YKp YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y6q x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFR x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFR x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YFR x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yh(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yi guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yi guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU9 input ctxt s0 k blob_price _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhy YKp YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y6q x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFR x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFR x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YFR x z ev Fr K 88 ltac:(lia));exact L88.
Qed.
Theorem YfbF input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l ws op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YfbB op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)Yhy=Some(ValWord ws) ->placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Check Fetch Fr Gap Ws Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>placeP x ev rec l).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=YaZ s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YfbB,YwC in Check;destruct(YfU op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiN YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YFM _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YkY _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yux YA s P Transport _(Yo1 _ _ P Transport YfbA(fun site f args B H=>YfbE input ctxt s0 k s ev rec l ws site f args D Root Fr Gap Ws B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaL YI YA s)as(kk&W).
destruct(Yha s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yep u t ev rec(f_equal(@Yy _)End)(Y7o entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import Qwk QcO Qmp QaR QeN Qes Qfa QbO QHL.
 
Theorem YfbG input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfbB op=true ->Y0b op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->
(forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->Ycr a bs tx msg fence first((ev,rec)::tail) ->Ycr out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call Tables C.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
destruct(Y5H input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yz)with scratchStart in Hi.
apply(YfMq a out root stack ev rec tail l bs tx msg fence first N Live Tables).
- exact(proj2(YTi input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(YfbD input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hand W ltac:(lia)(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
Import QuX Qxk QdK QjC QdD QhQ QQ QG QN QT Qaj Qav QJ Qae Qad.
Import Parameters.
Import QMT QEL QWe Qe0 QeF Qei QoF Qb4D Qka QdZ Qce Qa2 Qo3 Qil QY Qap QZ Qbl Qbu Qab Qaa Qac Qah Qak Qat Qam QU Qag ProtectedGlobal QaF QaJ FrameIterationWork Qaf QaU Qbk Qas QbZ QaO Qbw Qcf Qao.
Import Qb4E.
 
Theorem YfbH input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec op ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YfbB op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->FLOOKUP(globals s)Yhy=Some(ValWord ws) ->evaluate(YA,s)=(None,t) ->Ya5 t ev rec/\(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Site Check Fetch Fr Rec Gap St Ws Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye3j s t ev rec _(w2n ws+640)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiN YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>Ye3h s x ev rec(w2n ws+640)).
intros z r Run Good.
refine(YdAM YA s P(fun x y D0 _ _=>Ye3i s x y ev rec(w2n ws+640)D0)YfbA _ Ms 5 op(YaZ s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
unfold YfbA,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Basic|Div]|Mul]|Add]|Blob].
- destruct(YDF YA s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yi guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached YA s(Yi guestFn_u256_divmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfU9 input ctxt s0 k divide_words en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yhy YKp YA=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yi guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached YA s(Yi guestFn_u256_mulmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfU9 input ctxt s0 k multiply_mod en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yhy YKp YA=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yh(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yi guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached YA s(Yi guestFn_u256_addmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfU9 input ctxt s0 k add_mod en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yhy YKp YA=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yh(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yi guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached YA s(Yi guestFn_calculate_blob_gas_price)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfU9 input ctxt s0 k blob_price en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yhy YKp YA=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.
Import QO6 QwS QPS QoS QfQ QOd QG1 Qkk Qaq QiJ.
 
Theorem YfbI input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfbB op=true ->Y0b op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycr a bs tx msg fence first((ev,rec)::tail) ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcE a ev rec Sx)as Low.
destruct(Y5H input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yz)with scratchStart in Hi.
destruct(YfbF input ctxt s0 k a out ev rec l ws op D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfbH input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
pose proof(proj2(YTi input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Yua a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->w2n ws+640<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBU a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeM a ev rec Act)|exact(YeM a p r(Tl p r I))]).
destruct(YHd a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YSD a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyH a ev rec hp x(YeM a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJH a ev rec hp x(YeM a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YRQ a ev rec base(w2n cap)hp(YeM a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YlY ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:YeF ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfbD input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
Import QWw QiI Q2P Qb7b Qbh.
 
Lemma YfbJ {F}(s t:state 64 F)bs tx msg fence first owns P lo:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Low Kh BG TG Dom Be Keep.
pose proof(YqH s bs tx msg fence first owns P Ro Rp)as RU.
pose proof RU as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(YdY t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
apply(Yeyd s t bs tx msg fence first hp hp _ RU H);
[unfold Yo in*;rewrite Kh;exact H|exact A|lia|exact BG|exact TG|exact Dom|exact Be|].
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply(Keep hp H);unfold YB in*;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live);destruct(Ycw s hp _ _ _ _ Live Base Stride b len S)as(L&Size&End);try lia.
all:pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len(or_intror Pfx)S)as Away;unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
 
Theorem YfbK input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfbB op=true ->Y0b op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->
(exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->Ycr a bs tx msg fence first((ev,rec)::tail) ->Ycr out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P&Rp&Pfx)C.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcE a ev rec Sx)as Low.
destruct(Y5H input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
destruct(YfbH input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(YfbG input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first D Site Check Priced Fetch M N Live Call);[|exact C].
intros owns Ro.
pose proof Ro as(h&_&_&_&H&_&Hi&_).
change(w2n Yz)with scratchStart in Hi.
apply(YfbJ a out bs tx msg fence first owns P(w2n ws+640)Ro Rp Pfx Fit);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Wint x X ltac:(lia)).
Qed.
End QbEx.
Module QbEy.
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
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo Qag ProtectedGlobal QbX Qad.
Import Qdv Qak QeU QjV Qkz QkM QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki QbD Qlv Qbn Qah Qka QkX QiX.
Import QdE QQR QSA QmH QdV QVr QVA QSJ QVI QSC QAF Qi1 Qjo QpS QPz Qqe QBq Qad6 QGE Qgk QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 QbG QaG Qcc QnZ QBs QbY Qbl QbZ QNk QBe Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby.
Import Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics.
Import QdU Qdr Qac Qaw Qfi QgQ QaO Qou Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF QoF Qdv Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn QkM Qqe QaU QeU QjV QaF.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qjn Qeq Qbe Qbu QbD6 QbCx QbAN QyR Qhv Qnq SiteTracker Qbn QJb Qj2 Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QbK QeF QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL QbY QwR QCT QDI QhF QDE Qa3 Qfh Qcp QbDQ QaiM QBt Qfq Qb43 QbDS QiZ QbDT Qxv QjW Q5J QjA QbDV Qj8 QqQ QBP Qk5.
Import QbET QbES QzX QdL QaE Qcg Q3g QcW QoT Qb5 QIe QVl QYX QJE QzT Qh5 QxD QSD.
Import QJ9 Qm9 Qm3 Q45 QTY QbDb QSg Qaz Qnu QTR QCq Qcw QnC QEN QC5 QiC Qnj QTy Qpt QbEO Qps QVj QbD8 Q5K Q54 QbCv QNj QPc QadU Qs5 QDA QEM QbBQ QoD QsL QV7.
Import QFm Qct Qh4 QAF Qmv QXM.
Import QNz QmL QlN Qmz Qkp QkV QNw Qb4 Qdu QdG QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 QAw Qo1 QiW Qgp Qkl QpS QaP Qa5 QBs.
Import Qeg QAn QyC Qdr QkY QaY.
Import QQ1 QwH.
Import Qrl Ql8 QaZ.
Import QbS QaM Qzh QkF QbDX QSf.
Import QzS QXR QyQ QAT QXf QRY QdO QaH.
Import QbEP QbDP QbDW QbEQ QoB QMi Qj4.
Import Qzt QbDF QbDJ QbDL Q0E Qks Qyj Qby QbDK QGi Qa61 Qcx QbDI QqV Q1L QJb.
Import Qyw Qau QbK Qk7 Qot QhN Qkh Qye Qi2 QhK Qh7 SiteTracker.
Import QEr Qpa QbDM QbDC.
Import MessageFields QnW Qk9 Qdv QOq Qk1.
Import QbDN Qjz QbDO Qpi QDl Qd3 QyR QjI QaN Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QR9 QqJ QwG Qa9a QDf Ql3 QjF Qx7 Qbp QbER Qqv Q8y QRl QcJ QaB Qbf Qbg.
Import Qvt.
Import QbL Qpj QdA QLf Qcs QLb QpR Qxw QLS Qmn Qpw Qkr QbB QLJ QdU QxW Qx5 Qgw QbG QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qba QqB QdY QN9 Qpy Qje Qhr.
Import Qbt Qrx QbX Qkf Qa9Q QnJ Qa9R.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QpU QcY Qjo Qd5 QaG QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui QQo Q2w QCp Qa60 Q6l QCo QbV QBW.
Import QEe Q4s QbEV QUH QJc QbEW QWN QbEX QYH QbEY QbEZ Qkd QGf QdH QJw QjU Qio QIT QaL QaC Qbb QdV QdE Qacs QadD QadE QadF QdN QVq Qax QaAB QbU Q51 Qar0 Qt2 Qqy Qj2 Qgq Qrk Qqn QYO Qbe Qc8 QbBx QbBd Q7B QrB QaMk Qkx QaS.
Import QbDa QbCU Q3W Qgv QkJ Q9N Qd2 Qgx QUJ Qb0 QCS Qwk QcO Qmp QaR QeN Qes Qfa QbO QHL QuX Qxk QdK QjC QdD QhQ QQ QG QN QT Qaj Qav QJ Qae Qad.
Import QMT QEL QWe Qe0 QeF Qei QoF Qb4D Qka QdZ Qce Qa2 Qo3 Qil QY Qap QZ Qbl Qbu Qab Qaa Qac Qah Qak Qat Qam QU Qag ProtectedGlobal QaF QaJ FrameIterationWork Qaf QaU Qbk Qas QbZ QaO Qbw Qcf Qao.
Import Qb4E QO6 QwS QPS QoS QfQ QOd QG1 Qkk Qaq QiJ QWw QiI Q2P Qb7b Qbh QbEw QbEx QXS.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition YfbL:list N:=[8;74].
Lemma YfbM(b:N):List.In b YfbL ->YfbB(n2w b)=true/\Y0b(n2w b)=true.
Proof. intros[<-|[<-|[]]];vm_compute;split;reflexivity. Qed.
End QbEy.
Module QbEz.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam QbDV Q5J QbBQ QfQ Qs5 QV7 Qj8 Qaa Qab QaF Qap Qae QaS Qb4 Qil.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Import extra.
Import option.
Import QgE QU QbX Qak QY.
Local Transparent evaluate.
 
Lemma YfbN {F}(z x:state 64 F)rec w:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Ya z(strlit "snapshot")w ->evaluate(Yq0,z)=(None,x) ->globals x=globals z/\forall a,a<>(rec+n2w 24)%w ->memory x a=memory z a.
Proof.
intros Cur Snap E;unfold Yq0 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval ?u(Yfs _ _)]=>rewrite(YdC u _ _ 24 Cur)in E end.
cbn[eval]in E;unfold Ya in Snap;rewrite Snap in E;cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
injection E as<-.
split;[reflexivity|intros addr Sep];apply(YCn addr(rec+n2w 24)%w[Word w] (memaddrs z) (memory z)m);[split;[exact Sep|exact I]|exact Store].
Qed.
Local Opaque evaluate.
 
Theorem YfbO {F}(z x:state 64 F)ev rec w:mapped z ->mapped x ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Ya z(strlit "snapshot")w ->evaluate(Yq0,z)=(None,x) ->YH ev ->w2n rec+104<=w2n ev ->Ycu z ev rec ->
(forall a,Yed z ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n ev)) ->Ycu x ev rec/\(forall a,Yed x ev a ->Yed z ev a) /\
forall j,(j=8 \/j=88 \/j=232) ->memory x(ev+n2w j)%w=memory z(ev+n2w j)%w.
Proof.
intros Mz Mx Cur Snap Run Fr Gap Pk Where.
destruct(YfbN z x rec w Cur Snap Run)as(G&Keep).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R24:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,Yed z ev a ->memory x a=memory z a).
{ intros a A;apply Keep;intro E;subst a;destruct(Where _ A)as[E|[E|(Lo&_)]];
[apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|rewrite R24 in Lo;lia]. }
split;[|split].
- apply(Yns z x ev rec Pk(Yz6 z x Mz Mx));[intros low L;unfold YaJ in*;rewrite G;exact L|exact Kp].
- intros a A;exact(Y53 z x ev rec a Pk Kp A).
- intros j J;apply Keep;intro E;apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by(destruct J as[->|[->| ->]];lia);destruct J as[->|[->| ->]];lia.
Qed.
End QbEz.
Module QbF0.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QD0 QSl QTw QgH QeQ QaA QaQ QcQ Qas Qaq QbF QbY QaF Qbm QaB QgG Qih QaH Qak Qadb QC1 Qadl Qadm Qadc Qadn QbK Qd3 QO4 QPA Qgl Qaz QgB QG6 QWV QV6 Qr1 QeI QajY QajJ Qak1 Q9j.
Theorem YfbP {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->YfV s child rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->Ya s(strlit "addr")addr ->YdGO s child ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->ordered_message_handles t bs msg.
Proof.
intros Fr Root M Live Handles Addr Supported Run.
pose proof Live as(_&_&_&_&aa&bb&R&_).
pose proof(YdGP s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_&_&_&_&a0&b0&Rt&_).
set(tab:=Yaa(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycg s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybp s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:YfV en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YnU s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Yaa(memory s)child 168=Yaa(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybp).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
apply(YdfQ fin t bs msg(f_equal(@Yy _)FrT)).
exact(YdfW en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Handles Field M eq_refl eq_refl eq_refl SetCall).
Qed.
End QbF0.
Module QbF1.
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
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3 QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr.
Import QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax Qa7 Qbi Qf3.
Import QG QbC QbE QfC Qay QQ Qam QaZ Qah Qak Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qco Qcs QdA Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qym QgJ Qbm Qc0 QTi Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Q1J QXZ QwN Qr1 Qgl QNG QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H Qat QaE QpL Qgk QhO QcY Qbl Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks QnT Qrl QcD QB6 Qk5 Qbf QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qgp QiW QbD QbG QCz Qqi QtM QEK QDQ QCL QbY Qa2 QcZ Qo1 Qkl Qce Qbg QCT QDI QdE QiZ QDE Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy QBP QkI QHd QjI Qf1 Qpa Qk7 QbU Qpg QEk Qbu QbX QadZ QaMj QadY Qbt QE0 Qada Qbe Qadn Qado QcQ QAs QXY QEB QE1 Qhy Q2z Qadl Qbc Q5g Qads QYF Qadt QCe QajN QajS QVu QbK Qd3 QajW QgB QG6 Q8L Qaja.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q8w.
Import Qth QCz Qqi.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa QaN Qbp QkI Qpg Qao Qbu QbX QadZ QaMj QEk QadY Qbt QbU Qak QE0 Qada Qbe Qk7 Qadn Qado QcQ.
Import QEB QE1 Qbm Qhy Q2z Qadl Qbc Qa5 Q5g Qads QAs QXY QK6 Q8g QHu Qajc Qaja Qd3 QbK QiA Qajs Qajb Qaj6 QajJ Qby Qap Q9j QAU QajZ QbF0.
Lemma YfbQ {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->Ylq s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s name(ev+n2w 240)%w ->evaluate(YdGs name,s)=(None,t) ->Ylq t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Root(Live&Ix&Handles)Word E.
pose proof(YdGt s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(Yc5 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6O s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:YfV en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(YnU s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(YdGQ en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)as W.
assert(K:Yd6 en bs tx(ev+n2w 240)%w).
{ left;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart;lia. }
pose proof(Ydeq en z ev rec root bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w rv Fr Root M Pen(Yis s en bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)K Addr W Run)as(Iz&_).
pose proof(YfbP en z ev rec root bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w rv Fr Root M Pen Handles Addr W Run)as Hz.
split;[exact Pt|split;[exact(Yis z t bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yy _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))|exact(YdfQ z t bs msg(f_equal(@Yy _)Frame)Hz)]].
Qed.
End QbF1.
Module QbF2.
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
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3 QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr.
Import QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax Qa7 Qbi Qf3.
Import QG QbC QbE QfC Qay QQ Qam QaZ Qah Qak Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qco Qcs QdA Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qym QgJ Qbm Qc0 QTi Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Q1J QXZ QwN Qr1 Qgl QNG QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H Qat QaE QpL Qgk QhO QcY Qbl Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks QnT Qrl QcD QB6 Qk5 Qbf QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qgp QiW QbD QbG QCz Qqi QtM QEK QDQ QCL QbY Qa2 QcZ Qo1 Qkl Qce Qbg QCT QDI QdE QiZ QDE Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy QBP QkI QHd QjI Qf1 Qpa Qk7 QbU Qpg QEk Qbu QbX QadZ QaMj QadY Qbt QE0 Qada Qbe Qadn Qado QcQ QAs QXY QEB QE1 Qhy Q2z Qadl Qbc Q5g Qads QYF Qadt QCe QajN QajS QVu QbK Qd3 QajW QgB QG6 Q8L Qaja.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q8w QajJ.
Import Qth QCz Qqi.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa QaN QkI Qpg Qao Qbu QbX QadZ QaMj QEk QadY Qbt QbU Qak QE0 Qada Qbe Qk7 Qadn Qado QcQ.
Import QEB QE1 Qbm Qhy Q2z Qadl Qbc Qa5 Q5g Qads QAs QXY QK6 Q8g QHu Qajc Qaja Qd3 QbK QiA Qajs Qajb Q8h QjO Qcf Qbp Qat QQ.
Definition price_site(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")|_=>false end.
Definition price_callees:=Eval vm_compute in grow_preparation 18(source_callees(Yog 244)++source_callees(Yog 250)).
Definition YfbR f:=existsb(fun g=>bool_decide(f=g))price_callees.
Example price_spine_checked:forallb(YaG price_site YfbR)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition price_prefix op:=before_mark price_site(Yog op).
Definition YfbS op(p:prog 64):=arithmetic_read_only(arithmetic_reader 5)p||match p with|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YdGs(YgV op))
|_=>false end.
Definition YfbT f:=arithmetic_reader 12 f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2").
Example price_prefix_checked op:op=244 \/op=250 ->checked_binding_spine price_site YfbR(Yog op)=true/\
fallthrough_check(YfbS op)YfbT(price_prefix op)=true/\
keeps_operand_on_descent(YgV op)(YfbS op)(price_prefix op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End QbF2.
Module QbF3.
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
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3 QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr.
Import QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax Qa7 Qbi Qf3.
Import QG QbC QbE QfC Qay QQ Qam QaZ Qah Qak Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qco Qcs QdA Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qym QgJ Qbm Qc0 QTi Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Q1J QXZ QwN Qr1 Qgl QNG QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H Qat QaE QpL Qgk QhO QcY Qbl Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks QnT Qrl QcD QB6 Qk5 Qbf QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qgp QiW QbD QbG QCz Qqi QtM QEK QDQ QCL QbY Qa2 QcZ Qo1 Qkl Qce Qbg QCT QDI QdE QiZ QDE Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy QBP QkI QHd QjI Qf1 Qpa Qk7 QbU Qpg QEk Qbu QbX QadZ QaMj QadY Qbt QE0 Qada Qbe Qadn Qado QcQ QAs QXY QEB QE1 Qhy Q2z Qadl Qbc Q5g Qads QYF Qadt QCe QajN QajS QVu QbK Qd3 QajW QgB QG6 Q8L Qaja.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q8w.
Import Qth QCz Qqi.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa QaN Qbp QkI Qpg Qao Qbu QbX QadZ QaMj QEk QadY Qbt QbU Qak QE0 Qada Qk7 Qadn Qado QcQ.
Import QEB QE1 Qbm Qhy Q2z Qadl Qbc Qa5 Q5g Qads QAs QXY QK6 Q8g QHu Qajc Qaja Qd3 QbK QiA Qajs Qajb Qaj6 QajJ Qby Qap Q9j QAU QajZ QbF0 QbF1 QbF2 Qbe.
Theorem YfbU {F} op(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Ylq x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s(YgV op)(ev+n2w 240)%w ->evaluate(price_prefix op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->J x ->J y).
{ intros x y E;apply(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
destruct(price_prefix_checked op Op)as(_&Checked&Keeps).
refine(YdGU(price_prefix op)s J(YgV op)(ev+n2w 240)%w Same(YfbS op)YfbT _ _ _ Checked Keeps s t(reached_root _ _)Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(Ydq _(YbV 5)q Read x y None(YP _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+assert(Orig:q=YdGs(YgV op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(YfbQ x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold YfbT in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbV 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+apply bool_decide_spec in Charge;eapply YdfJ;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;eapply YdfJ;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
End QbF3.
Module QbF4.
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
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3 QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr.
Import QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax Qa7 Qbi Qf3.
Import QG QbC QbE QfC Qay QQ Qam QaZ Qah Qak Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qco Qcs QdA Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qym QgJ Qbm Qc0 QTi Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw QaI Qbh Q1J QXZ QwN Qr1 Qgl QNG QgT QXJ QO4 QU2 QPA Q9d QeI Q8m Q9i Q9s Q9H Qat QaE QpL Qgk QhO QcY Qbl Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks QnT Qrl QcD QB6 Qk5 Qbf QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qgp QiW QbD QbG QCz Qqi QtM QEK QDQ QCL QbY Qa2 QcZ Qo1 Qkl Qce Qbg QCT QDI QdE QiZ QDE Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy QBP QkI QHd QjI Qf1 Qpa Qk7 QbU Qpg QEk Qbu QbX QadZ QaMj QadY Qbt QE0 Qada Qbe Qadn Qado QcQ QAs QXY QEB QE1 Qhy Q2z Qadl Qbc Q5g Qads QYF Qadt QCe QajN QajS QVu QbK Qd3 QajW QgB QG6 Q8L Qaja.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q8w.
Import Qth QCz Qqi.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa QaN Qbp QkI Qpg Qao Qbu QbX QadZ QaMj QEk QadY Qbt QbU Qak QE0 Qada Qk7 Qadn Qado QcQ.
Import QEB QE1 Qbm Qhy Q2z Qadl Qbc Qa5 Q5g Qads QAs QXY QK6 Q8g QHu Qajc Qaja Qd3 QbK QiA Qajs Qajb Qaj6 QajJ Qby Qap Q9j QAU QajZ QbF0 QbF1 QbF2 Qbe QbF3 Qcf Q8h QQw.
Theorem YfbV {F} op(s x:state 64 F)goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ylq s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgV op)(ev+n2w 240)%w ->reached(Yog op)s goal x ->price_site goal=true ->Ylq x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site YfbR price_spine_checked _(proj1(price_prefix_checked op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfJ _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(YfbU op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(Yoq t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QQw.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.
End QbF4.
Module QbF5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qbx QO7 Qqf Qfq.
Theorem YfbW {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log builder msg fence first:let L:=fun u=>Ydgg u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>Yet u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->L s ->
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->~YdEJ a ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
(~Ydgc a op) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->L b) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall x,driver_prefix s x ->reached driver s Yb7 x/\ G x/\(Yam Yap x=true ->L(dec_clock x)).
Proof.
intros L G M Start Finish Other Run Time x Past.
assert(Lf:forall u v:state 64 F,Yl v=Yl u ->L u ->L v).
{ intros u v E(R&ev&rec&Fr&Low&Gap&Stack);split.
- exact(YKV u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl v)ev rec);now rewrite E]]]. }
induction Past as[|u v Past IH On Iter].
- split;[apply YaxJ|];split.
+exact(YKV s(Yc0 s)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1 Start)).
+intros _;exact(Lf s(dec_clock(Yc0 s))eq_refl Start).
- destruct IH as(At&R&Live);destruct(YeL u On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YBh _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(YaL YI YU(dec_clock u))as(j&W).
destruct(Ydgi s lower bs pl rows n bo arr tx log builder msg fence first M Finish Other _ _ j Inside Iter W ltac:(lia) (Live On))as(Gv&Lv).
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
split;[exact Gv|intro Next;exact(Lf v(dec_clock v)eq_refl(Lv Next))].
Qed.
End QbF5.
Module QbF6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QSA Qce QmH QdV Qf1 QjI Qcf Qbp QaN QjF QhN QnT QeU QQR QbY QQ QP7 QQQ QpY Qak QaG Qd3 QbK.
Lemma YfbX {F}(s t:state 64 F)key f args ev cost:YrO f=Some cost ->mapped s ->YH ev ->YF s ev ->YxF s t key f args ->Yad s ev ->Yad t ev.
Proof.
intros Price M Fr Ev(vs&p&ls&sh&val&z&Args&Look&Run& ->)B.
set(en:=set_locals ls(dec_clock s))in*.
change(Yad z ev).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YrO in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Yddq en z ev _ M Fr Ev Run Logic.I B).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwL en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
apply(YiV s z ev);[now rewrite Gl|intros j J;apply Header;unfold YmO in J;intuition lia|exact B].
Qed.
End QbF6.
Module QbF7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QSA Qce QmH QdV Qf1 QjI Qcf Qbp QaN QjF QhN QnT QeU QQR QQ QP7 QQQ QpY Qak QaG QRZ Qaw QeD QbY QVG Qbc QAs QbF6 QbK.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YfbY {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->Yad s ev ->Yg5 s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
Yad u ev/\Yg5 u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Ypo s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YW9 Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YW9 Scan s t.
- destruct p;try solve[YW9 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YrO f)as[cost|]eqn:Price;[|YW9 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YxF s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(YX6 s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Call M).
pose proof(YdFk operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfbX s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind Buf)as Bmid.
destruct(IH rest mid last q consumed _ Next Mid Fr Bmid New At NextTo Body)as(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
End QbF7.
Module QbF8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QSA Qce QmH QdV Qf1 QjI Qcf Qbp QaN QjF QhN QnT QeU QQR QQ QP7 QQQ QpY Qak QaG QRZ Qaw QeD QbY QVG Qbc QAs QbF6 QbK Qfq.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YfbZ {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->
(Yad s ev/\Yet s bs pl rows count bo arr tx log builder msg fence first) ->Yg5 s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
(Yad u ev/\Yet u bs pl rows count bo arr tx log builder msg fence first) /\Yg5 u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Ypo s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YW9 Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YW9 Scan s t.
- destruct p;try solve[YW9 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YrO f)as[cost|]eqn:Price;[|YW9 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YxF s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(YX6 s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Call M).
pose proof(YdFk operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfbX s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(YZZ s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
Theorem Yfba {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yad s ev/\Yet s bs pl rows n bo arr tx log builder msg fence first) ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yi(YaA op),s)=(Some(panSem.Return ret),t) ->exists u last,reached(Yi(YaA op))s(Yoy op)u/\
evaluate(Yoy op,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
(Yad u ev/\Yet u bs pl rows n bo arr tx log builder msg fence first) /\Yg5 u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Ypo s u ev/\globals u=globals s/\Ya u(YgV op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold Yoy,YcMP.
destruct(scan_message_operands 8(Yi(YaA op)))as[q price]eqn:Cut;cbn.
destruct(YfbZ(YgV op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as(u&last&R&E&Frame&Bu&G&Hi&Gl&Key).
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbF8.
Module QbF9.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QkI QHd QjI Qf1 QAs QbF7 QbK Qfq QbF8.
Theorem Yfbb {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->YH root ->
(root=ev \/w2n ev+280<=w2n root) ->Ya5 s ev rec ->(Yad s ev/\Yet s bs pl rows n bo arr tx log builder msg fence first) ->Ybg s ev msg ->Ydc s bs pl rows n bo arr tx log builder msg fence first root a b ->evaluate(Yi(YaA op),s)=(Some(panSem.Return ret),t) ->exists u last,reached(Yi(YaA op))s(Yoy op)u/\
evaluate(Yoy op,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
Ya u(YgV op)(ev+n2w 240)%w/\(Yad u ev/\Yet u bs pl rows n bo arr tx log builder msg fence first) /\Y8 u/\child_arena u rec/\Ya5 u ev rec/\Ybg u ev msg/\
Ydc u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdEr s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(Yfba op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)as(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key).
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaK in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdFH s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybg u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybg;split;congruence. }
exact(YdEr u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbF9.
Module QbFA.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QaF Qmv Qaco Qgw MessageFields QdZ Qb5 QdV.
Import QmH Qk9 Qfq.
Lemma Yfbc {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:reached root start YmI s ->mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya5 s child rec ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first child a b ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists en last out,reached root start(Yi guestFn_frame_start)en/\mapped en/\
Ya5 en child rec/\(Yet en bs pl rows n bo arr tx log builder msg fence first/\Ydc en bs pl rows n bo arr tx log builder msg fence first child a b) /\
evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yy t=Yy last/\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap(Ev&Cur&Empty&Stack)Ix G Keys Run.
destruct(YdBf root start s t rec ret Site M Cur Keys Run)as(en&last&out&R&Me&Gl&_&_&Keep&Body&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off&Size& ->);rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:Ya5 en child rec).
{ split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&fp&top&Base&Height&Cap&Rest);exists base,sp,cap,fp,top.
unfold Yj in*;rewrite !Header by lia;rewrite Gl;auto. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]].
split.
{ apply(YSu s en bs pl rows n bo arr tx log builder msg fence first Ix).
- intros;now rewrite Gl.
- now rewrite(YbD _ _ _ _ R),(YbD _ _ _ _ Site).
- now rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site).
- intros addr Bound;apply Outside;left;lia. }
apply(YdEs s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold Yo in*;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(YbD _ _ _ _ R),(YbD _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold Yaa;rewrite Header by lia;reflexivity.
- unfold Yaa;rewrite Header by lia;reflexivity.
Qed.
End QbFA.
Module QbFB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV Q5R Q9e QbAF QzM QkT QxC Qw2 Qq5 Qf5 Qe0 QOv Qbu Qbe QdN Qao QcR Qe5 QbG QP2 QdG Qj4 QaRK QaO.
Definition Yfbd(f:funname):=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Local Example transfer_prefix_checked:YeN(arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f||Yfbd f)YuR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfbe {F}(en z:state 64 F)ev msg r(P:state 64 F->Prop):mapped en ->YF en ev ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->Yj x msg 104=Word(n2w 0)) ->
(forall site f args,Yfbd f=true ->YN site f args ->YcF YuR(YC2 en msg)P site f args) ->P en ->evaluate(prologue,en)=(r,z) ->Yaf r ->P z.
Proof.
intros M Active Dom Link Move Code Actions Init Run Good.
pose proof(YW1 en ev msg Active Dom Link)as Read.
set(st:=YC2 en msg).
assert(Plan:Yd0 YuR st P YuR).
{ refine(YZR YuR st P _ _ YuR M Move _ _ transfer_prefix_checked).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _(M:mapped st)Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(Ydq prologue_reads(@YbMl F)q Q x y o(proj1 Mx)Ex).
- intros site f args K Here;apply orb_true_iff in K as[ReadFn|Write];[|exact(Actions site f args Write Here)].
intros x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _(M:mapped st)Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YbMl f ReadFn vs b ls rt L(set_locals ls(dec_clock x))y o(proj1 Mx)Ex). }
assert(Pst:P st)by(exact(Move en st M eq_refl eq_refl eq_refl Init)).
rewrite evaluate_eqn in Run;cbn[prologue Yi guestFn_frame_prologue body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;unfold Ya9,Yfs in Read;rewrite Read in Run.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in Run.
change(match evaluate(Seq YuR Ykq,st)with|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals en)(strlit "msg")))u)end=(r,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YuR,st))as[[out|]mid]eqn:Prefix.
- injection Run as<- <-;pose proof(Plan st _ mid(reached_root _ _)Pst Prefix Good)as Pmid.
eapply(Move mid);[exact(YQ _ st _ _ Prefix M)|reflexivity|reflexivity|reflexivity|exact Pmid].
- pose proof(Plan st _ mid(reached_root _ _)Pst Prefix Logic.I)as Pmid.
destruct(evaluate(Ykq,mid))as[o last]eqn:Tail;injection Run as -> <-.
assert(Named:Ya mid(strlit "msg")msg)by(exact(Ybi(strlit "msg")YuR eq_refl st mid _ Prefix Logic.I)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
eapply(Move mid);[exact(YQ _ st _ _ Prefix M)|exact(Ycag mid last msg r Named(Code mid Pmid)Tail)|exact D|exact B|exact Pmid].
Qed.
End QbFB.
Module QbFC.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QbAa Qf7 QY Qae Qad.
Open Scope N_scope.
Theorem Yfbf {F}(s t:state 64 F)ev l hp stop(P Q:word 64->Prop):YGi s ev l hp P ->Yo t stop ->w2n hp<=w2n stop<=scratchStart ->
(forall a,Q a ->P a) ->
(forall off,off=0 \/off=8 \/off=16 ->Yj t l off=Yj s l off) ->YGi t ev l stop Q.
Proof.
intros(data&n&cap&_&_& (Data&Len&Cap) &Shape&Bound&Low&High&End&Sep)Heap Room Sub Header.
exists data,n,cap;split;[exact Heap|split;[lia|split]].
- unfold Yfg;rewrite !Header by lia;auto.
- split;[exact Shape|split;[exact Bound|split;[exact Low|split;[exact High|split;[exact End|]]]]];intros a Own;specialize(Sep a(Sub a Own));lia.
Qed.
End QbFC.
Module QbFD.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qap QQ QN QT QU QY QnZ QZ Qf5 Qd2 QbY QbD QxC Qae QaP Qab QbAa QbFC Qa2 Qag Qde Qbl QaF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Q0k Qf7.
Lemma Yfbg {F}(s t:state 64 F)ev rec:YH ev ->Y0u s ev(w2n rec+104) ->
(forall a,YeF ev rec a ->memory t a=memory s a) ->Y0u t ev(w2n rec+104).
Proof.
intros Fr(l&data&n&cap&Field&Vec&Pos&Fit&Before&Span&End)Out.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(K:forall base off,(base=ev/\off=88) \/(base=l/\off<=16) ->Yj t base off=Yj s base off).
{ intros base off Case;unfold Yj;apply Out;split.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Case as[(-> & ->)|(-> &Off)];cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Case as[(-> & ->)|(-> &Off)];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l,data,n,cap;rewrite(K ev 88 ltac:(auto));split;[exact Field|].
split;[unfold Yfg;rewrite !K by(right;split;[reflexivity|lia]);exact Vec|].
exact(conj Pos(conj Fit(conj Before(conj Span End)))).
Qed.
Theorem Yfbh {F}(s t:state 64 F)ev rec err rv:mapped s ->Ybh s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y0u s ev(w2n rec+104) ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->Y0u t ev(w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Err Run;apply(Yfbg s t ev rec Fr Live);intros a Safe.
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 M);apply(Ycg s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
destruct Live as(l&data&n&cap&_&_&_&_&Lo&Span&End).
exact(proj2(proj2(Yd0j s t ev rec err rv a _ M Empty(conj Ev(conj Cur eq_refl))ltac:(lia)Cells Safe Err Run))).
Qed.
Import QzM Qce.
Theorem Yfbi {F}(s t:state 64 F)ev rec rv:YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y0u s ev(w2n rec+104) ->evaluate(Y4v,s)=(Some(panSem.Return rv),t) ->Y0u t ev(w2n rec+104).
Proof.
intros Fr Cur Live Run;apply(Yfbg s t ev rec Fr Live);intros a Safe.
destruct(YJV s t rec rv Cur Run)as(_& [Equal|(_&Keep)]);
[now rewrite Equal|exact(Keep a(proj2 Safe))].
Qed.
End QbFD.
Module QbFE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV Q5R Q9e QbAF QzM QkT QxC Qw2 Qq5 Qf5 Qe0 QOv Qbu Qbe QdN Qao QcR Qe5 QbG QP2 QdG QbFB QFP Qgx Qd2 Qk1 Q0k QbFD Qa5.
Definition Yfbj(child a:word 64):=Yevf child a \/a=(child+n2w 112)%w.
Lemma Yfbk child rec a:YH child ->w2n rec+104<=w2n child ->Yfbj child a ->YeF child rec a/\w2n child<=w2n a.
Proof.
intros Fr Gap[Field| ->];[exact(Yevg child rec a Fr Gap Field)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split;[split|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;repeat destruct In as[<-|In];try contradiction;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section RegisteredStart.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:= (Yesw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yfbl(s:state 64 F)lower:=forall en,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->forall site f args x body ls rt r z,YGw f=true ->YN site f args ->reached prologue en site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->step x z.
Definition Yfbm(s:state 64 F)lower:=forall en,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->lower<=clock(snd(evaluate(prologue,en))) ->reg en ->forall site f args x body ls rt r z,Yfbd f=true ->YN site f args ->reached YuR(YC2 en msg)site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->reg x ->
(reg z/\forall a,watch a ->memory z a=memory x a) /\
forall owner rec,YF en owner ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y0u z owner(w2n rec+104).
Theorem Yfbn(track:Prop)(s t:state 64 F)child rec ret lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet \/Yfbj child a) ->YF s child ->YH child ->Ybh s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->((Yfbl s lower/\ ~track) \/
(watch(msg+n2w 104)%w/\Yj s msg 104=Word(n2w 0) /\Yj s child 112=Word msg/\Yfbm s lower)) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->
(track ->Y0u s child(w2n rec+104)) ->reg t/\ (forall a,watch a ->memory t a=memory s a) /\ (track ->Y0u t child(w2n rec+104)).
Proof.
intros M Owned Room Before Active Fr Empty Cur Low Gap Sites Run Time Init Seed.
assert(Scratch:forall q(x y:state 64 F)r,mapped x ->YevB x y ->evaluate(q,x)=(r,y) ->
(forall w,Yfbj child w ->memory y w=memory x w) ->step x y).
{ intros q x y r Mx Foot Ex High R.
destruct(YevJ q x y r bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun w=>w2n w+8<=w2n packet)Mx Owned Room(fun _ H=>H)Foot Ex R)as(Ry&Words).
split;[exact Ry|intros w W;destruct(Before w W)as[B|B];[exact(Words w B)|exact(High w B)]]. }
set(Live:=fun x:state 64 F=>track ->Y0u x child(w2n rec+104)).
set(G:=fun x:state 64 F=>reg x/\ (forall a,watch a ->memory x a=memory s a) /\ Live x).
assert(Initial:G s)by(split;[exact Init|split;[reflexivity|exact Seed]]).
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W&V);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|intro T;exact(Yf95 x y child _(f_equal memory E)(V T))]. }
assert(Pass:forall x y,step x y ->(Live x ->Live y) ->G x ->G y).
{ intros x y Step Copy(R&W&V);destruct(Step R)as(End&Move);split;[exact End|split;[intros a A;exact(eq_trans(Move a A)(W a A))|exact(Copy V)]]. }
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte(R&W&V);pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgM x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros;now rewrite Mem;apply W|intro T;exact(Yf95 x y child _ Mem(V T))]]. }
destruct(YTE s t ret(proj1 M)Run)as(en&z&before&last&Entry&C&At&Path&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->Yaf r ->G z).
{ intros r Ev Good;destruct Sites as[(Sites&Off)|(Watched&Zero&Link&Sites)].
2:{ assert(LinkEn:Yj en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Entry)Link)).
assert(Aen:YF en child)by(change(YF(Yl en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(Ycg en child 112 Men Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuR Ykq)(YC2 en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YW1 en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en YuR(YC2 en msg))by(eapply reached_child;[exact Both|constructor]).
refine(Yfbe en z child msg r G Men Aen Den LinkEn Move _ _(Same s en Entry Initial)Ev Good).
- intros x(_&W&_);unfold Yj;rewrite(W _ Watched);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(YaO _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Pre(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(YaO _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx)as((Ry&Keep) &Logs).
split;[exact Ry|split;[intros a A;exact(eq_trans(Keep a A)(proj1(proj2 Px)a A))|]].
intros _;apply(Logs child rec Aen);rewrite(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur. }
assert(Check:Yd0 prologue en G prologue).
{ refine(YZR prologue en G _ _ prologue Men Move _ _ reflected_prologue).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _ Men Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(Ydq prologue_reads(@YbMl F)q Q x y o(proj1 Mx)Ex).
- intros site f args K Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _ Men Visit)as Mx;apply orb_true_iff in K as[Read|Write].
+pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YbMl f Read vs b ls rt L(set_locals ls(dec_clock x))y o(proj1 Mx)Ex).
+apply(Pass x y);[|intros _ T;contradiction|exact Px]. apply(Sites en At Entry site f args x b ls rt o y Write Here Visit Enter Ex Flow).
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ At(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)))as T.
rewrite Run,Ex in T;cbn[snd]in T;lia. }
apply(Check en r z(reached_root _ _) (Same s en Entry Initial)Ev);destruct r;[exact Good|contradiction]. }
assert(Work:G before/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v&Ev&Done&E)|(err&handler&Ev&Err&E&Hcode&Catch)].
- split;[exact(Same z before E(Body _ Ev Logic.I))|].
split;[rewrite(f_equal(@globals _ _)E:globals before=globals z),(proj2(Yd0g en z _ C Ev)),(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur|].
change(mapped(Yl before));rewrite E;exact(YQ _ _ _ _ Ev Men).
- destruct(Yhz handler before err Hcode Err Catch)as(v&ls&u&rv&_&Arg&Hand&Res).
set(h:=set_locals ls(dec_clock handler))in*.
assert(Eh:Yl h=Yl z)by exact E.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite Eh;exact(YQ _ _ _ _ Ev Men)).
pose proof(Yd0g en z _ C Ev)as(A&K).
assert(Ah:YF h child)by(unfold YF;rewrite(f_equal(@globals _ _)Eh:globals h=globals z),A,(f_equal(@globals _ _)Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eh:globals h=globals z),K,(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur).
assert(Em:Ybh h)by(change(Ybh(Yl h));rewrite Eh;refine(Ytt _ en z _ _ _ Ev);change(Ybh(Yl en));now rewrite Entry).
pose proof(YevI h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
pose proof(proj2(YnS h u child rec v rv Yrf handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand))as Keep.
split;[apply(Same u before Res);apply(Pass h u);[exact(Scratch _ h u _ Mh Foot Hand(fun w W=>Keep w(proj1(Yfbk child rec w Fr Gap W))))|intros V H;exact(Yfbh h u child rec v rv Mh Em Fr Ah Kh(V H)Arg Hand)|exact(Same z h Eh(Body _ Ev eq_refl))]|].
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YKU h u child rec rv(proj1 Mh)Ah Kh Hand)))|].
change(mapped(Yl before));rewrite Res;exact(YQ _ _ _ _ Hand Mh). }
destruct Work as(Gb&Kb&Mb);apply(Same last t End);apply(Pass before last);[|intros V H;exact(Yfbi before last child rec ret Fr Kb(V H)Tail)|exact Gb].
destruct(YJV before last rec ret Kb Tail)as(Gl&Stores).
apply(Scratch Y4v before last(Some(panSem.Return ret))Mb);[|exact Tail|].
- split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_&Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top.
rewrite Yq in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros w W;destruct Stores as[E|(_&Keep)];[now rewrite E|exact(Keep w(proj2(proj1(Yfbk child rec w Fr Gap W))))].
Qed.
End RegisteredStart.
End QbFE.
Module QbFF.
Import Qk1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Import Qao QZ1 Qcw Qai Qau QbFE Qce QdZ QaF QbG QbD Qap QZ Qac QkT Qag QlN Qcr QaK Qav Qaa QY.
Local Abbreviation startup:=(Yi guestFn_frame_start).
Local Example driver_arenas_checked:forallb(YaG driver_mark Yl4)(functions guestAst)=true/\
forallb(YaG driver_mark Yjn)(functions guestAst)=true/\
excludes_site driver_mark Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example startup_checked:excludes_site YDc neutral startup=true/\check_live false startup=true/\Yqq startup/\
keeps_key(strlit "ev")Yb6B startup=true/\keeps_key(strlit "cur_cont")Yb6B startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Lemma Yfbo {F}(en mid:state 64 F)child rv:mapped en ->YF en child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->YF mid child.
Proof.
intros M A Run;destruct startup_checked as(_&_&_&Key&_).
exact(eq_trans(Yar _ _(proj1 closed_active_frame)(startup,en)(proj1 M)Key _ _ Run)A).
Qed.
Lemma Yfbp {F}(en mid:state 64 F)rec rv:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros M Cur Run;destruct startup_checked as(_&_&_&_&Key).
exact(eq_trans(Yar _ _(proj2 closed_active_frame)(startup,en)(proj1 M)Key _ _ Run)Cur).
Qed.
Theorem Yfbq {F}(start en mid head:state 64 F)lower child rec rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=clock head ->Yl head=Yl mid ->mapped en ->Ya5 en child rec ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->
(forall a,Yevf child a ->memory mid a=memory en a) ->Ycl head.
Proof.
intros M Base U P Head Cut Frame Me(Active&Cur&Empty&base&sp&cap&fp&top&B&S&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&Hi)Fr Low Gap Run Cells.
destruct driver_arenas_checked as(A&I&Init).
destruct(YkO driver_mark start head driver lower A I eq_refl eq_refl Init ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)M Base U P eq_refl Head Cut)as(h&fp1&top1& (_&Fp1&_) &Arenas).
destruct startup_checked as(No&Marks&Safe&Ke&Kc).
assert(Start:Yd8(w2n child)(globals en))by(exists fp,top;auto).
destruct(YY7 startup en mid(w2n child)_(proj1 Me)No Marks Safe Start Run Logic.I)as(fp2&top2&Fp2&Top2&Ordered).
pose proof(f_equal(@globals 64 F)Frame:globals head=globals mid)as G.
rewrite G in Fp1;rewrite Fp2 in Fp1;injection Fp1 as<-.
assert(Em:Ybh mid)by(exact(Ytt _ en mid _ _ Empty Run)).
assert(W:forall i,List.In i[8;16;232] ->Yj mid child i=Yj en child i).
{ intros i In;apply Cells;exists i;auto. }
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya5(Yl head)child rec);rewrite Frame;change(Ya5 mid child rec).
split;[unfold YF;rewrite(Yar _ _(proj1 closed_active_frame)(startup,en)(proj1 Me)Ke _ _ Run);exact Active|].
split;[rewrite(Yar _ _(proj2 closed_active_frame)(startup,en)(proj1 Me)Kc _ _ Run);exact Cur|split;[exact Em|]].
exists base,sp,cap,fp2,top2;rewrite !W by(cbn;auto);unfold Ybz in Arenas;intuition lia.
Qed.
End QbFF.
Module QbFG.
Import Qk1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Import Qao QZ1 Qcw Qai Qau QbFE Qce QdZ QaF QbG QbD Qap QZ Qac QkT Qag QlN Qcr QaK Qav Qaa QY QlO QOq QbFF QoB QMi Qj4 Qcx Qby Qam.
Local Opaque evaluate Yh guestAst.
Local Example child_start_cap:excludes_site YDc neutral(Yi guestFn_frame_start)=true/\
check_live false(Yi guestFn_frame_start)=true/\Yqq(Yi guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem Yfbr input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yi guestFn_frame_start)head ->mapped head ->Ya5 head child rec ->YH child ->w2n rec+104<=w2n child ->YiC head(Yaa(memory head)child 112) ->evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Ya5 last child rec.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run.
split;[exact(Yfbo head last child ret M Ev Run)|split].
- exact(Yfbp head last rec ret M Cur Run).
- split;[exact(Ytt _ head last _ _ Em Run)|].
apply(YfBP head last child Placed).
+intros a Field.
destruct(Yevg child rec a Fr Gap Field)as(Away&High).
refine(proj2(Y0D head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
set(msg:=Qby.Yaa(memory head)child 112)in*.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(Qcx.Ybp head child 112). }
assert(Q:YiC en msg)by(change(YiC(Yl en)msg);now rewrite Frame).
refine(YfYw input ctxt s0 k en child msg a r t D(Yn _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*destruct Field as(i&Off&Eq);right;exists i;split;[right|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+destruct Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
destruct child_start_cap as(Ex&Live&CapSafe).
assert(Init:Yd8(w2n child)(globals head))by(exists fp,top;auto).
destruct(YY7 _ head last _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)YXR=Some(ValWord f))in Fptr.
rewrite(Yb6C(Yi guestFn_frame_start)head last _(proj1 M)eq_refl Run)in Fptr.
unfold YXR in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
exists fp,sp;intuition lia.
Qed.
End QbFG.
Module QbFH.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QQ1 Qpa Qj4 QbDQ QbFA QO7 Qfq.
Theorem Yfbs input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybo s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->Yet s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydc s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists head last out child cr,reached Ybo s(Yi guestFn_frame_start)head/\
YH child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yet head bs pl rows n bo arr tx log builder rootmsg fence first/\Yg5 head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\
evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yy t=Yy last/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(Ymd s ->YiC head(Yaa(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(YfT4 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en&opened&child&_&_&Open&Active&Fr&SeparatedRanges&_&_& (cr&Low&Gap&Stack) & (Io&Rows) &ready&endcall&rv&After&AF&Scalars&Resumed&Last&HighReady&cm&Ptr&Csep&Room&Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yik opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St&Gr).
destruct(Yfbc Ybo s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site After))Fr Low Gap St(YKV opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io)Gr Scalars Resumed)as(head&last&out&R&Map&S& (Ihead&Gout) &Body&End&HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:Yaa(memory head)child 112=cm).
{ unfold Yaa;rewrite HighHead.
- unfold Yj in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YdEv ready head cm(w2n child)Room ltac:(lia));[rewrite(YbD _ _ _ _ R),(YbD _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End QbFH.
Module QbFI.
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
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import QQ Qaj Qaf Qav Qaa Qao QbL Qco Qcn QfE Qfl Qax QfX Qcs Qad Qae Qc9 QvJ Qag Qmj Qfq QRV Qd6 Qan.
Local Abbreviation startup:=(Yi guestFn_frame_start).
Local Example start_heap_checks:YjY[]startup=true/\Yhm startup=true/\
excludes_site Yl1 Ymb startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Theorem Yfbt input ctxt s0 k head last out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)startup head ->Yet head bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->evaluate(startup,head)=(Some(panSem.Return out),last) ->
(forall hp,Yo head hp ->w2n hp<=scratchStart ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory head a) ->Yet last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D Site Ix Floor Run Words.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(YAV head bs pl rows n bo arr tx log builder msg fence first Ix)as(hp&old&fresh&warm& (H&Al&Lim&BT&TF&FM&Top&End&_) &_).
destruct start_heap_checks as(Marks&Pure&No).
destruct(Yhw startup head last(w2n hp)out C Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Span).
assert(Range:Ygg head).
{ exists hp;split;[exact H|split;[|exact(conj Lim Al)]].
change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)
(startup,head)Site Pure _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite Ptr in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yfaz head last bs pl rows n bo arr tx log builder msg fence first hp stop
Ix H Ptr Align Span _ _ Dom Byte(Words hp H Lim)).
- exact(Yar _ _(proj1 Qc9.block_pointer_after_init)(startup,head)C eq_refl _ _ Run).
- exact(Yar _ _(proj1 QvJ.message_transaction_pointer)(startup,head)C eq_refl _ _ Run).
Qed.
End QbFI.
Module QbFJ.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QQ1 Qpa Qj4 QbDQ QbFA QO7 Qfq QbFG QbFH Qyh.
 
Theorem Yfbu input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybo s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->Yet s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydc s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymd s ->exists head last out child cr,reached Ybo s(Yi guestFn_frame_start)head/\
YH child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yet head bs pl rows n bo arr tx log builder rootmsg fence first/\
Yg5 head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\
YiC head(Yaa(memory head)child 112) /\
evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return out),last) /\
Yy t=Yy last/\ Ya5 t child cr/\
(Yet last bs pl rows n bo arr tx log builder rootmsg fence first ->Ydgg t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q.
destruct(Yfbs input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(head&last&out&child&cr&R&Fr&Sep&Low&Gap&Ih&Live&Body&End&_&Quiet).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site R)as At.
pose proof(Yfbr input ctxt s0 k head last child cr out D At(path_mapped _ _ _ _ M At) (proj1 Live)Fr Gap(Quiet Q)Body)as Placed.
pose proof(Yh7 last t child cr End Placed)as St.
exists head,last,out,child,cr.
split;[exact R|split;[exact Fr|split;[exact Sep|split;[exact Low|split;[exact Gap|]]]]].
split;[exact Ih|split;[exact Live|split;[exact(Quiet Q)|split;[exact Body|split;[exact End|split;[exact St|]]]]]].
intro Il;split;[|exists child,cr;auto].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
pose proof(evaluate_invariants _ _ _ _ Body)as(Dl&_&Bl&_).
apply(lookup_handles_data last t bs pl rows n bo arr tx log builder rootmsg fence first Il End).
- rewrite Dl,Dt,(YbD _ _ _ _ R);reflexivity.
- rewrite Bl,Bt,(reached_byte_order _ _ _ _ R);reflexivity.
Qed.
End QbFJ.
Module QbFK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QacO QJ Qbu QN Qam.
Local Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdu.callees Ykq).
Local Definition Yfbv f:=existsb(fun k=>bool_decide(f=k))dispatch_callees.
Local Example dispatch_before_run_checked:forallb(YaG run_site Yfbv)(functions guestAst)=true/\
reached_prefix_check run_site Yfbv(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)Ykq=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem Yfbw {F}(en caller:state 64 F)site args:code en=Yh ->reached Ykq en site caller ->YN site(strlit "run_precompile")args ->Yy caller=Yy en.
Proof.
intros Code Visit Called.
assert(Mark:run_site site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct dispatch_before_run_checked as(Closed&Prefix).
refine(reached_prefix_sound run_site Yfbv(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)Ykq en(fun s=>Yy s=Yy en)
(fun s t Same Prior=>eq_trans Same Prior)_ _ Closed Ykq Prefix
en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(Ydq _(@YbV F 3)p Pure u t outcome(YP _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YP _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yy t=Yy en).
rewrite(YbV 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.
End QbFK.
Module QbFL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qak Qj4 QY Q8X QbFK Qac QlO QaF QQ QbD Qd2.
 
Definition Yfbx {F} (head:state 64 F) (a:word 64) :=forall site s args ls rt r t,reached(Yi guestFn_frame_start)head site s ->YN site(strlit "run_precompile")args ->QJ.entry_call s(strlit "run_precompile")args Yhh ls rt ->Yy s=Yy head ->evaluate(Yhh,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->memory t a=memory s a.
Lemma Yfby {F}(head mid last:state 64 F)a r:code mid=Yh ->reached(Yi guestFn_frame_start)head Ykq mid ->Yy mid=Yy head ->Yfbx head a ->evaluate(Ykq,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros C Site Data Word Run Flow.
set(P:=fun s:state 64 F=>memory s a=memory mid a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s t E;unfold P;now rewrite(f_equal fst E:memory t=memory s). }
assert(Keep:Yd0 Ykq mid P Ykq).
{ refine(Yyp _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf7 _ YbSd p Q s t rr(YP _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YP _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbSd _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yh(strlit "run_precompile")=Some([(strlit "idx",One)],(Yhh,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yhh ls rt)by(exists vs;auto).
pose proof(Yfbw mid s p args C At Here)as Before.
unfold P in*. rewrite(Word p s args ls rt rr t(Yn _ _ _ _ _ _ Site At)Here Enter(eq_trans Before Data)Body Good);exact H. }
exact(Keep mid r last(reached_root _ _)eq_refl Run Flow).
Qed.
Theorem Yfbz {F}(head last:state 64 F)child rec ret a:mapped head ->Ybh head ->YF head child ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YeF child rec a ->YiC head(Qby.Yaa(memory head)child 112) ->Yfbx head a ->evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->memory last a=memory head a.
Proof.
intros M Em Ev Cur Fr Gap Away Quiet Word Run.
refine(proj2(Y0D head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
assert(Active:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
set(msg:=Qby.Yaa(memory head)child 112)in*.
assert(Ptr:Yj en child 112=panSem.Word msg).
{ change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact(Qcx.Ybp head child 112). }
assert(Q:YiC en msg)by(change(YiC(Yl en)msg);now rewrite Frame).
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YdA2 en t child msg r C Active Ptr Q Good Body)as[(_&Same)|(mid&final&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yays en t child msg r Active Ptr Body Good)as(Domain&_).
pose proof(YW1 en child msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuR Ykq)(YC2 en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached(Yi guestFn_frame_start)head Ykq mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory final).
rewrite(Yfby head mid final a r(YP _ _(proj1 M)_ _ Actual)Actual(eq_trans Same(f_equal(@Yy _)Frame))Word Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End QbFL.
Module QbFM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QacO QJ Qbu QN Qam.
Import QgI QoJ QaO Qbj Qbw.
Local Definition names:=Eval vm_compute in call_closure 5000[](Qdu.callees Yhh).
Local Definition allow f:=existsb(fun k=>bool_decide(f=k))names.
Local Definition off:=excludes_site YL5 allow.
 
Local Definition guarded(p:prog 64):bool:=match p with If _(Seq _(panLang.Return(panLang.Const _)))panLang.Skip=>true|_=>false end.
Local Fixpoint spine(p:prog 64):bool:=if off p then true else match p with|Seq a b=>spine a&&spine b&& (off b||guarded a)
|If _ a b=>spine a&&spine b|Call(Some(_,None))f _=>allow f|_=>false end.
Local Example checked:forallb(YaG YL5 allow)(functions guestAst)=true/\
spine Yhh=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh.
Local Lemma unchanged {F} p(s t:state 64 F):guarded p=true ->evaluate(p,s)=(None,t) ->t=s.
Proof.
intros G E;unfold guarded in G.
repeat match type of G with context[match ?x with _=>_ end]=>destruct x;try discriminate G end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)as[[[guardWord]| | ]|]in E;try discriminate E.
destruct(negb _)in E.
- rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(_,_))as[[outcome|]after]in E;try discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;congruence.
Qed.
Local Lemma origin {F} p:spine p=true ->forall(s:state 64 F)q t,code s=Yh ->reached p s q t ->YL5 q=true ->t=s.
Proof.
pose proof(proj1 checked)as Closed.
induction p;intros Check st site fin C At Mark;cbn[spine]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU _ _ Closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya2 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try reflexivity;pose proof(Yfi _ _ _ _ C Edge)as Cu;repeat rewrite andb_true_iff in Check.
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 R _ _ _ Cu Tail Mark).
apply orb_true_iff in Prefix as[Bad|Good].
*pose proof(YaU _ _ Closed _ _ _ _ Cu Bad Tail);congruence.
*eapply unchanged;eassumption.
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ Closed _ _ _ _ _ _ C E Check)as No end.
pose proof(YaU _ _ Closed _ _ _ _ Cu No Tail);congruence.
Qed.
Theorem Yfc0 {F}(en s:state 64 F)site f args:code en=Yh ->reached Yhh en site s ->YN site f args ->YoT f=true ->s=en.
Proof.
intros Code Visit Called Name.
refine(origin _(proj2 checked)en site s Code Visit _).
destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Name.
Qed.
End QbFM.
Module QbFN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Import QBu QEp LinRel QbDz QbDu Qci Qd0 Qhv SiteTracker QoW Qa2 QFr QbE0.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
 
 
Definition sg:exp 64:=Cmp asm.NotLower(kv "len")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).
Definition SP {F}(nw:word 64)(u:state 64 F):=
(forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w/\w2n w<=w2n nw) /\
(forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w/\w2n w<64) /\
(forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\
FLOOKUP(locals u)(strlit "len")=Some(ValWord nw).
Lemma SP_locals {F} nw(s u:state 64 F):locals u=locals s ->SP nw s ->SP nw u.
Proof. intros L;unfold SP;rewrite L;exact(fun x=>x). Qed.
Definition SI {F} nw(q:prog 64)(u:state 64 F):=SP nw u/\(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).
Example s_decl:FLOOKUP Yh(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yi guestFn_sha256,One)).
Proof. vm_compute;reflexivity. Qed.
 
End QbFN.
Module QbFO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QaSE QayH QAg QAz Qan QbFN QbE0 Qfb QU Qad Qbt SiteTracker QGk QiF QCA Qnr QDM QZ Qak.
Local Opaque evaluate Yh.
Local Example quiet_sha:YeH(strlit "sha256")=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yfc1 {F}(s:state 64 F)src len dst body ls rt out a:mapped s ->YJU s YPc YRC ->QJ.entry_call s(strlit "sha256")[src;len;dst]body ls rt ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->w2n YG<=w2n a ->w2n a+8<=w2n out ->Yod a s body ls.
Proof.
intros M G Call D Fit Above Below r t Run Flow.
pose proof(Yr4 _ _ _ _ _ _(proj1 M)Call quiet_sha)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(YjE(body,set_locals ls(dec_clock s))(proj1 M)Free _ _ Run payload eq_refl). }
pose proof Call as(vs&Args&_).
destruct(QbE0.entry3 s _ _ _ _ _ _ _ _ _ _(proj1 M)s_decl Args Call)as(p&n&o& -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:Ya en(strlit "len")n)by reflexivity.
pose proof(YeTp en t n ret L Run)as Bound.
assert(N:Ya en(strlit "len")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
destruct(YcdK en t YPc YRC out(w2n n)ret M G eq_refl N Bound
ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(_&Frame).
apply Frame;destruct sha_buffers_before_sponge as(A&B).
unfold YcdA,outside_bytes;repeat split;[right;lia|right;lia|left;exact Below].
Qed.
End QbFO.
Module QbFP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QaSE QayH QAg QAz Qan QbFN QbE0 Qfb QU Qad Qbt SiteTracker QGk QiF QCA Qnr QDM QZ Qak.
Local Opaque evaluate Yh.
Import Qjq Qj0 Qd0 QoW Qbe QbFO.
Local Definition pre_sha:=Yi guestFn_pre_sha256.
Definition Yfc2 {F}(en:state 64 F)low:Prop:=forall z y sh xs tail,reached pre_sha en(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yo z hp/\ low<=w2n hp<=scratchStart.
Lemma Yfc3 {F}(s t:state 64 F)body ls rt v hp:code s=Yh ->Yo s hp ->w2n hp<=scratchStart ->QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->v=ValWord hp/\w2n hp+32<=dimword 64.
Proof.
intros C Ptr High(vs& [= <-] &L&_)E.
assert(D:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
destruct(YdU entry t(n2w 32)v C eq_refl E)as(p&P&Size&Fit&V&_).
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
split;[exact V|assert(Room:scratchStart+32<=dimword 64)by(vm_compute;discriminate);lia].
Qed.
Theorem Yfc4 {F}(en s:state 64 F)low site args:code en=Yh ->Yfc2 en low ->lreach pre_sha en site s ->YN site(strlit "sha256")args ->exists out,Ya s(strlit "out")out/\low<=w2n out/\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here.
destruct(YlZ _ _ _ _ _ _ _ R)as[(-> &_)|(v&E&Sh&A)];[contradiction|].
destruct(YlZ _ _ _ _ _ _ _ A)as[(-> &_)|(v1&E1&Sh1&B)];[contradiction|].
destruct(YgU _ _ _ _ _ _ _ _ B)as[(-> &_)|(bd&ls&rt&val&u&Enter&Run&Sv&Sr&SeqAt)];[destruct Here as[Bad _];discriminate Bad|].
destruct(YeD _ _ _ _ _ SeqAt)as[(-> &_)|[Left|(m&Pay&Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];discriminate Bad. }
assert(Seen:reached pre_sha en(DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)]
(match Yi guestFn_pre_sha256 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end))m).
{ apply Yac;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp&Ptr&Low&High).
destruct(YgU _ _ _ _ _ _ _ _ Alloc)as[(-> &_)|(ab&al&ar&ret&fin&Ent&Eval&_&_&Tail)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(Yfc3 m fin ab al ar ret hp(YP _ _ C _ _ Seen)Ptr High Ent Eval)as(-> &Fit).
exists hp;split;[|auto].
unfold Ya;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(YiR(strlit "out")root _ _ _ ltac:(vm_compute;reflexivity)Tail)end;reflexivity.
Qed.
End QbFP.
Module QbFQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QaSE QayH QAg QAz Qan QbFN QbE0 Qfb QU Qad Qbt SiteTracker QGk QiF QCA Qnr QDM QZ Qak.
Local Opaque evaluate Yh.
Import Qjq Qj0 Qd0 QoW Qbe QbFO QbFP.
Local Definition pre_sha:=Yi guestFn_pre_sha256.
Local Lemma direct {F} root(start:state 64 F)b en p s:act(fun _=>true)root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.
Theorem Yfc5 {F}(caller:state 64 F)args ls rt ev a low:mapped caller ->YJU caller YPc YRC ->QJ.entry_call caller(strlit "pre_sha256")args pre_sha ls rt ->YF caller ev ->YH ev ->w2n a<w2n ev ->w2n YG<=w2n a ->w2n a+8<=low ->Yfc2(set_locals ls(dec_clock caller))low ->Yod a caller pre_sha ls.
Proof.
intros M G Enter Active Fr Below Above Bound Floor r t Run Flow.
pose proof(proj1 M)as C.
assert(Name:YoT(strlit "pre_sha256")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in*.
refine(YeSn(fun _=>true)pre_sha en a C(checked_callee _ _ _ _ _ _ C Enter)
(YeSr _ _ _ _ _ _ C Name Enter)_ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[pre_sha Yi guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(YeSt caller s _ _ _ _ _ _ _ _ dst v ev a
C Name Enter Active(YjX _ _ _ _ _ _ _ At)Fr(or_introl Below)_ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(Yc2 pre_sha en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[pre_sha Yi guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[YN]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+intros res last Eval _;destruct Invoke as(vs&_&L&_);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(YbV 3(strlit "words_of")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals als(dec_clock s))last res Cs Eval)).
+pose proof(YCs _ _ _ _ _ _ ev C Name Enter Active _ _(YjX _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(YeT4 s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq
by(destruct Fr as(_&Roof&_);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+intros res last Eval _;exact(YeT3 s last(strlit "alloc")_ _ _ _ _ Cs
ltac:(vm_compute;reflexivity)Invoke Eval a).
+destruct(Yfc4 en s low _ _ C Floor R(conj eq_refl eq_refl))as(out&L&Low&Fit).
refine(Yfc1 s _ _ _ bd als art out a(path_mapped pre_sha en _ _ M(Yac _ _ _ _ R))_ Invoke L Fit Above ltac:(lia)).
destruct G as(Gs&Gp);split.
*rewrite(YdPR(strlit "sha_st")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity)R);exact Gs.
*rewrite(YdPR(strlit "sha_pad")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity)R);exact Gp.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbFQ.
Module QbFR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP Qag QCQ Qq6 QgC.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QayF QaHm Qc5 QU QaZ QAg QaB QaY Qa0 Qay Qds Qot QbJ QdS Qbb Qnh Qfu Qhv QE6 QZ Qag Qq6 QeA QayG.
Local Opaque Yh guestAst evaluate dispatcher.
Import QIK.
 
Theorem Yfc6 {F}(s t:state 64 F)o i:code s=Yh ->Ya s(strlit "out")o ->Ya s(strlit "i")(n2w i) ->i<=5 ->w2n o+20<=dimword 64 ->evaluate(YeTY,s)=(None,t) ->forall a:word 64,(w2n a+8<=w2n o \/w2n o+20<=w2n a) ->memory t a=memory s a.
Proof.
remember(5-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C O I Le Fit E.
assert(G:eval s(Cmp asm.Less(loc "i")(Const(n2w 5)))=Some(ValWord(if i<?5 then n2w 1 else n2w 0))).
{ cbn[eval loc];unfold Ya in I;rewrite I;cbn[asm.word_cmp ValWord];rewrite YeTi by lia;destruct(i<?5);reflexivity. }
unfold YeTY in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(N.ltb_spec i 5)as[More|Done].
2:{ injection E as<-;intros a _;reflexivity. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YeTX,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfT YeTX eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya3 _ _ _ _ Row)as(v&Call&Inc).
assert(D:eval s(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)).
{ unfold Ya in O,I;cbn[eval loc extra.OPT_MMAP];rewrite O,I;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(W4:w2n(o+(n2w i*n2w 4))%w=w2n o+4*i).
{ assert(Mi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd;rewrite YXm;rewrite ?Mi;change(w2n(n2w 4:word 64))with 4;try lia. }
destruct(Yc3a _ _ _ _ _ little_word_decl ltac:(discriminate)Yc3b F(dec_clock s)v _ _ _ C(D:eval(dec_clock s)(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w))ltac:(rewrite W4;lia)Call)as(L&Wv).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcY _ _ _ _ Inc)as(y&Add& ->);rewrite(Ybe _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))v)in*.
assert(On:Ya next(strlit "out")o)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _)as[Q|_];[discriminate Q|exact O]).
pose proof(IH(5-(i+1))ltac:(lia)next(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)On eq_refl ltac:(lia)Fit E)as Wt.
intros a Ba;change(memory t a=memory s a);rewrite(Wt a Ba);change(memory v a=memory(dec_clock s)a);apply Wv;rewrite W4;lia.
Qed.
Definition Yfc7(a h x pad o:word 64):=w2n h+40<=w2n a/\w2n x+128<=w2n a/\w2n pad+128<=w2n a/\(w2n a+8<=w2n o \/w2n o+20<=w2n a).
Lemma Yfc8 {F}(s t:state 64 F)h x pad o total ret:code s=Yh ->YD8 s h x pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")o ->
(total=64 \/total=128) ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(YeTa,s)=(Some(panSem.Return ret),t) ->forall a,Yfc7 a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Tot O Size PadFit OutFit Run a(Ah&Ax&Ap&Ao).
pose proof RG as(Gh&Gx&Gp).
destruct(YaD(discard "st_le64" _)_ s t ret eq_refl Run)as(u&St&R).
assert(D:eval s(Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)])=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ya in Tot;cbn[eval extra.OPT_MMAP loc rg];rewrite Gp,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yq;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Yc3a _ _ _ _ _ st64_decl ltac:(discriminate)Yc3d F s u _ _ _ C D ltac:(rewrite P;lia)St)as(Lu&Wu).
assert(RGu:YD8 u h x pad)by exact(keep3(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])s u None h x pad C ltac:(vm_compute;reflexivity)St RG).
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
destruct(YaD(YeTZ(rg "rmd_pad"))_ u t ret eq_refl R)as(v&First&More).
destruct(YeTf u v _ h x Cu(proj1 RGu)(proj1(proj2 RGu))First)as(Lv&Wv).
assert(RGv:YD8 v h x pad)by exact(keep3(YeTZ(rg "rmd_pad"))u v None h x pad Cu ltac:(vm_compute;reflexivity)First RGu).
assert(Cv:code v=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
destruct(YaD(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(YeTZ(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)_ v t ret eq_refl More)as(z&Second&Tail).
assert(SF:locals z=locals v/\code z=Yh/\memory z a=memory v a).
{ destruct(Yqs _ _ _ _ Second)as[(w&_&_&Call)| ->];[|split;[reflexivity|split;[exact Cv|reflexivity]]].
destruct(YeTf v z _ h x Cv(proj1 RGv)(proj1(proj2 RGv))Call)as(Lz&Wz).
split;[exact Lz|split;[rewrite(evaluate_code_invariant _ _ _ _ Call);exact Cv|exact(Wz a Ah Ax)]]. }
destruct SF as(Lz&Cz&Wz).
destruct(YaD(Assign Local(strlit "i")(Const(n2w 0)))_ z t ret eq_refl Tail)as(y&As&Tail2).
destruct(YcY _ _ _ _ As)as(val&Ev& ->);cbn[eval]in Ev;injection Ev as<-.
destruct(Qay.Ydv YeTY _ _ t ret(fun x0 y0 v0 X=>YfT YeTY eq_refl x0 y0 _ X)Tail2)as(w&Out&Ret).
assert(Oy:Ya(set_var(strlit "i")(ValWord(n2w 0))z)(strlit "out")o).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Lz,Lv,Lu;exact O. }
pose proof(Yfc6(set_var(strlit "i")(ValWord(n2w 0))z)w o 0 Cz Oy eq_refl ltac:(lia)OutFit Out a Ao)as Ww.
rewrite(Ypj _ _ _ Ret);change(memory w a=memory s a);rewrite Ww;change(memory z a=memory s a);rewrite Wz,(Wv a Ah Ax).
apply Wu;rewrite P;lia.
Qed.
Lemma Yfc9 {F}(s t:state 64 F)h x pad o r ret:code s=Yh ->YD8 s h x pad ->Ya s(strlit "rem")(n2w r) ->r<64 ->Ya s(strlit "out")o ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(YeTb,s)=(Some(panSem.Return ret),t) ->forall a,Yfc7 a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Rem Small O PadFit OutFit E a Ab.
pose proof RG as(Gh&Gx&Gp).
destruct(YaD(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YPC s u(rg "rmd_pad")(Const(n2w 128))pad 128 C Gp eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaD copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact C).
assert(RGu:YD8 u h x pad)by(unfold YD8;rewrite Gu;exact RG).
assert(Pu:eval u(rg "rmd_pad")=Some(ValWord pad))by exact(proj2(proj2 RGu)).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w r)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w r)));rewrite Lu;exact Rem).
pose proof(QeA.copy_call_range u v(rg "rmd_pad")(Op asm.Add[loc "p";loc "i"])(loc "rem")pad r Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(RGv:YD8 v h x pad)by exact(keep3 copy u v None h x pad Cu ltac:(vm_compute;reflexivity)Copy RGu).
pose proof(YhL _ _ _ _ Copy)as Lv.
assert(Cv:code v=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
destruct(Yb90 _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v(Op asm.Add[rg "rmd_pad";loc "rem"])=Some(ValWord(pad+n2w r)%w)).
{ cbn[eval extra.OPT_MMAP rg loc];rewrite(proj2(proj2 RGv));change(FLOOKUP(locals v)(strlit "rem"))with(FLOOKUP(locals v)(strlit "rem"));rewrite Lv,Lu,Rem.
change(Some(ValWord(pad+(n2w r+n2w 0))%w)=Some(ValWord(pad+n2w r)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w r)%w=w2n pad+r)by(apply Yq;lia).
destruct(YEV _(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaD(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)YeTa head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")o).
{ destruct(Yqs _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(YcY _ _ _ _ A)as(y& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Tag);exact Cv).
assert(RGq:YD8 q h x pad)by(unfold YD8;rewrite Gq,Gz;exact RGv).
pose proof(Yfc8 q fin h x pad o total ret Cq RGq Tq Oq Sz PadFit OutFit End a Ab)as Wf.
destruct Ab as(_&_&Ap&_).
change(memory fin a=memory s a);rewrite Wf,Mq.
rewrite Wz by lia;rewrite Wv by lia;apply Wu;lia.
Qed.
Theorem YfcA {F}(s t:state 64 F)h x pad o n ret:code s=Yh ->YD8 s h x pad ->Ya s(strlit "out")o ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->w2n h+40<=dimword 64 ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(Yi guestFn_ripemd160,s)=(Some(panSem.Return ret),t) ->forall a,Yfc7 a h x pad o ->memory t a=memory s a.
Proof.
intros C RG O N Width HFit PadFit OutFit E a Ab.
pose proof RG as(Gh&Gx&Gp).
destruct rmd_shape as(c0&c1&c2&c3&c4&Sh);rewrite Sh in E.
pose proof Ab as(Ah&_&_&_).
assert(Wk:forall k,k+8<=40 ->w2n(h+n2w k)%w=w2n h+k)by(intros k K;apply Yq;lia).
destruct(YeTd s _(rg "rmd_h")_ _ _ h(w2n h+40)C(Gh:eval s(rg "rmd_h")=Some(ValWord h))ltac:(lia)E)as(u1&E1&L1&G1&C1&W1).
destruct(YeTd u1 _ _ _ _ _ _(w2n h+40)C1(YeTe u1(rg "rmd_h")h(n2w 8)ltac:(change(FLOOKUP(globals u1)(strlit "rmd_h")=Some(ValWord h));rewrite G1;exact Gh))ltac:(rewrite(Wk 8)by lia;lia)E1)as(u2&E2&L2&G2&C2&W2).
destruct(YeTd u2 _ _ _ _ _ _(w2n h+40)C2(YeTe u2(rg "rmd_h")h(n2w 16)ltac:(change(FLOOKUP(globals u2)(strlit "rmd_h")=Some(ValWord h));rewrite G2,G1;exact Gh))ltac:(rewrite(Wk 16)by lia;lia)E2)as(u3&E3&L3&G3&C3&W3).
destruct(YeTd u3 _ _ _ _ _ _(w2n h+40)C3(YeTe u3(rg "rmd_h")h(n2w 24)ltac:(change(FLOOKUP(globals u3)(strlit "rmd_h")=Some(ValWord h));rewrite G3,G2,G1;exact Gh))ltac:(rewrite(Wk 24)by lia;lia)E3)as(u4&E4&L4&G4&C4&W4).
destruct(YeTd u4 _ _ _ _ _ _(w2n h+40)C4(YeTe u4(rg "rmd_h")h(n2w 32)ltac:(change(FLOOKUP(globals u4)(strlit "rmd_h")=Some(ValWord h));rewrite G4,G3,G2,G1;exact Gh))ltac:(rewrite(Wk 32)by lia;lia)E4)as(u5&E5&L5&G5&C5&W5).
assert(RG5:YD8 u5 h x pad)by(unfold YD8;rewrite G5,G4,G3,G2,G1;exact RG).
assert(Lk:forall k,FLOOKUP(locals u5)k=FLOOKUP(locals s)k)by(intro k;rewrite L5,L4,L3,L2,L1;reflexivity).
assert(M5:memory u5 a=memory s a)by(rewrite W5,W4,W3,W2,W1 by lia;reflexivity).
unfold YeTc in E5.
destruct(returned_decl _ _ _ _ _ _ _ E5)as(v0&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qay.Ydv YeTW _ head fin ret(fun x0 y v X=>YfT YeTW eq_refl x0 y _ X)Phase)as(z&Blocks&After).
assert(Nh:Ya head(strlit "n")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact N).
pose proof(YeTU head z(strlit "n")(strlit "ripemd160_block")
[rg "rmd_h";Op asm.Add[loc "p";loc "i"]](n2w n)0 ltac:(discriminate)Nh eq_refl Blocks)as Small.
rewrite w2n_n2w,N.mod_small in Small by exact Width.
destruct(YeTh head z h x pad n 0 C5 RG5 Nh eq_refl ltac:(lia)Small Blocks)as(j&Iz&Le&R&RGz&Keys&Wz).
assert(Nz:Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact Nh).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
unfold Ya in Iz,Nz;cbn[eval extra.OPT_MMAP loc]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Ob:Ya b(strlit "out")o).
{ unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact O. }
assert(Cz:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Blocks);exact C5).
pose proof(Yfc9 b last h x pad o(n-j)ret Cz RGz eq_refl R Ob PadFit OutFit Body a Ab)as Wt.
destruct Ab as(_&Ax&_&_).
change(memory last a=memory s a);rewrite Wt;change(memory z a=memory s a);rewrite Wz by lia;exact M5.
Qed.
End QbFR.
Module QbFS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt Qv4 QY2 QBB QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Import QBu QEp LinRel QbDz QbDu Qci Qd0 Qhv SiteTracker QoW Qa2 QFr QbE0 QbFN Qq6.
Open Scope N_scope.
 
Local Opaque Yh guestAst evaluate dispatcher.
Definition rS:=[strlit "rmd_f";strlit "rmd_k";strlit "rmd_kp"].
 
 
Definition rh:exp 64:=Var Global(strlit "rmd_h").
Definition rpad:exp 64:=Var Global(strlit "rmd_pad").
Definition rg1:exp 64:=Cmp asm.NotLower(kv "n")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).
Definition rLb:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;Op asm.Add[kv "p";kv "i"]])
(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 64)])).
Definition rW1:prog 64:=While rg1 rLb.
Definition rg2:exp 64:=Cmp asm.Less(kv "i")(panLang.Const(n2w 5)).
Definition rL2:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "st_le32")[Op asm.Add[kv "out";Panop Mul[kv "i";panLang.Const(n2w 4)]];panLang.Load One(Op asm.Add[rh;Panop Mul[kv "i";panLang.Const(n2w 8)]])])
(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])).
Definition rW2:prog 64:=While rg2 rL2.
Definition rIt:prog 64:=If(Cmp asm.NotLower(kv "rem")(panLang.Const(n2w 56)))(Assign Local(strlit "total")(panLang.Const(n2w 128)))panLang.Skip.
Definition rT:prog 64:=Seq rIt(Seq(panLang.Call(Some(None,None))(strlit "st_le64")[Op asm.Sub[Op asm.Add[rpad;kv "total"];panLang.Const(n2w 8)];panLang.Shift ast.Lsl(kv "n")(panLang.Const(n2w 3))])
(Seq(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;rpad])
(Seq(If(Cmp asm.Equal(kv "total")(panLang.Const(n2w 128)))(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;Op asm.Add[rpad;panLang.Const(n2w 64)]])panLang.Skip)
(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq rW2(panLang.Return(panLang.Const(n2w 0)))))))).
Definition rR:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[rpad;panLang.Const(n2w 128)])
(Seq(panLang.Call(Some(None,None))(strlit "memcpy")[rpad;Op asm.Add[kv "p";kv "i"];kv "rem"])
(Seq(StoreByte(Op asm.Add[rpad;kv "rem"])(panLang.Const(n2w 128)))(Dec(strlit "total")One(panLang.Const(n2w 64))rT))).
Definition rB:prog 64:=Seq(panLang.Store rh(panLang.Const(n2w 1732584193)))
(Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 8)])(panLang.Const(n2w 4023233417)))
(Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 16)])(panLang.Const(n2w 2562383102)))
(Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 24)])(panLang.Const(n2w 271733878)))
(Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 32)])(panLang.Const(n2w 3285377520)))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq rW1(Dec(strlit "rem")One(Op asm.Sub[kv "n";kv "i"])rR))))))).
Definition RP {F}(nw:word 64)(u:state 64 F):=
(forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w/\w2n w<64) /\
(forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\
FLOOKUP(locals u)(strlit "n")=Some(ValWord nw).
Definition Pi {F}(nw:word 64)(u:state 64 F):=forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w/\w2n w<=w2n nw.
Definition rcls(q:prog 64):nat:=match q with|Seq(While(Cmp asm.Less _ _)_)_=>1|While(Cmp asm.Less _ _)_=>1|Seq(panLang.Call _ f _)(Assign _ _ _)=>if bool_decide(f=strlit "st_le32")then 2 else 0|panLang.Call _ f _=>if bool_decide(f=strlit "st_le32")then 2 else 0|Assign _ _(Op asm.Add[_;panLang.Const k])=>if w2n k=?1 then 3 else 0|panLang.Return _=>3|_=>0 end.
Definition RI {F} nw(q:prog 64)(u:state 64 F):=RP nw u/\(rcls q=0%nat ->Pi nw u) /\
(rcls q=1%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<=5) /\
(rcls q=2%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<5) /\
(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).
Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Example r_decl:FLOOKUP Yh(strlit "ripemd160")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_ripemd160,One)).
Proof. vm_compute;reflexivity. Qed.
 
End QbFS.
Module QbFT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QaSE QayH QAg QAz Qan QbFN QbE0 Qfb QU Qad Qbt SiteTracker QGk QiF QCA Qnr QDM QZ Qak.
Local Opaque evaluate Yh.
Import QIK QbFR QbFS Qacp.
Local Example quiet_rmd:YeH(strlit "ripemd160")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfcB {F}(s:state 64 F)src len dst body ls rt out a h x pad:code s=Yh ->YD8 s h x pad ->QJ.entry_call s(strlit "ripemd160")[src;len;dst]body ls rt ->eval s dst=Some(ValWord out) ->w2n out+20<=dimword 64 ->w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=w2n out ->Yod a s body ls.
Proof.
intros M G Call D Fit H X P Below r t Run Flow.
pose proof(Yr4 _ _ _ _ _ _ M Call quiet_rmd)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(YjE(body,set_locals ls(dec_clock s))M Free _ _ Run payload eq_refl). }
pose proof Call as(vs&Args&_).
destruct(QbE0.entry3 s _ _ _ _ _ _ _ _ _ _ M r_decl Args Call)as(p&n&o& -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:Ya en(strlit "n")n)by reflexivity.
assert(N:Ya en(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
refine(YfcA en t h x pad out(w2n n)ret M G eq_refl N(w2n_lt n)_ _ Fit Run a _);[lia|lia|].
unfold Yfc7;auto.
Qed.
Lemma YfcC {F}(s:state 64 F)body ls rt out a:code s=Yh ->Ya s(strlit "out")out ->QJ.entry_call s(strlit "memzero")[Var Local(strlit "out");panLang.Const(n2w 12)]body ls rt ->w2n out+32<=dimword 64 ->w2n a+8<=w2n out ->Yod a s body ls.
Proof.
intros C O Entry Fit Before r t Run _.
pose proof(checked_callee _ _ _ _ _ _ C Entry)as Ch.
destruct Entry as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in O;rewrite O in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
exact(Yg3 _ en a C(YdBy en out 12 a eq_refl eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)(or_introl Before))
(_,en)(reached_root _ _)Ch r t Run).
Qed.
End QbFT.
Module QbFU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QaSE QayH QAg QAz Qan QbFN QbE0 Qfb QU Qad Qbt SiteTracker QGk QiF QCA Qnr QDM QZ Qak.
Local Opaque evaluate Yh.
Import Qjq Qj0 Qd0 QoW Qbe QbFO QbFP QIK QbFT.
Local Definition YfcD:=Yi guestFn_pre_ripemd160.
Definition YfcE {F}(en:state 64 F)low:Prop:=forall z y sh xs tail,reached YfcD en(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yo z hp/\ low<=w2n hp<=scratchStart.
Theorem YfcF {F}(en s:state 64 F)low site args name:code en=Yh ->YfcE en low ->lreach YfcD en site s ->YN site name args ->(name=strlit "memzero" \/name=strlit "ripemd160") ->exists out,Ya s(strlit "out")out/\low<=w2n out/\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here Kind.
destruct(YlZ _ _ _ _ _ _ _ R)as[(-> &_)|(v&E&Sh&A)];[contradiction|].
destruct(YlZ _ _ _ _ _ _ _ A)as[(-> &_)|(v1&E1&Sh1&B)];[contradiction|].
destruct(YgU _ _ _ _ _ _ _ _ B)as[(-> &_)|(bd&ls&rt&val&u&Enter&Run&Sv&Sr&SeqAt)];[destruct Here as[Bad _];destruct Kind;congruence|].
destruct(YeD _ _ _ _ _ SeqAt)as[(-> &_)|[Left|(m&Pay&Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];destruct Kind;congruence. }
assert(Seen:reached YfcD en(DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)]
(match Yi guestFn_pre_ripemd160 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end))m).
{ apply Yac;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp&Ptr&Low&High).
destruct(YgU _ _ _ _ _ _ _ _ Alloc)as[(-> &_)|(ab&al&ar&ret&fin&Ent&Eval&_&_&Tail)].
{ destruct Here as[Bad _];destruct Kind;congruence. }
destruct(Yfc3 m fin ab al ar ret hp(YP _ _ C _ _ Seen)Ptr High Ent Eval)as(-> &Fit).
exists hp;split;[|auto].
unfold Ya;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(YiR(strlit "out")root _ _ _ ltac:(vm_compute;reflexivity)Tail)end;reflexivity.
Qed.
Local Lemma direct {F} root(start:state 64 F)b en p s:act(fun _=>true)root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.
Theorem YfcG {F}(caller:state 64 F)args ls rt ev a low h x pad:code caller=Yh ->YD8 caller h x pad ->QJ.entry_call caller(strlit "pre_ripemd160")args YfcD ls rt ->YF caller ev ->YH ev ->w2n a<w2n ev ->w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=low ->YfcE(set_locals ls(dec_clock caller))low ->Yod a caller YfcD ls.
Proof.
intros C G Enter Active Fr Below H X P Bound Floor r t Run Flow.
assert(Name:YoT(strlit "pre_ripemd160")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in*.
refine(YeSn(fun _=>true)YfcD en a C(checked_callee _ _ _ _ _ _ C Enter)
(YeSr _ _ _ _ _ _ C Name Enter)_ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[YfcD Yi guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(YeSt caller s _ _ _ _ _ _ _ _ dst v ev a
C Name Enter Active(YjX _ _ _ _ _ _ _ At)Fr(or_introl Below)_ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(Yc2 YfcD en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[YfcD Yi guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[YN]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+intros res last Eval _;destruct Invoke as(vs&_&L&_);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(YbV 3(strlit "words_of")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals als(dec_clock s))last res Cs Eval)).
+pose proof(YCs _ _ _ _ _ _ ev C Name Enter Active _ _(YjX _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(YeT4 s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq
by(destruct Fr as(_&Roof&_);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+intros res last Eval _;exact(YeT3 s last(strlit "alloc")_ _ _ _ _ Cs
ltac:(vm_compute;reflexivity)Invoke Eval a).
+destruct(YfcF en s low _ _(strlit "memzero")C Floor R(conj eq_refl eq_refl)(or_introl eq_refl))as(out&L&Low&Fit).
exact(YfcC s bd als art out a Cs L Invoke Fit ltac:(lia)).
+destruct(YfcF en s low _ _(strlit "ripemd160")C Floor R(conj eq_refl eq_refl)(or_intror eq_refl))as(out&L&Low&Fit).
assert(Add:w2n(out+n2w 12)%w=w2n out+12)by(apply Yq;lia).
refine(YfcB s _ _ _ bd als art(out+n2w 12)%w a h x pad Cs _ Invoke _ ltac:(lia)H X P ltac:(lia)).
*destruct G as(Gh&Gx&Gp);split;[|split].
-- rewrite(YdPR(strlit "rmd_h")12 YfcD en _ _ C ltac:(vm_compute;reflexivity)R);exact Gh.
-- rewrite(YdPR(strlit "rmd_x")12 YfcD en _ _ C ltac:(vm_compute;reflexivity)R);exact Gx.
-- rewrite(YdPR(strlit "rmd_pad")12 YfcD en _ _ C ltac:(vm_compute;reflexivity)R);exact Gp.
*unfold Ya in L;cbn[eval extra.OPT_MMAP];rewrite L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbFU.
Module QbFV.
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
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby QZ Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QbFQ Qan QiF QIK QbFU QJJ.
Local Opaque evaluate.
Import Qq6 Qag.
 
Definition YG4 {F}(s:state 64 F)(limit:N):Prop:=forall g c v,List.In(g,c)
[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->FLOOKUP(globals s)g=Some(ValWord v) ->w2n v+c<=limit.
Local Lemma YfcH g c:List.In(g,c)[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->List.In(g,c)statT.
Proof. unfold statT;cbn[List.In];tauto. Qed.
Theorem YfcI {F} root(start:state 64 F)p s lo hi:code start=Yh ->root_keeps root=true ->reached root start p s ->YG4 start lo ->lo<=hi ->YG4 s hi.
Proof.
intros C Keeps R Buffers Le g c v I G.
pose proof(YfcH g c I)as Member.
unfold root_keeps in Keeps;rewrite forallb_forall in Keeps.
rewrite(proj2(Yal _ _(YGJ g c Member)_ _ _ _ C(Keeps(g,c)Member)R))in G.
exact(N.le_trans _ _ _(Buffers g c v I G)Le).
Qed.
Lemma YfcJ {F}(s:state 64 F) (a:word 64)h x pad:YG4 s(w2n a) ->YD8 s h x pad ->w2n h+40<=w2n a/\ w2n x+128<=w2n a/\ w2n pad+128<=w2n a.
Proof.
intros Rooms(H&X&P);split;[|split].
- exact(Rooms _ 40 _(or_intror(or_introl eq_refl))H).
- exact(Rooms _ 128 _(or_introl eq_refl)X).
- exact(Rooms _ 128 _(or_intror(or_intror(or_introl eq_refl)))P).
Qed.
End QbFV.
Module QbFW.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qq6 QCQ QiF Qag QdN Qbu Qah Qbn Qao QJ Qaf QN QT Qcd QaS Qad Qae Qfb QaU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F)key span value:evaluate(Yls key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold Yls in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.
 
Definition YfcK {F}(s:state 64 F)key span floor:Prop:=exists hp,Yo s hp/\floor<=w2n hp<=w2n Yz/\
forall v,FLOOKUP(globals s)key=Some(ValWord v) ->w2n v+span<=w2n hp.
Local Definition no_calls(_:funname):=false.
Local Lemma YfcL key:forallb(entry_ok key no_calls)(functions guestAst)=true.
Proof. apply forallb_forall;intros x _;reflexivity. Qed.
Definition cursor_leaf key span(q:prog 64):bool:=
(keeps_key key no_calls q&&keeps_key(strlit "heap_ptr")no_calls q) ||match gapat q with|Some(g,Const n)=>bool_decide(g<>strlit "heap_ptr") &&
(bool_decide(g<>key) || (span<=?w2n n))
|_=>false end.
Theorem YfcM {F} p(s t:state 64 F)key span floor ret:key<>strlit "heap_ptr" ->code s=Yh ->YeN(cursor_leaf key span)no_calls p=true ->YfcK s key span floor ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YfcK t key span floor.
Proof.
intros Diff C Check Init Run.
assert(Same:forall(x y:state 64 F),Yy y=Yy x ->YfcK x key span floor ->YfcK y key span floor).
{ intros x y Eq;unfold YfcK,Yo;rewrite(f_equal snd Eq:globals y=globals x);auto. }
refine(Yyp p s(fun st=>YfcK st key span floor)Same(cursor_leaf key span)no_calls _ _ p Check s _ t(reached_root _ _)Init Run Logic.I).
2:{ intros q f args Bad;discriminate Bad. }
intros q Leaf x o y At(hp&Ptr& (Low&High) &Old)E Flow.
pose proof(YP _ _ C _ _ At)as Cx.
unfold cursor_leaf in Leaf;apply orb_true_iff in Leaf as[Keep|Alloc].
- apply andb_true_iff in Keep as(K&H).
exists hp;unfold Yo;rewrite(Yar _ _(YfcL _) (q,x)Cx H _ _ E),
(Yar _ _(YfcL _) (q,x)Cx K _ _ E);auto.
- destruct(gapat q)as[[g arg]|]eqn:A;[|discriminate Alloc].
destruct arg;try discriminate Alloc.
apply andb_true_iff in Alloc as(Fresh&Size);apply bool_decide_spec in Fresh.
pose proof(YdjX q g(Const w)A)as ->.
replace w with(n2w(w2n w):word 64)in E by apply n2w_w2n.
destruct o as[[| | | |value|tag exc|evt]|];cbn[YaX QaU.Yaf]in Flow;try contradiction.
+exact(False_rect _(allocated_statement_has_no_return x y g(w2n w)value E)).
+subst tag;exfalso;exact(YjE(Yls g(w2n w),x)Cx
ltac:(vm_compute;reflexivity)_ _ E exc eq_refl).
+destruct(Ysx x y g(w2n w)hp Cx Ptr High(w2n_lt w)E)as(Grow&Max&_&G).
exists(Yab hp(n2w(w2n w)));split.
*unfold Yo;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
*split;[lia|];intros v Bind;rewrite G,!FLOOKUP_UPDATE in Bind.
destruct(decide(g=key))as[Eq|Ne].
-- injection Bind as<-;apply orb_true_iff in Size as[Bad|Fits].
++apply bool_decide_spec in Bad;congruence.
++apply N.leb_le in Fits;lia.
-- destruct(decide _);[congruence|];specialize(Old v Bind);lia.
Qed.
End QbFW.
Module QbFX.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qq6 QCQ QiF Qag QdN Qbu Qah Qbn Qao QJ Qaf QN QT Qcd QaS Qad Qae Qfb QaU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QbFW QbFV Qay.
Definition YWI:=
[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition YfcN:prog 64:=Call(Some(None,None))(strlit "ripemd160_init")[].
Definition YfcO:prog 64:=Call(Some(None,None))(strlit "blake2_init")[].
Local Definition checks p:=forallb(fun gc=>bool_decide(fst gc<>strlit "heap_ptr") &&YeN(cursor_leaf(fst gc)(snd gc))(fun _=>false)p)YWI.
Local Example init_checks:checks(Yi guestFn_ripemd160_init)=true/\
checks(Yi guestFn_blake2_init)=true/\
FLOOKUP Yh(strlit "ripemd160_init")=Some([],(Yi guestFn_ripemd160_init,One)) /\
FLOOKUP Yh(strlit "blake2_init")=Some([],(Yi guestFn_blake2_init,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YfcP {F}(s:state 64 F)floor:Prop:=exists hp,Yo s hp/\floor<=w2n hp<=w2n Yz/\YG4 s(w2n hp).
Lemma YfcQ {F}(s:state 64 F)floor:
(forall key span,In(key,span)YWI ->YfcK s key span floor) ->YfcP s floor.
Proof.
intros All.
destruct(All _ _(or_introl eq_refl))as(hp&Ptr&Bound&_).
exists hp;split;[exact Ptr|split;[exact Bound|]].
intros key span v I G;destruct(All key span I)as(q&Hq&_&Keep).
unfold Yo in Ptr,Hq;rewrite Ptr in Hq;injection Hq as<-;exact(Keep v G).
Qed.
Local Lemma YfcR {F}(s t:state 64 F)f p floor:code s=Yh ->checks p=true ->FLOOKUP Yh f=Some([],(p,One)) ->YfcP s floor ->evaluate(Call(Some(None,None))f[],s)=(None,t) ->YfcP t floor.
Proof.
intros C Check D(hp&Ptr&Bound&Rooms)Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&u& [= <-] &Look&Body&_& ->).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
apply YfcQ;intros key span I.
pose proof(proj1(forallb_forall _ _)Check(key,span)I)as Checked.
cbn[fst snd]in Checked;apply andb_true_iff in Checked as(Diff&K);apply bool_decide_spec in Diff.
lazymatch type of Body with evaluate(_,?entry)=_=>refine(YfcM p entry u key span floor ret Diff C K _ Body)end.
exists hp;split;[exact Ptr|split;[exact Bound|intros v;exact(Rooms key span v I)]].
Qed.
Theorem YfcS {F}(s u t:state 64 F)hp:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->YG4 s(w2n hp) ->evaluate(YfcN,s)=(None,u) ->evaluate(YfcO,u)=(None,t) ->YfcP t(w2n hp).
Proof.
intros C Ptr High Old R B;destruct init_checks as(Cr&Cb&Dr&Db).
refine(YfcR u t _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)Cb Db _ B).
refine(YfcR s u _ _ _ C Cr Dr _ R).
exists hp;split;[exact Ptr|split;[split;[apply N.le_refl|exact High]|exact Old]].
Qed.
End QbFX.
Module QbFY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB.
Import QDz QbFX QbFV Qrh Qq6 Qqj Qfy QjC QoJ.
Local Definition before_ripe:=fst(split_sequence 6 YEk).
Local Definition from_ripe:=snd(split_sequence 6 YEk).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaG YH0 YPJ)(functions guestAst)=true/\
init_spine YH0 YPJ 6 YEk=true/\
init_spine YH0 YPJ 2 from_ripe=true/\
forallb(YaG ripe_mark writer_family)(functions guestAst)=true/\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YWI=true/\
excludes_site Yl1 Ymb after_blake=true/\
YjY[]after_blake=true/\Yhm after_blake=true/\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Ypg)) &&
(snd gc<=?w2n YG))YWI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qa0.
Local Opaque evaluate Yh guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YfcT {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)YWI ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YH0 p=true ->reached Ypg s p u ->exists hp,Yo u hp/\YG4 u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yi guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YcS0 Yf3 _ s u p(proj1 M)eq_refl eq_refl Mark Path)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M)as Ma.
destruct(YcS0 Ymr _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcS0 YmX _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwo s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YQ _ _ _ _ Sponge Mb))as Cc.
destruct(Ybcz _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRV 6 YEk c d Before)as ToD.
pose proof(YP _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaJ(w2n YG)(globals d)).
{ refine(Ynf YEk c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YWI ->In(key,span)statT).
{ unfold YWI,statT;cbn[In];tauto. }
assert(Initial:YG4 d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Ypg),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yar _ _(YGJ _ _(Members _ _ I)) (fst(split_sequence 9 Ypg),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(Ybcz _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq YfcN(Seq YfcO panLang.Skip),d)=(None,e))in Both.
destruct(Ya3 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya3 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(YfcS d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YP from_ripe d CodeD _ _(YcRV 2 from_ripe d last Both))as Ce.
assert(End:YaJ(w2n he)(globals u)).
{ refine(Ynf after_blake last(w2n he)Ce _ YH0(proj2 block_record_floor_checks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yal _ _(YGJ _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.
End QbFY.
Module QbFZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Import QbFY QbFX QbFV Qq6 QoJ QjC Qav Qqj QDz Qcd Qan Qm2 QaB Qe8 QfS Qcf QF0 Qd9 Qbp.
Local Opaque guestAst Yh evaluate.
Theorem YfcU input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YOv u ->exists hp,Yo u hp/\w2n YG<=w2n hp<=w2n Yz/\YG4 u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(YcS1 s u YOv M Base eq_refl Path)as(hp&Ptr&Bound).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YWI ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YWI in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybed key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(YfcT entry u YOv M Base Zero eq_refl Tail)as(q&Hq&Room).
unfold Yo in Hq;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr.
rewrite Ptr in Hq;injection Hq as<-;exists hp;auto.
Qed.
Theorem YfcV input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yeo st ->exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
w2n YG<=w2n bs/\YG4 st(w2n bs).
Proof.
intros D Site;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root _ _ last v(reached_root _ _)Run)as(u&stop&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ E At)as Creation.
destruct(YfcU input ctxt s0 k u D Creation)as(bs&Ptr& (Low&High) &Rooms).
pose proof(YP _ _(proj1 M)_ _ Creation)as Cu.
destruct(YaD(Yls(strlit "bs")80)YBc u stop v eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_&_&_&Gl).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(Yar _ _(proj1 Qm2.block_pointer_after_init)
(YBc,mid)Cm ltac:(vm_compute;reflexivity)_ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- split;[exact Low|].
intros key span ptr I K;change(FLOOKUP(globals last)key=Some(ValWord ptr))in K;rewrite G in K.
assert(Member:List.In(key,span)statT)by(unfold statT;cbn[List.In]in I|-*;tauto).
assert(Checked:root_keeps YOv=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(Yar _ _(YGJ _ _ Member)(YOv,u)Cu(Checked(key,span)Member)_ _ Whole)in K.
exact(Rooms key span ptr I K).
Qed.
End QbFZ.
Module QbFa.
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
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby QZ Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QbFQ Qan QiF QIK QbFU QJJ.
Local Opaque evaluate.
Import Qq6 Qag QbFV.
Import QbFZ Qbi Qa7 Qm2 QaT.
Local Definition YfcW(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "gasv" /\ f=strlit "stack_pop")|_=>false end.
Local Definition YfcX:=outside_names(List.map strlit["execute_block";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";
"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Local Example quiet_after_init:forallb(cut_entry Yd4 YfcW YfcX)(functions guestAst)=true/\
Yfc Yd4 YfcW YfcX QG.entry_call=true/\
Yfc Yd4 YfcW YfcX(Yi guestFn_op_staticcall)=false/\
Yfc Yd4 YfcW YfcX(Yi guestFn_op_delegatecall)=false/\
root_keeps Yeo=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbFa.
Module QbFb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiF Qun QBB QbI Qaw Qad.
Local Opaque Yh guestAst evaluate dispatcher.
 
Section Separated.
Variable cell:word 64.
Definition YkL(H:N)(p:word 64)(n:N):Prop:=w2n p+n<=H/\ (w2n p+n<=w2n cell \/w2n cell+8<=w2n p).
Definition sepH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->YkL H p c.
Definition sepG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->YkL H p c.
Lemma YfcY {F} H env pr(s u:state 64 F):sepH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' &Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma YfcZ {F} H env(s:state 64 F)e n a:H<dimword 64 ->sepH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->YkL H a n.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ydj3 _ _ _ P)as(r&I&Le);destruct(Ydj2 s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold YkL in*;rewrite Wa by lia;lia.
Qed.
Lemma Yfca {F} H stat(s:state 64 F)e n a:H<dimword 64 ->sepG H stat s ->Ydj6 stat e n=true ->eval s e=Some(ValWord a) ->YkL H a n.
Proof.
intros Hd O P E;unfold Ydj6 in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ydj3 _ _ _ P)as(r&I&Le);destruct(Ydj5 s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold YkL in*;rewrite Wa by lia;lia.
Qed.
Theorem Yfcb {F}(s:state 64 F)x i(p iv k a:word 64)b n H:H<dimword 64 ->FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->YkL H p(b*w2n k) ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->YkL H a n.
Proof.
intros Hd Lx Li Lt Ln Room E;unfold YkL in*;destruct(Ydiy s i iv k Li)as(M1&M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YIw _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->;cbn[eval]in A1;rewrite Lx in A1;injection A1 as<-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as<-.
- rewrite wadd by(rewrite YXm by exact Mk;nia);rewrite YXm by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite YXm by exact Mk;nia);rewrite YXm by exact Mk;nia.
Qed.
Lemma Yfcc {F}(s:state 64 F)H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie[]E=Some(lo,hi) ->hi*w2n k<=r ->eval s b=Some(ValWord pb) ->YkL H pb r ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->exists w,val=ValWord w/\YkL H w(r-hi*w2n k).
Proof.
intros Hd Ii Ae Le Eb Rb Ev;unfold YkL in*.
destruct(YIw _ _ _ _ Ev)as(pa&mb&Ea&Mb& ->);rewrite Eb in Ea;injection Ea as<-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y9i ie[]s Ii(YsK s)E lo hi ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YXm by exact Mk';lia);rewrite YXm by exact Mk';lia.
Qed.
Theorem Yfcd {F}(x z:state 64 F)args b ls rt(nv:word 64)v:code x=Yh ->entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart) ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p/\YkL scratchStart p(w2n nv).
Proof.
intros C(vs&A' &L&_)A(hp&Hp&Low&Hle)E;rewrite A in A';injection A' as<-.
rewrite C in L;destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(m&Eq&Arg& ->).
injection Eq as<-.
assert(Ce:code(set_locals ls(dec_clock x))=Yh)by exact C.
destruct(YdU(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p&Hp' &Room&Upper& -> &_&_).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as<-.
exists hp;split;[reflexivity|].
unfold YkL;change(w2n Yz)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hle);lia.
Qed.
End Separated.
End QbFb.
Module QbFc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiF Qun QBB QbI Qaw Qad.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbFb.
 
Section SepI.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
 
Variable ispec:funname->list(nat*(N*N)).
Lemma Yfce {F} H env ix(s:state 64 F)e n a:H<dimword 64 ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->YO5 stat env ix e n=true ->eval s e=Some(ValWord a) ->YkL cell H a n.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(Yfca cell H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(YfcZ cell H env s e n a Hd O P E)|].
unfold YdjB in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln&Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] &Ib&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(Ydj3 _ _ _ Q2)as(r&Ir&Le).
pose proof(YdjA e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YIw _ _ _ _ E)as(aa&bb&A1&B1&_);cbn[eval]in A1;cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p&iv&Lx&Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(Yfcb cell s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(unfold YkL in*;nia)_).
destruct o;[left|right];exact E.
Qed.
Lemma Yfcf {F} H env(s:state 64 F)x e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->eval s e0=Some val ->sepH cell H(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:sepH cell H(ck(neqv x)env)(set_var x val s))by(apply(YfcY cell H env _ s _ O);intros k K;apply YgA;exact(Yr2 x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YnN;intro Q;injection Q as ->.
destruct(Ydj2 s e0 y c p0 Pf Ev)as(p&Lp&Wa);pose proof(O _ _ _(Ydj0 _ _ _ Ag)Lp)as Bd.
unfold YkL in*;rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YnN;intro Q;injection Q as ->.
destruct(Ydj5 s e0 g c p0 Gf Ev)as(p&Lp&Wa);pose proof(Og _ _ _(Ydj0 _ _ _ Ag)Lp)as Bd.
unfold YkL in*;rewrite Wa by lia;lia.
Qed.
Lemma sep_decI_ok {F} H env ie(s:state 64 F)y e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->eval s e0=Some val ->sepH cell H(decI stat y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:sepH cell H(ck(neqv y)env)(set_var y val s))by(apply(YfcY cell H env _ s _ O);intros k K;apply YgA;exact(Yr2 y k K)).
pose proof(Yfcf H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(YeR4 e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie[]E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YnN;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(YIw _ _ _ _ Ev)as(pa&mb&Ea&_&_).
assert(Rb:YkL cell H pa r).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(Ydj0 _ _ _ Ag)Ea)|exact(O _ _ _(Ydj0 _ _ _ Ag)Ea)]. }
destruct(Yfcc cell s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w&Q&B);injection Q as ->;exact B.
Qed.
Lemma Yfcg {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL cell H a n.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(Yfce H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma Yfch {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->inS f=true/\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->YkL cell H a r.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si&A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yfce H env ix s x r a Hd O Oi Og P E).
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkI_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkI isW wreq spec inS stat ispec se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassign ie[]x e0);split;[exact A|split;[|split;[|split]]].
+exact(sep_decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply YgA;exact(Yr2 x k K).
+exact(Ydjq[]s x e0 val ie Ii(YsK s)H0).
+exact(YEG se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[tauto|split;[|split;[|split]]].
+apply(YfcY cell H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(Ydjl[](p,s)ie None u eq_refl Ii(YsK s)H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YFc(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YsK s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydjg(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+apply(YfcY cell H env _ s _ O);intros k K;reflexivity.
+exact(YdjE g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YsK s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydjg(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:Y71 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(Ydjh _ 7 J Cl),!YdPF;exact A|split;[|split;[|split]]];
[apply(YfcY cell H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|refine(Ydje _ _ u Cl(Ydjl[](p,dec_clock s)(refT[]g J)r u eq_refl _(YsK _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YsK s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YFc(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+apply(YfcY cell H env _ s _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(Y3q key ie s _ Ii);intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Y8K se s _ key So);intros x N;rewrite YgA by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YEG se _ key sh val So' Hs)end. }
3:{ apply(Y3q key ie s _ Ii);intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YfcY cell H env _ s _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(Ydj1 s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(Yfcd cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YnN;intro Q;injection Q as<-;unfold YkL in*;lia.
Qed.
Theorem sep_chkI_sound se env ix ie q(u:state 64 F):chkI isW wreq spec inS stat ispec se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' &env' &ix' &ie' &A' &O' &Oi' &Ii' &S');exact(sep_chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma sep_storeI_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(panLang.Store de dv)=true ->Yju de=None ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->YkL cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydj9 se s dv v n So V Vs);exact(Yfce H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma sep_byteI_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(StoreByte de dv)=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->YkL cell H dst 1.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(Yfce H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma sep_entry_okI {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yh ->entry_call s f args bd ls rt ->fcheckI isW wreq spec inS stat ispec f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->YkL cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->chkI isW wreq spec inS stat ispec(params f)(env0 spec f)[] (ie0 ispec f)bd=true/\sepH cell H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0 ispec f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs&Av&L&_)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in*;destruct(FLOOKUP Yh f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YO8 _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdjP;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YdjS _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(YdjQ ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdjR _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YO8 _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YO8 _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YdjS _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkI isW wreq spec inS stat ispec se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI isW wreq spec inS stat ispec f=true.
Lemma Yfci {G}(x:state 64 G):iok[]x.
Proof. intros y lo hi[]. Qed.
Theorem sep_actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI isW wreq spec inS stat ispec se env ix ie q=true/\sepH cell H env u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkI_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(Yfci _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(YdjT rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(YdjT rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
pose proof(cokI_of isW wreq spec inS stat ispec se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok&Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold YeR3 in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Y9i ie[]s Iip(YsK s)x l h v Ae Ev)as(w& -> &Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs&Av&_);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(Yfch H env _ f args s Hd Cok Wf Op Oix(HGall p s(YjX isW rb start _ _ _ _ A)))as(Si&Bds).
pose proof(YP _ _ C _ _(YjX isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab&Ob&Sb&Ib).
refine(sep_chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yh)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YjX isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YjX isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actI_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yju de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->YkL cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(YjX isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actI_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->YkL cell H dst 1.
Proof.
intros A D;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(YjX isW rb start _ _ _ _ A))D).
Qed.
Theorem sep_actI_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YN q f args ->isW f=true ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL cell H a n.
Proof.
intros A Here Wf;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(Yfcg H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of isW wreq spec inS stat ispec se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(YjX isW rb start _ _ _ _ A))).
Qed.
End GlobalI.
End SepI.
End QbFc.
Module QbFd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
 
Definition hard4_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(YfW1 f) |_=>false end.
Definition Yfcj:=filter(fun it=>negb(YfW1(fst it)))YfVw.
Fixpoint hc_grow4(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow4 n(bad++map fst(filter(fun it=>negb(YfVv(fst it)bad) &&existsb(fun g=>YfVv g bad)(snd it))Yfcj))end.
Definition Yfck:=Eval vm_compute in hc_grow4 40(filter(fun f=>isW3 f&&negb(YfW1 f))(map fst(functions guestAst))).
Definition hard4_allowed f:=negb(YfVv f Yfck).
Local Example b4_marked_ok:forallb(YaG hard4_call hard4_allowed)(functions guestAst)=true/\
excludes_site hard4_call hard4_allowed(bodyof b2R)=true/\YoT b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfcl args:wreq3(strlit "memcpy")args=wreq1(strlit "memcpy")args.
Proof.
assert(B1:bool_decide(strlit "memcpy"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memcpy"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma Yfcm args:wreq3(strlit "memzero")args=wreq1(strlit "memzero")args.
Proof.
assert(B1:bool_decide(strlit "memzero"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memzero"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma Yfcn f args:bool_decide(f=strlit "sha256")=false ->bool_decide(f=strlit "ripemd160")=false ->wreq3 f args=wreq1 f args.
Proof. intros B1 B2;unfold wreq3;rewrite B1,B2;reflexivity. Qed.
Local Opaque Yh guestAst evaluate dispatcher.
End QbFd.
Module QbFe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV.
Definition Yfco:renv:=[(strlit "b2_v",128)].
Import Q5B QbFd.
Lemma Yfcp {F}(s:state 64 F)args bd ls rt rs c:code s=Yh ->QJ.entry_call s(strlit "memcpy")args bd ls rt ->wreq1(strlit "memcpy")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL c scratchStart a n) ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfVy args rs W)as(d&sr&n&w& -> &Cv& ->);destruct ProofBatch0084.QbDt.helper_decls as(_&_&Dc).
destruct(Ydl s _[d;sr;n]bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
destruct(Ydl s _[d;sr;n]_ ls rt _ _ _ 2%nat(strlit "n")n C En Dc eq_refl eq_refl)as(len&_&El&Hl).
rewrite(Ydj1 s n w Cv)in El;injection El as<-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit&Gap);pose proof ProofBatch0084.QbDt.scratch_room2.
refine(YdOI _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Definition Yfcq f:=YfVt f||bool_decide(f=strlit "memcpy").
Definition hard4_allowed f:=existsb(fun k=>bool_decide(f=strlit k)) ["pre_blake2f";"blake2b_f";"blake2_g";"alloc";"heap_mark";"heap_release";"trap_with";"charge_gas";"memcpy";"st_le64";"st_le32"].
Definition hard4_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(Yfcq f) |_=>false end.
Local Example separated_blake_checks:chkI isW3 wreq3 b2sp inB Yfco b2isp[] [] [] [] (bodyof b2R)=true/\
forallb(fcheckI isW3 wreq3 b2sp inB Yfco b2isp)b2S=true/\
root_keeps(bodyof b2R)=true/\YoT b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example b4_marked_ok:forallb(YaG hard4_call hard4_allowed)(functions guestAst)=true/\
excludes_site hard4_call hard4_allowed(bodyof b2R)=true/\YoT b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma b2HG {F}(en:state 64 F)cell:code en=Yh ->YG4 en(w2n cell) ->w2n cell<=scratchStart ->forall q s,reached(bodyof b2R)en q s ->sepG cell scratchStart Yfco s.
Proof.
intros C Rooms Low q s At g c v[Eq|[]]G;injection Eq as<- <-.
assert(Member:List.In(strlit "b2_v",128)statT)by(unfold statT;cbn[List.In];tauto).
pose proof(proj2(proj2 b2_ok))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(Yal _ _(YGJ _ _ Member)_ _ _ _ C(K _ Member)At))in G.
pose proof(Rooms(strlit "b2_v")128 v(or_intror(or_intror(or_intror(or_introl eq_refl))))G)as Bound;unfold YkL;lia.
Qed.
Local Lemma b2fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB Yfco b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 separated_blake_checks))as A;rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
Theorem Yfcr {F}(caller:state 64 F)args ls rt ev c:code caller=Yh ->QJ.entry_call caller b2R args(bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->w2n c<=scratchStart ->let en:=set_locals ls(dec_clock caller)in YG4 en(w2n c) ->
(forall y sh args' tl(s:state 64 F),reached(bodyof b2R)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Ye0(bodyof b2R)en c.
Proof.
intros C Entry Ev Fr Below Low en Rooms HAall;destruct b4_marked_ok as(Cl&X&Port).
assert(Ce:code en=Yh)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Empty:sepH c scratchStart[]en)by(intros x k p I;destruct I).
pose proof(proj1 separated_blake_checks)as Root.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(YfLH isW3(bodyof b2R)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yju de)as[k|]eqn:K.
+exact(YeSt caller s b2R args(bodyof b2R)ls rt de dv k dst v ev c C Port Entry Ev(YjX _ _ _ _ _ _ _ A)Fr Out K D V).
+pose proof(sep_actI_store c isW3 wreq3 b2sp inB Yfco b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply YYd;exact Under|apply YeN7;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actI_byte c isW3 wreq3 b2sp inB Yfco b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 de dv s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeQV dst);lia|exact(YeN8 c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YP _ _ Ce _ _(YjX _ _ _ _ _ _ _ A))as Cs.
destruct(YfVt f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YCs caller b2R args(bodyof b2R)ls rt ev C Port Entry Ev _ _(YjX _ _ _ _ _ _ _ A))as Evs.
exact(YfVu s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeT2 s f args' bd ls' rt' Cs Hh En c).
+destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
*apply bool_decide_spec in Copy;subst f.
destruct(sep_actI_wcall c isW3 wreq3 b2sp inB Yfco b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 p s _ args' A Here Wf)as(rs&Wq&Rg).
rewrite Yfcl in Wq;exact(Yfcp s args' bd ls' rt' rs c Cs En Wq Rg).
*exfalso;pose proof(YaU hard4_call hard4_allowed Cl _ _ _ _ Ce X(YjX _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[hard4_call]in M;unfold Yfcq in M;rewrite Wf,Ez,Copy in M;discriminate M.
Qed.
End QbFe.
Module QbFf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp.
Lemma Yfcs {F}(s:state 64 F)args bd ls rt rs c:code s=Yh ->QJ.entry_call s(strlit "memzero")args bd ls rt ->wreq1(strlit "memzero")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL c scratchStart a n) ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfVx args rs W)as(d&n&w& -> &Cv& ->);destruct ProofBatch0084.QbDt.helper_decls as(_&Dz&_).
destruct(Ydl s _[d;n]bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
destruct(Ydl s _[d;n]_ ls rt _ _ _ 1%nat(strlit "n")n C En Dz eq_refl eq_refl)as(len&_&El&Hl).
rewrite(Ydj1 s n w Cv)in El;injection El as<-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit&Gap);pose proof ProofBatch0084.QbDt.scratch_room2.
refine(YdBy _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Theorem Yfct {F}(s:state 64 F)args bd ls rt c:code s=Yh ->QJ.entry_call s(strlit "st_be64")args bd ls rt ->forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+8<=scratchStart ->w2n c+8<=w2n e0 ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbDt.sb_ok as(Root&Fl&Cl&X);destruct ProofBatch0084.QbDt.helper_decls as(Ds&_).
destruct(Ydl s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yh)by exact C.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be64"))en(DecCall y sh(strlit "alloc")args' tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp/\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaU sb_mark sbS Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okGLo(w2n c+8) []u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo(w2n c+8) [(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS f=true ->fcheck sbW sbreq sbspec sbS[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfLH sbW(bodyof(strlit "st_be64"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Yju de)as[k|]eqn:K.
+exfalso;pose proof(YaU sb_mark sbS Cl _ _ _ _ Ce X(YjX _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+exact(YeNA sbW sbreq sbspec sbS[]scratchStart(w2n c+8)_ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeNB sbW sbreq sbspec sbS[]scratchStart(w2n c+8)_ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
Theorem Yfcu {F}(s:state 64 F)args bd ls rt c:code s=Yh ->QJ.entry_call s(strlit "st_be32")args bd ls rt ->forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+4<=scratchStart ->w2n c+8<=w2n e0 ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbDt.sb32_ok as(Root&Fl&Cl&X);pose proof ProofBatch0084.QbDt.sb32_decl as Ds.
destruct(Ydl s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yh)by exact C.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be32"))en(DecCall y sh(strlit "alloc")args' tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp/\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaU sb_mark sbS32 Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okGLo(w2n c+8) []u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo(w2n c+8) [(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS32 f=true ->fcheck sbW sbreq sbspec sbS32[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfLH sbW(bodyof(strlit "st_be32"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Yju de)as[k|]eqn:K.
+exfalso;pose proof(YaU sb_mark sbS32 Cl _ _ _ _ Ce X(YjX _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+exact(YeNA sbW sbreq sbspec sbS32[]scratchStart(w2n c+8)_ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeNB sbW sbreq sbspec sbS32[]scratchStart(w2n c+8)_ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
End QbFf.
Module QbFg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp.
Section BGlobal.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem Yfcv b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YN q f args ->isW f=true ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->L<=w2n a/\w2n a+n<=H.
Proof.
intros A Here Wf.
destruct(YeN9 isW wreq spec inS stat H L rb start se0 en0 C Hd HS HAall Root HGall HGlall Ro Rl Rs Fall _ _ _ _ A)as(se&env&ix&Ap&Op&Olp&Oip&Sp).
pose proof(YdjL isW wreq spec inS stat se env ix q f args Ap Here)as Check.
unfold callok in Check;rewrite Wf in Check;destruct(wreq f args)as[rs|];[|discriminate Check].
exists rs;split;[reflexivity|];intros x n a Member E;rewrite forallb_forall in Check.
pose proof(YjX isW rb start _ _ _ _ A)as R.
split.
- exact(YeN0 stat H L env ix s x n a Hd Op Olp Oip(HGall _ _ R)(HGlall _ _ R)(Check(x,n)Member)E).
- exact(YdjC isW wreq spec inS stat H env ix s x n a Hd Op Oip(HGall _ _ R)(Check(x,n)Member)E).
Qed.
End BGlobal.
End QbFg.
Module QbFh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFf QbFg.
 
Theorem Yfcw {F}(caller:state 64 F)r args ls rt ev c:In r closed ->YoT r=true ->code caller=Yh ->QJ.entry_call caller r args(bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Ye0(bodyof r)en c.
Proof.
intros Ir Port C Entry Ev Fr Below en HAall.
destruct ProofBatch0084.QbDt.hard2_closed as(Hc2&Xs).
assert(Ce:code en=Yh)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof r)en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rl:okLo(w2n c+8) []en)by(intros g k p[]).
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(YfLH isW1(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yju de)as[k|]eqn:K.
+exact(YeSt caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev(YjX _ _ _ _ _ _ _ A)Fr Out K D V).
+exact(YeNA isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(YdzP r Ir)
(okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (YdzO r Ir)b0 e0 de dv s dst v A K D V c(N.le_refl _)).
- intros b0 e0 de dv s dst A D E.
exact(YeNB isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(YdzP r Ir)
(okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (YdzO r Ir)b0 e0 de dv s dst A D c(N.le_refl _)E).
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YP _ _ Ce _ _(YjX _ _ _ _ _ _ _ A))as Cs.
destruct(YfVt f)eqn:Ez.
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YCs caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(YjX _ _ _ _ _ _ _ A))as Evs.
exact(YfVu s args' bd ls' rt' ev c Cs Evs En Fr Out).
- exact(YeT2 s f args' bd ls' rt' Cs Hh En c). }
destruct(Yfcv isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(YdzP r Ir)
(okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (YdzO r Ir)b0 e0 p s f args' A Here Wf)as(rs&Wq&Rg).
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold YkL;auto. }
destruct(bool_decide(f=strlit "memzero"))eqn:Bz;[apply bool_decide_spec in Bz;subst f;exact(Yfcs s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "memcpy"))eqn:Bc;[apply bool_decide_spec in Bc;subst f;exact(Yfcp s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "st_be32"))eqn:B4.
{ apply bool_decide_spec in B4;subst f.
destruct(YfW0 args' rs Wq)as(d&v& -> & ->);pose proof ProofBatch0084.QbDt.sb32_decl as Ds.
destruct(Ydl s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w&_&Ew&_).
exact(Yfcu s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))). }
destruct(bool_decide(f=strlit "st_be64"))eqn:Bs.
+apply bool_decide_spec in Bs;subst f.
destruct(YfVz args' rs Wq)as(d&v& -> & ->);destruct ProofBatch0084.QbDt.helper_decls as(Ds&_).
destruct(Ydl s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w&_&Ew&_).
exact(Yfct s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
+exfalso.
pose proof(proj1(forallb_forall _ _)Xs r Ir)as X.
pose proof(YaU YfW2 YfW5 Hc2 _ _ _ _ Ce X(YjX _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YfW2]in M;unfold YfW1 in M;rewrite Wf,Ez,Bz,Bc,Bs,B4 in M;discriminate M.
Qed.
End QbFh.
Module QbFi.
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
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby QZ Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QbFQ Qan QiF QIK QbFU QJJ.
Local Opaque evaluate.
Import Qq6 Qag QbFV.
Import QbFZ Qbi Qa7 Qm2 QaT QbFa QbFe QY2 QbX QbFh.
Definition Yfcx:=List.map strlit["pre_ecrecover";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_kzg_point_evaluation";"pre_p256verify"].
Local Example classify_handlers:forallb(fun f=>existsb(fun k=>bool_decide(f=k))
(QgC.closed++Yfcx++List.map strlit["pre_blake2f";"pre_ripemd160";"pre_sha256"]))YeQl=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfcy f:YoT f=true ->f<>strlit "pre_blake2f" ->f<>strlit "pre_ripemd160" ->f<>strlit "pre_sha256" ->List.In f QgC.closed \/List.In f Yfcx.
Proof.
intros P B R S;apply existsb_exists in P as(k&I&E);apply bool_decide_spec in E;subst k.
pose proof(proj1(forallb_forall _ _)classify_handlers f I)as H.
apply existsb_exists in H as(k&J&E);apply bool_decide_spec in E;subst k.
rewrite !in_app_iff in J;cbn[List.map List.In]in J;destruct J as[J|[J|J]];[now left|now right|];destruct J as[J|[J|[J|[]]]];congruence.
Qed.
End QbFi.
Module QbFj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu QzN QvT QJf Qci Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
 
Definition mid2(f:funname):bool:=YfW1 f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "u256_to_be32").
Definition Yfcz:=filter(fun it=>negb(mid2(fst it)))YfVw.
Fixpoint hc_grow3(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow3 n(bad++map fst(filter(fun it=>negb(YfVv(fst it)bad) &&existsb(fun g=>YfVv g bad)(snd it))Yfcz))end.
Local Example u256_decl:FLOOKUP Yh(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(bodyof(strlit "u256_to_be32"),One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yfd0 args rs:wreq1(strlit "u256_to_be32")args=Some rs ->exists a d,args=[a;d] /\rs=[(d,32)].
Proof.
assert(B1:bool_decide(strlit "u256_to_be32"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "u256_to_be32"=strlit "memcpy")=false)by(vm_compute;reflexivity).
assert(B3:bool_decide(strlit "u256_to_be32"=strlit "st_be64")=false)by(vm_compute;reflexivity).
assert(B4:bool_decide(strlit "u256_to_be32"=strlit "st_be32")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,B3,B4,(proj2(bool_decide_spec _)eq_refl);destruct args as[|a[|d[|x l]]];try discriminate.
intros[= <-];exists a,d;auto.
Qed.
Local Opaque Yh guestAst evaluate dispatcher.
Section B2.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed2.
Hypothesis C:code caller=Yh.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YKl rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis Mst:mapped(set_locals ls(dec_clock caller)).
End B2.
 
End QbFj.
Module QbFk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC Qv4 QbFd QbFj QbFN QbE0 Qd0.
Open Scope N_scope.
 
Definition handled3(f:funname):bool:=YfW1 f||bool_decide(f=strlit "sha256") ||bool_decide(f=strlit "u256_to_be32").
Definition Yfd1(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(handled3 f) |_=>false end.
Definition Yfd2:=filter(fun it=>negb(handled3(fst it)))YfVw.
Fixpoint hc_grow3b(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow3b n(bad++map fst(filter(fun it=>negb(YfVv(fst it)bad) &&existsb(fun g=>YfVv g bad)(snd it))Yfd2))end.
Definition Yfd3:=Eval vm_compute in hc_grow3b 40(filter(fun f=>isW3 f&&negb(handled3 f))(map fst(functions guestAst))).
Definition Yfd4 f:=negb(YfVv f Yfd3).
Definition Yfd5:=map strlit["pre_sha256";"pre_kzg_point_evaluation"].
Local Example b3m_ok:forallb YoT closed3=true/\forallb(YaG Yfd1 Yfd4)(functions guestAst)=true/\
forallb(fun r=>excludes_site Yfd1 Yfd4(bodyof r))Yfd5=true/\(forall r,In r Yfd5 ->In r closed3).
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|intros r I;vm_compute in I|-*;tauto]]]. Qed.
Lemma Yfd6 args rs:wreq3(strlit "sha256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq3;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Lemma Yfd7 args:wreq3(strlit "u256_to_be32")args=wreq1(strlit "u256_to_be32")args.
Proof. exact(Yfcn(strlit "u256_to_be32")args ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)). Qed.
Local Opaque Yh guestAst evaluate dispatcher.
Section B3.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed3.
Hypothesis C:code caller=Yh.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YKl rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis ShaSt:forall q(u:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))q u ->exists st pad,FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad) /\
w2n st+64<=scratchStart/\w2n pad+128<=scratchStart.
End B3.
 
End QbFk.
Module QbFl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFf QbFg.
Theorem Yfd8 {F} isW wreq spec inS(rb:prog 64)(en:state 64 F)en0 c:code en=Yh ->chk isW wreq spec inS[] []en0[]rb=true ->(forall f,inS f=true ->fcheck isW wreq spec inS[]f=true) ->okH scratchStart en0 en ->okLo(w2n c+8)en0 en ->
(forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
(forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->Yju de=None) ->
(forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->YN p f args ->isW f=true ->QJ.entry_call s f args bd ls rt ->
(exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a/\w2n a+n<=scratchStart) ->Ye0 bd(set_locals ls(dec_clock s))c) ->Ye0 rb en c.
Proof.
intros Ce Root Fall Ro Rl HAall NoEv Calls.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached rb en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(GL:forall q(u:state 64 F),reached rb en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
apply(YfLH isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(YjX _ _ _ _ _ _ _ A))as K.
exact(YeNA isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeNB isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s f args bd ls rt A Here Wf En.
exact(Calls b0 e1 p s f args bd ls rt A Here Wf En(Yfcv isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 p s f args A Here Wf)).
Qed.
Theorem Yfd9 {F}(s:state 64 F)args bd ls rt c:code s=Yh ->QJ.entry_call s(strlit "u256_to_be32")args bd ls rt ->forall d e0,nth_error args 1=Some d ->eval s d=Some(ValWord e0) ->w2n e0+32<=scratchStart ->w2n c+8<=w2n e0 ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbDu.u_ok as(Root&Fl&Cl&X&Du).
destruct(Ydl s _ args bd ls rt _ _ _ 1%nat(strlit "out")d C En Du eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yh)by exact C.
apply(Yfd8 isWu wreq1(fun _=>[])inSu _ en[(strlit "out",32)]c Ce Root).
- intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I).
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room.
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc.
- intros y sh args' tl u R;exfalso;pose proof(YaU sb_mark YfW6 Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(YaU sb_mark YfW6 Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;destruct(Yju de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' A Here Wf En'(rs&Wq&Rg).
unfold isWu in Wf;apply bool_decide_spec in Wf;subst f.
pose proof(YP _ _ Ce _ _(YjX _ _ _ _ _ _ _ A))as Cs.
destruct(YfVz args' rs Wq)as(d' &v& -> & ->).
destruct(Ydl s0 _[d';v]bd' ls' rt' _ _ _ 0%nat(strlit "p")d' Cs En'(proj1 ProofBatch0084.QbDt.helper_decls)eq_refl eq_refl)as(w&_&Ew&_).
exact(Yfct s0 _ bd' ls' rt' c Cs En' d' w eq_refl Ew(proj2(Rg d' 8 w(or_introl eq_refl)Ew))(proj1(Rg d' 8 w(or_introl eq_refl)Ew))).
Qed.
End QbFl.
Module QbFm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ.
Theorem YfdA {F}(s:state 64 F)f args' bd ls' rt' c:mapped s ->YJU s YPc YRC ->w2n YG<=w2n c ->QJ.entry_call s f args' bd ls' rt' ->handled3 f=true ->YfVt f=false ->forall rs,wreq3 f args'=Some rs ->
(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a/\w2n a+n<=scratchStart) ->Yod c s bd ls'.
Proof.
intros M G Front En H3 Ez rs Wq Rg.
pose proof(proj1 M)as Cs.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd.
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold YkL;auto. }
assert(Whole:Ye0 bd(set_locals ls'(dec_clock s))c ->Yod c s bd ls').
{ intros Writes r t Run _;exact(Yg3 bd(set_locals ls'(dec_clock s))c Cs Writes(bd,set_locals ls'(dec_clock s)) (reached_root _ _)
(checked_callee _ _ _ _ _ _ Cs En)r t Run). }
pose proof H3 as Hf';unfold handled3,YfW1 in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bh]|Bu].
*apply bool_decide_spec in Bz;subst f;rewrite Yfcm in Wq;apply Whole;exact(Yfcs s args' bd ls' rt' rs c Cs En Wq Sep).
*apply bool_decide_spec in Bc;subst f;rewrite Yfcl in Wq;apply Whole;exact(Yfcp s args' bd ls' rt' rs c Cs En Wq Sep).
*apply bool_decide_spec in Bs;subst f.
rewrite(Yfcn(strlit "st_be64")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(YfVz args' rs Wq)as(d&v& -> & ->).
destruct(Ydl s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En(proj1 ProofBatch0084.QbDt.helper_decls)eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(Yfct s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
*apply bool_decide_spec in Bs;subst f.
rewrite(Yfcn(strlit "st_be32")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(YfW0 args' rs Wq)as(d&v& -> & ->).
destruct(Ydl s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En ProofBatch0084.QbDt.sb32_decl eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(Yfcu s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))).
*apply bool_decide_spec in Bh;subst f.
destruct(Yfd6 args' rs Wq)as(a&b&d& -> & ->).
destruct(Ydl s _ _ bd ls' rt' _ _ _ 2%nat(strlit "out")d Cs En s_decl eq_refl eq_refl)as(o&_&Eo&_).
destruct(Rg d 32 o(or_introl eq_refl)Eo)as(Lo&Hi).
exact(Yfc1 s a b d bd ls' rt' o c M G En Eo ltac:(lia)Front Lo).
*apply bool_decide_spec in Bu;subst f;rewrite Yfd7 in Wq.
destruct(Yfd0 args' rs Wq)as(a0&d& -> & ->).
destruct(Ydl s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En QbFj.u256_decl eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(Yfd9 s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 32 w(or_introl eq_refl)Ew))(proj1(Rg d 32 w(or_introl eq_refl)Ew))).
Qed.
End QbFm.
Module QbFn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QbFm.
Local Definition kr:=strlit "pre_kzg_point_evaluation".
Local Example sha_kept:keeps_key(strlit "sha_st")YcdM(bodyof kr)=true/\
keeps_key(strlit "sha_pad")YcdM(bodyof kr)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfdB {F} (contracts:funname->list(nat*N)) (inside:funname->bool)(caller:state 64 F)args ls rt ev c:chk isW3 wreq3 contracts inside[] [] [] [] (bodyof kr)=true ->
(forall f,inside f=true ->fcheck isW3 wreq3 contracts inside[]f=true) ->mapped caller ->YJU caller YPc YRC ->w2n YG<=w2n c ->QJ.entry_call caller kr args(bodyof kr)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof kr)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Yod c caller(bodyof kr)ls.
Proof.
intros Root Fall M G Front Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:YoT kr=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yh)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof kr)en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rl:okLo(w2n c+8) []en)by(intros g k p[]).
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeSn isW3(bodyof kr)en c Ce(checked_callee _ _ _ _ _ _ C Entry)
(YeSr _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yju de)as[k|]eqn:K end.
*exact(YeSt caller s kr args(bodyof kr)ls rt _ _ k dst v ev c C Port Entry Ev(YjX _ _ _ _ _ _ _ A)Fr Out K D V).
*exact(YeNA isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 _ _ s dst v A K D V c(N.le_refl _)).
+intros dst D;exact(YeNB isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 _ _ s dst A D c(N.le_refl _)).
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(YjX _ _ _ _ _ _ _ A)as R.
pose proof(YP _ _ Ce _ _ R)as Cs.
destruct(YfVt f)eqn:Ez.
{ assert(Writes:Ye0 bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YCs caller kr args(bodyof kr)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfVu s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeT2 s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(Yg3 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
assert(H3:handled3 f=true).
{ destruct(handled3 f)eqn:H3;[reflexivity|].
destruct QbFk.b3m_ok as(_&Cl&Xs&_).
pose proof(proj1(forallb_forall _ _)Xs kr(or_intror(or_introl eq_refl)))as X.
pose proof(YaU Yfd1 Yfd4 Cl _ _ _ _ Ce X R)as Bad.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Yfd1]in Bad;rewrite Wf,H3 in Bad;discriminate Bad. }
destruct(Yfcv isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 p s f actual A Here Wf)as(rs&Wq&Rg).
refine(YfdA s f actual bd als art c(path_mapped _ en _ _ M R)_ Front En H3 Ez rs Wq Rg).
destruct sha_runtime_checks as(S&P&_).
unfold YJU;rewrite(proj2(Yal _ _ S _ _ _ _ Ce(proj1 sha_kept)R)),
(proj2(Yal _ _ P _ _ _ _ Ce(proj2 sha_kept)R));exact G.
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbFn.
Module QbFo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk.
Definition YfdC:=strlit "pre_kzg_point_evaluation".
Definition YfdD:=Eval vm_compute in rootS3 YfdC.
Definition YfdE:=Eval vm_compute in iter3 16 YfdD[].
Definition YfdF:=tlook YfdE.
Definition kzg_in f:=memb f(YfdD).
Example kzg_check:chk isW3 wreq3 YfdF kzg_in[] [] [] [] (bodyof YfdC)=true/\
forallb(fcheck isW3 wreq3 YfdF kzg_in[])(YfdD)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfdG f:kzg_in f=true ->fcheck isW3 wreq3 YfdF kzg_in[]f=true.
Proof. intro M;pose proof(proj2 kzg_check)as A;rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
End QbFo.
Module QbFp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QD2 Q8c.
Definition YfdH:=List.map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Definition YfdI:=Eval vm_compute in flat_map rootS3 YfdH.
Definition YfdJ:=Eval vm_compute in iter3 16 YfdI[].
Definition bn_req(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else
if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook YfdJ f.
Definition bn_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(bn_req f,[])].
Definition bn_in f:=memb f YfdI.
Example bn_check:forallb(fun r=>chkA isW3 wreq3 bn_contract bn_in[] [] [] [] [] (bodyof r))YfdH=true/\
forallb(fcheckA isW3 wreq3 bn_contract bn_in[])YfdI=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfdK f:bn_in f=true ->fcheckA isW3 wreq3 bn_contract bn_in[]f=true.
Proof. intro M;pose proof(proj2 bn_check)as A;rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
End QbFp.
Module QbFq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiF Qun QBB Qab QaC QEZ Qa0.
Local Opaque Yh guestAst evaluate.
 
Import QD2 QbFc QbFb.
Section SepA.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Lemma YfdL rl {F} H env ie(s:state 64 F)e n a:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->rok rl s ->iptr rl stat env ie e n=true ->eval s e=Some(ValWord a) ->YkL cell H a n.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(YfcZ cell H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(YfcZ cell H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(YfcZ cell H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(Ydjo e g E0 k Gp)as ->.
destruct(YIw _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(Ydj0 _ _ _ Ag)Ea)as Rm;unfold YkL in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y9i ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YXm by exact Mk';lia);rewrite YXm by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(YfcZ cell H env s _ n a Hd O P E)].
pose proof(Ydjn e b E0 k Ip)as ->.
destruct(Ydj3 _ _ _ P)as(r&Ir&Le).
destruct(YIw _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm;unfold YkL in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y9i ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YXm by exact Mk';lia);rewrite YXm by exact Mk';lia.
Qed.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkA_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkA isW wreq alts inS stat se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+exact(sep_decI_ok cell isW wreq(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply YgA;exact(Yr2 x k K).
+exact(iassignA_ok isW wreq alts inS s x e0 val ie Ii H0).
+exact(YEG se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[exact A|split;[|split;[|split]]].
+apply(YfcY cell H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(Ydjl[](p,s)ie None u eq_refl Ii(YsK s)H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YFc(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeRB ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,ix,(refT[]g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok[]g ie s w Ii(YsK s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeRB ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YsK s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydjg(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+apply(YfcY cell H env _ s _ O);intros k K;reflexivity.
+exact(YdjE g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YsK s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydjg(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:Y71 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(Ydjh _ 7 J Cl),!YdPF;exact A|split;[|split;[|split]]];
[apply(YfcY cell H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|refine(Ydje _ _ u Cl(Ydjl[](p,dec_clock s)(refT[]g J)r u eq_refl _(YsK _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YsK s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YFc(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+apply(YfcY cell H env _ s _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(Y3q key ie s _ Ii);intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Y8K se s _ key So);intros x N;rewrite YgA by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YEG se _ key sh val So' Hs)end. }
3:{ apply(Y3q key ie s _ Ii);intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YfcY cell H env _ s _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeRA ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(Yfcd cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YnN;intro Q;injection Q as<-;unfold YkL in*;lia.
Qed.
Theorem sep_chkA_sound se env ix ie q(u:state 64 F):chkA isW wreq alts inS stat se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' &env' &ix' &ie' &A' &O' &Oi' &Ii' &S');exact(sep_chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma sep_storeA_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(panLang.Store de dv)=true ->Yju de=None ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->YkL cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydj9 se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yfce cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfdL[]H env ie s de(8*n)dst Hd O Og Ii(YsK s)A D)].
Qed.
Lemma sep_byteA_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(StoreByte de dv)=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->YkL cell H dst 1.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yfce cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfdL[]H env ie s de 1 dst Hd O Og Ii(YsK s)A D)].
Qed.
Lemma sep_wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA isW wreq alts inS stat env ix ie f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->exists rs,wreq f(map(csub ie)args)=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL cell H a n.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(Yfce cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Lemma sep_entry_okA {F} H(s:state 64 F)f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yh ->entry_call s f args bd ls rt ->fcheckA isW wreq alts inS stat f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->YkL cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->chkA isW wreq alts inS stat(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true/\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs&Av&L&_)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in*;destruct(FLOOKUP Yh f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YO8 _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdjP;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YdjS _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(YdjQ ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdjR _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YO8 _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YO8 _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YdjS _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkA isW wreq alts inS stat se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA isW wreq alts inS stat f=true.
Theorem sep_actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA isW wreq alts inS stat se env ix ie q=true/\sepH cell H env u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkA_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(YeR6 _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(YdjT rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(YdjT rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
pose proof(cokA_of isW wreq alts inS stat se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si&Ex);apply existsb_exists in Ex as(al&Ial&Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms&Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(YjX isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->YkL cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yfce cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s _ r a Hd Op Oix Og P(YeRC ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold YeR3 in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Y9i ie[]s Iip(YsK s)x l h v Ae Ev)as(w& -> &Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs&Av&_);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(YP _ _ C _ _(YjX isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab&Ob&Sb&Ib).
refine(sep_chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yh)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YjX isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YjX isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actA_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yju de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->YkL cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(YjX isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actA_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->YkL cell H dst 1.
Proof.
intros A D;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(YjX isW rb start _ _ _ _ A))D).
Qed.
 
Theorem sep_actA_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YN q f args ->isW f=true ->exists ie rs,iok ie s/\wreq f(map(csub ie)args)=Some rs/\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL cell H a n) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
destruct(sep_wcallA_site H env ix ie f args s Hd(cokA_of isW wreq alts inS stat se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(YjX isW rb start _ _ _ _ A)))as(rs&Rq&Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(YeRC ie s e v Iip E).
Qed.
End GlobalA.
End SepA.
End QbFq.
Module QbFr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC Q8c QD2 QbDz QbFd QbFj.
Open Scope N_scope.
 
Definition handled5(f:funname):bool:=YfW1 f||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32").
Definition YfdM(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isWB f&&negb(handled5 f) |_=>false end.
Definition YfdN:=filter(fun it=>negb(handled5(fst it)))YfVw.
Fixpoint hc_grow5(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow5 n(bad++map fst(filter(fun it=>negb(YfVv(fst it)bad) &&existsb(fun g=>YfVv g bad)(snd it))YfdN))end.
Definition YfdO:=Eval vm_compute in hc_grow5 40(filter(fun f=>isWB f&&negb(handled5 f))(map fst(functions guestAst))).
Definition YfdP f:=negb(YfVv f YfdO).
Definition closed5m:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Local Example b5m_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statT[] [] [] [] (bodyof r))closed5m=true/\
forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statT)nSB=true/\
forallb(fun r=>root_keeps(bodyof r) &&YoT r&&excludes_site YfdM YfdP(bodyof r))closed5m=true/\
forallb(YaG YfdM YfdP)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wreqB_handled f a:handled5 f=true ->YfVt f=false ->wreqB f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,YfW1 in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Lemma YfdQ {F}(s:state 64 F)g args vs:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->extra.OPT_MMAP(eval s)args=Some vs ->extra.OPT_MMAP(eval s)(map g args)=Some vs.
Proof.
intros Same;revert vs;induction args as[|a r IH];intros vs E;[exact E|].
cbn[map extra.OPT_MMAP]in E|-*.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[vr|]eqn:Er;[|discriminate E].
rewrite(Same a va Ea),(IH vr eq_refl);exact E.
Qed.
Lemma entry_same {F}(s:state 64 F)g f args bd ls rt:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->QJ.entry_call s f args bd ls rt ->QJ.entry_call s f(map g args)bd ls rt.
Proof. intros Same(vs&Av&L&Ck);exists vs;split;[exact(YfdQ s g args vs Same Av)|split;[exact L|exact Ck]]. Qed.
Local Opaque Yh guestAst evaluate dispatcher.
End QbFr.
Module QbFs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ Qci QbDz.
Import asm.
Theorem YfdR {F}(en:state 64 F)(o sz c:word 64):code en=Yh ->FLOOKUP(locals en)(strlit "out")=Some(ValWord o) ->FLOOKUP(locals en)(strlit "size")=Some(ValWord sz) ->w2n sz+32<dimword 64 ->YkL c scratchStart o(w2n sz) ->Ye0(Yi guestFn_buffer_read)en c.
Proof.
intros Ce Lo Ls Fit(Room&Gap);rewrite brB_eq.
pose proof ProofBatch0084.QbDt.scratch_room2 as Cl.
apply(YfLH brW brB en c).
- intros b0 e0 de dv s dst v A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;cbv[brB brI1 brI2 brA1 brMc brMz Qci.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 de dv s dst A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;cbv[brB brI1 brI2 brA1 brMc brMz Qci.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(br_act en _ _ _ _ A)as R.
pose proof(YP _ _ Ce _ _(YjX _ _ _ _ _ _ _ A))as Cs.
pose proof(YfWF(strlit "out")en p s ltac:(vm_compute;reflexivity)R)as Los;rewrite Lo in Los.
pose proof(YfWF(strlit "size")en p s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I.
assert(Nd:YfWD p=true)by(destruct p;cbn[YN]in Here;try contradiction;reflexivity).
destruct(br_inv en sz p s Ls R Nd)as(av&La&Lav).
cbv[brB brI1 brI2 brA1 brMc brMz Qci.subs app]in I.
repeat(destruct I as[<-|I];[cbn[YN]in Here;try contradiction|]);[| |destruct I];destruct Here as[<- <-].
+destruct(ProofBatch0084.QbDt.helper_decls)as(_&_&Dc).
destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "out"))Cs En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Los in Eb;injection Eb as<-.
destruct(Ydl s _ _ _ ls rt _ _ _ 2%nat(strlit "n")(Var Local(strlit "avail"))Cs En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;rewrite La in El;injection El as<-.
refine(YdOI _ o(w2n av)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
+destruct(ProofBatch0084.QbDt.helper_decls)as(_&Dz&_).
assert(Ea:eval s(Op asm.Add[Var Local(strlit "out");Var Local(strlit "avail")])=Some(ValWord(o+av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Los,La;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
assert(Es:eval s(Op asm.Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Lss,La;cbn;reflexivity. }
destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
rewrite Ea in Eb;injection Eb as<-.
destruct(Ydl s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len&_&El&Hl).
rewrite Es in El;injection El as<-.
assert(Sub:w2n(sz-av)%w=w2n sz-w2n av)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Lav]).
assert(Add:w2n(o+av)%w=w2n o+w2n av)by(apply wadd;lia).
refine(YdBy _(o+av)%w(w2n(sz-av)%w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|rewrite Sub;lia|rewrite Sub,Add;lia|rewrite Sub,Add;lia].
Qed.
 
Theorem YfdS {F}(s:state 64 F)args bd ls rt c:code s=Yh ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->forall n d o sz,nth_error args 3=Some n ->nth_error args 4=Some d ->eval s n=Some(ValWord sz) ->eval s d=Some(ValWord o) ->YkL c scratchStart o(w2n sz) ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En n d o sz Nn Nd En' Ed Room.
destruct(Ydl s _ args bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
destruct(Ydl s _ args _ ls rt _ _ _ 3%nat(strlit "size")n C En br_decl eq_refl Nn)as(q&_&Eq&Hq).
rewrite En' in Eq;injection Eq as<-.
pose proof ProofBatch0084.QbDt.scratch_room2 as R2.
exact(YfdR(set_locals ls(dec_clock s))o sz c(C:code(set_locals ls(dec_clock s))=Yh)Hp Hq ltac:(destruct Room;lia)Room).
Qed.
Lemma YfdT {F}(s:state 64 F)args bd ls rt rs c:code s=Yh ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->wreq1(strlit "buffer_read")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL c scratchStart a n) ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfWH args rs W)as(b&l&st&n&d&w& -> &Cv& ->).
destruct(Ydl s _ _ bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl eq_refl)as(o&_&Eo&_).
exact(YfdS s _ bd ls rt c C En n d o w eq_refl eq_refl(Ydj1 s n w Cv)Eo(Rg d(w2n w)o(or_introl eq_refl)Eo)).
Qed.
End QbFs.
Module QbFt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QD2 QbFq QbFr QbFs.
Definition serial_names:=List.map strlit["st_be64";"st_be32";"bswap64"].
Definition YfdU f:=memb f serial_names.
Definition YfdV f:=[(sbspec f,[]:list(nat*(N*N)))].
Definition YfdW f x n:=chkA sbW sbreq YfdV YfdU[] [] [(strlit x,n)] [] [] (bodyof(strlit f)) &&excludes_site sb_mark YfdU(bodyof(strlit f)).
Example serial_ok:forallb(fcheckA sbW sbreq YfdV YfdU[])serial_names=true/\
forallb(YaG sb_mark YfdU)(functions guestAst)=true/\
YfdW "st_be64" "p" 8=true/\YfdW "st_be32" "p" 4=true/\
YfdW "u256_to_be32" "out" 32=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfdX {F}(en:state 64 F) (rb:prog 64)x n p c:code en=Yh ->chkA sbW sbreq YfdV YfdU[] [] [(strlit x,n)] [] []rb=true ->excludes_site sb_mark YfdU rb=true ->Ya en(strlit x)p ->YkL c scratchStart p n ->Ye0 rb en c.
Proof.
intros Ce Root X Hp Room.
pose proof(proj1 serial_ok)as Fl;pose proof(proj1(proj2 serial_ok))as Cl.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HA:forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart).
{ intros y sh args tl u R;exfalso;pose proof(YaU sb_mark YfdU Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached rb en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[(strlit x,n)]en).
{ intros y k v[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(Fall:forall g,YfdU g=true ->fcheckA sbW sbreq YfdV YfdU[]g=true).
{ intros g I;rewrite forallb_forall in Fl;exact(Fl g(Yru _ _ I)). }
apply(YfLH sbW rb en c).
- intros b e de dv s dst v A D V.
destruct(Yju de)as[k|]eqn:K.
+exfalso;pose proof(YaU sb_mark YfdU Cl _ _ _ _ Ce X(YjX _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+destruct(sep_actA_store c sbW sbreq YfdV YfdU[]scratchStart _ en[] [(strlit x,n)]Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst v A K D V)as(Fit& [Under|Over]);[apply YYd;exact Under|apply YeN7;lia].
- intros b e de dv s dst A D E.
destruct(sep_actA_byte c sbW sbreq YfdV YfdU[]scratchStart _ en[] [(strlit x,n)]Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst A D)as(_& [Under|Over]);[subst c;pose proof(YeQV dst);lia|exact(YeN8 c dst Over E)].
- intros b e q s g args bd ls rt _ _ W;discriminate W.
Qed.
End QbFt.
Module QbFu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QD2 QbFq QbFr QbFs QbFt QbFp Q8c.
Lemma YfdY f a:handled5 f=true ->YfVt f=false ->wreq3 f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,YfW1 in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Theorem YfdZ {F}(caller:state 64 F)r args ls rt ev c:In r YfdH ->code caller=Yh ->QJ.entry_call caller r args(bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Ye0(bodyof r)en c.
Proof.
intros Ir C Entry Ev Fr Below en HAall.
destruct QbFr.b5m_ok as(_&_&Rk&Cl).
pose proof(proj1(forallb_forall _ _)(proj1 bn_check)r Ir)as Root;cbv beta in Root.
pose proof(proj1(forallb_forall _ _)Rk r Ir)as Kp;cbv beta in Kp.
apply andb_true_iff in Kp as(Kp&X);apply andb_true_iff in Kp as(Keep&Port).
assert(Ce:code en=Yh)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof r)en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[]en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
destruct QbFt.serial_ok as(_&_&S64&S32&U256).
apply(YfLH isW3(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yju de)as[k|]eqn:K.
+exact(YeSt caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev(YjX _ _ _ _ _ _ _ A)Fr Out K D V).
+pose proof(sep_actA_store c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs YfdK b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply YYd;exact Under|apply YeN7;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actA_byte c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs YfdK b0 e0 de dv s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeQV dst);lia|exact(YeN8 c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YP _ _ Ce _ _(YjX _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs YfdK b0 e0 p s f args' A Here Wf)as(ie&rs&Ii&Wq&Rg&Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(YfVt f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YCs caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(YjX _ _ _ _ _ _ _ A))as Evs.
exact(YfVu s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeT2 s f args' bd ls' rt' Cs Hh En c).
+destruct(handled5 f)eqn:Hf.
2:{ exfalso;pose proof(YaU YfdM YfdP Cl _ _ _ _ Ce X(YjX _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YfdM]in M;unfold isWB in M;rewrite Wf,Hf in M;discriminate M. }
rewrite(YfdY f _ Hf Ez)in Wq.
set(a2:=map(csub ie)args')in*;clearbody a2.
pose proof Hf as Hf';unfold handled5,YfW1 in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(Yfcs s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(Yfcp s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfVz a2 rs Wq)as(d&v& -> & ->).
destruct(Ydl s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.QbDt.helper_decls)eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold YfdW in S64;apply andb_true_iff in S64 as(Rt&Xs).
exact(YfdX(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw(Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfW0 a2 rs Wq)as(d&v& -> & ->).
destruct(Ydl s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.QbDt.sb32_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold YfdW in S32;apply andb_true_iff in S32 as(Rt&Xs).
exact(YfdX(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw(Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(YfdT s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(Yfd0 a2 rs Wq)as(a0&d& -> & ->).
destruct(Ydl s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 QbFj.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold YfdW in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(YfdX(set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Rg d 32 w(or_introl eq_refl)Ew)).
Qed.
End QbFu.
Module QbFv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QzN Qci.
Definition YYh:=strlit "pre_p256verify".
Definition Yfda f:=isW1 f||bool_decide(f=strlit "digits_divmod").
Definition Yfdb(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=if bool_decide(f=strlit "digits_divmod") ||YfVt f then Some[]else if bool_decide(f=strlit "memzero")then wreq1 f args else None.
Definition Yfdc:renv:=[(strlit "u256_ws",640)].
Definition Yfdd:=Eval vm_compute in filter(fun f=>negb(Yfda f))(rootS YYh).
Definition Yfde:=Eval vm_compute in iter 16(rootS YYh) [].
Definition Yfdf:=tlook Yfde.
Definition Yfdg f:=memb f Yfdd.
Definition Yfdh(_:funname):list(nat*(N*N)):=[].
Example p256_checks:chkI Yfda Yfdb Yfdf Yfdg Yfdc Yfdh[] [] [] [] (QgC.bodyof YYh)=true/\
forallb(fcheckI Yfda Yfdb Yfdf Yfdg Yfdc Yfdh)Yfdd=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfdi f:Yfdg f=true ->fcheckI Yfda Yfdb Yfdf Yfdg Yfdc Yfdh f=true.
Proof. intro M;pose proof(proj2 p256_checks)as A;rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
End QbFv.
Module QbFw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QbB QzN QK7 QvT QCr QKX Qh2.
Local Opaque Yh guestAst evaluate.
Local Example digit_facts:sget(QiF.params(strlit "digits_divmod")) (strlit "u")=Some One/\
YeH(strlit "digits_divmod")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfdj {F} root(start s:state 64 F)args bd ls rt ws c:In root closed2 ->mapped s ->QJ.entry_call s(strlit "digits_divmod")args bd ls rt ->reached(QgC.bodyof root)start bd(set_locals ls(dec_clock s)) ->code start=Yh ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->Yod c s bd ls.
Proof.
intros Ir M En At C Ws Fit res last Run Kind.
pose proof(proj1 M)as Cs.
destruct res as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Kind;try contradiction.
2:{ subst tag;exfalso;exact(YjE(bd,set_locals ls(dec_clock s))Cs(Yr4 _ _ _ _ _ _ Cs En(proj2 digit_facts))_ _ Run payload eq_refl). }
destruct QKX.YeQw as(ps&Lk).
pose proof(Qh2.lookup_body s _ _ _ _ _ _ _ _ Cs En Lk)as Body;rewrite Body in At,Run.
destruct(QvT.Ye01 root start _ Ir C At)as(k&Ks&Hm&Nz).
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
destruct(QvT.entry_sok _ _ _ _ _ _ Cs En _ _(proj1 digit_facts))as(vu&U&Sh);destruct(Yfh vu Sh)as(up& ->).
exact(Ydzl(set_locals ls(dec_clock s))last ws k up c ret M U Ws Hm K16 Nz
ltac:(pose proof(w2n_lt c);lia)ltac:(lia)Run).
Qed.
End QbFw.
Module QbFx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QbFv QbFw QzN.
Local Opaque Yh guestAst evaluate.
Local Lemma Yfdk:In YYh closed2.
Proof. right;left;reflexivity. Qed.
Theorem Yfdl {F}(caller:state 64 F)args ls rt ev c ws:mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->w2n c<=scratchStart ->QJ.entry_call caller YYh args(bodyof YYh)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof YYh)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Yod c caller(bodyof YYh)ls.
Proof.
intros M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:YoT YYh=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yh)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof YYh)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(Ydzo YYh Yfdk)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(Yal _ _(YGJ _ _ I)_ _ _ _ Ce(K _ I)R));exact Ws. }
assert(HG:forall p s,reached(bodyof YYh)en p s ->sepG c scratchStart Yfdc s).
{ intros p s R g k v[E|[]]V;injection E as<- <-;rewrite(Keep _ _ R)in V;injection V as<-;unfold YkL;lia. }
assert(Ro:sepH c scratchStart[]en)by(intros g k p[]).
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeSn Yfda(bodyof YYh)en c Ce(checked_callee _ _ _ _ _ _ C Entry)
(YeSr _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yju de)as[k|]eqn:K end.
*exact(YeSt caller s YYh args(bodyof YYh)ls rt _ _ k dst v ev c C Port Entry Ev(YjX _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actI_store c Yfda Yfdb Yfdf Yfdg Yfdc Yfdh scratchStart(bodyof YYh)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)Yfdi b0 e0 _ _ s dst v A K D V)as(FitD& [Under|Over]);[apply YYd;exact Under|apply YeN7;lia].
+intros dst D;destruct(sep_actI_byte c Yfda Yfdb Yfdf Yfdg Yfdc Yfdh scratchStart(bodyof YYh)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)Yfdi b0 e0 _ _ s dst A D)as(_& [Under|Over]);[intro E;subst c;pose proof(YeQV dst);lia|exact(YeN8 c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(YjX _ _ _ _ _ _ _ A)as R.
pose proof(YP _ _ Ce _ _ R)as Cs.
destruct(YfVt f)eqn:Ez.
{ assert(Writes:Ye0 bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YCs caller YYh args(bodyof YYh)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfVu s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeT2 s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(Yg3 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(Yfdj YYh en s actual bd als art ws c Yfdk(path_mapped _ en _ _ M R)En _ Ce(Keep _ _ R)Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c Yfda Yfdb Yfdf Yfdg Yfdc Yfdh scratchStart(bodyof YYh)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)Yfdi b0 e0 p s f actual A Here Wf)as(rs&Req&Range).
unfold Yfdb in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(bool_decide(f=strlit "memzero"))eqn:Zero;[|discriminate Req].
apply bool_decide_spec in Zero;subst f.
pose proof(Yfcs s actual bd als art rs c Cs En Req Range)as Writes.
intros r t Eval _;exact(Yg3 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbFx.
Module QbFy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QzN Qci.
Definition YW5:=strlit "pre_ecrecover".
Definition Yfdm f:=isW1 f||bool_decide(f=strlit "digits_divmod").
Definition Yfdn(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=if bool_decide(f=strlit "digits_divmod") ||YfVt f then Some[]else if bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "keccak256")then wreq1 f args else None.
Definition Yfdo:renv:=[(strlit "u256_ws",640)].
Definition Yfdp:=Eval vm_compute in filter(fun f=>negb(Yfdm f))(rootS YW5).
Definition Yfdq:=Eval vm_compute in iter 16(rootS YW5) [].
Definition Yfdr:=tlook Yfdq.
Definition Yfds f:=memb f Yfdp.
Definition Yfdt(_:funname):list(nat*(N*N)):=[].
Example recovery_checks:chkI Yfdm Yfdn Yfdr Yfds Yfdo Yfdt[] [] [] [] (QgC.bodyof YW5)=true/\
forallb(fcheckI Yfdm Yfdn Yfdr Yfds Yfdo Yfdt)Yfdp=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfdu f:Yfds f=true ->fcheckI Yfdm Yfdn Yfdr Yfds Yfdo Yfdt f=true.
Proof. intro M;pose proof(proj2 recovery_checks)as A;rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
End QbFy.
Module QbFz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC QzN QbFj QbE0 QbDz Qci Qd0.
Open Scope N_scope.
 
Fixpoint hc_growE(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_growE n(bad++map fst(filter(fun it=>negb(YfVv(fst it)bad) &&existsb(fun g=>YfVv g bad)(snd it))YfVw))end.
Lemma Yfdv args rs:wreq1(strlit "keccak256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq1;rewrite !(proj2(bool_decide_spec _)eq_refl).
assert(B:forall g,In g[strlit "memzero";strlit "memcpy";strlit "st_be64";strlit "st_be32";strlit "u256_to_be32";strlit "buffer_read"] ->bool_decide(strlit "keccak256"=g)=false)by(intros g I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I).
rewrite !B by(cbn;tauto).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Local Opaque Yh guestAst evaluate dispatcher.
End QbFz.
Module QbG0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ Qcd QbB2 Qzk QsK QfH QeA QaZ QbFz.
Local Opaque evaluate Yh guestAst.
Theorem Yfdw {F}(s:state 64 F)args bd ls rt c rs:code s=Yh ->Yb5 s Yc9 Yc8 YG ->w2n YG<=w2n c ->QJ.entry_call s(strlit "keccak256")args bd ls rt ->wreq1(strlit "keccak256")args=Some rs ->
(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->YkL c scratchStart a n) ->Yod c s bd ls.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Front Enter Req Range r t Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(YjE(bd,set_locals ls(dec_clock s))C(Yr4 _ _ _ _ _ _ C Enter ltac:(vm_compute;reflexivity))_ _ Run payload eq_refl). }
destruct(Yfdv args rs Req)as(src&len&dst& -> & ->).
destruct(Ydl s _[src;len;dst]bd ls rt _ _ _ 2%nat(strlit "out")dst C Enter
ProofBatch0082.QbB2.observed_keccak_decl eq_refl eq_refl)as(out& -> &Eout&Out).
destruct(Ydl s _[src;len;dst]_ ls rt _ _ _ 1%nat(strlit "n")len C Enter
ProofBatch0082.QbB2.observed_keccak_decl eq_refl eq_refl)as(n&_&_&Len).
destruct(Range dst 32 out(or_introl eq_refl)Eout)as(Fit&Gap).
pose proof(w2n_lt c)as Limit;pose proof ProofBatch0084.QbDt.scratch_room2 as Hd.
refine(Ybmn(set_locals ls(dec_clock s))t Yc9 Yc8
out(w2n n)ret C St Pad Out _(w2n_lt n)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run(YiE c(memory s c))_ _).
- rewrite n2w_w2n;exact Len.
- unfold Yx3,Yin,YnF;cbn[YiE cells];destruct Gap;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QbG0.
Module QbG1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QbFy QbG0 Qcd Qkc QbB2 QbFt QbFs QbFw QzN.
Local Opaque Yh guestAst evaluate.
Local Lemma recovery_member:In YW5 closed2.
Proof. left;reflexivity. Qed.
Theorem Yfdx {F}(caller:state 64 F)args ls rt ev c ws:Yb5 caller Yc9 Yc8 YG ->w2n YG<=w2n c ->mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->w2n c<=scratchStart ->QJ.entry_call caller YW5 args(bodyof YW5)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof YW5)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Yod c caller(bodyof YW5)ls.
Proof.
intros Layout Front M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:YoT YW5=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yh)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof YW5)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(Ydzo YW5 recovery_member)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(Yal _ _(YGJ _ _ I)_ _ _ _ Ce(K _ I)R));exact Ws. }
assert(HG:forall p s,reached(bodyof YW5)en p s ->sepG c scratchStart Yfdo s).
{ intros p s R g k v[E|[]]V;injection E as<- <-;rewrite(Keep _ _ R)in V;injection V as<-;unfold YkL;lia. }
assert(Ro:sepH c scratchStart[]en)by(intros g k p[]).
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeSn Yfdm(bodyof YW5)en c Ce(checked_callee _ _ _ _ _ _ C Entry)
(YeSr _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yju de)as[k|]eqn:K end.
*exact(YeSt caller s YW5 args(bodyof YW5)ls rt _ _ k dst v ev c C Port Entry Ev(YjX _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actI_store c Yfdm Yfdn Yfdr Yfds Yfdo Yfdt scratchStart(bodyof YW5)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)Yfdu b0 e0 _ _ s dst v A K D V)as(FitD& [Under|Over]);[apply YYd;exact Under|apply YeN7;lia].
+intros dst D;destruct(sep_actI_byte c Yfdm Yfdn Yfdr Yfds Yfdo Yfdt scratchStart(bodyof YW5)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)Yfdu b0 e0 _ _ s dst A D)as(_& [Under|Over]);[intro E;subst c;pose proof(YeQV dst);lia|exact(YeN8 c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(YjX _ _ _ _ _ _ _ A)as R.
pose proof(YP _ _ Ce _ _ R)as Cs.
destruct(YfVt f)eqn:Ez.
{ assert(Writes:Ye0 bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YCs caller YW5 args(bodyof YW5)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfVu s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeT2 s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(Yg3 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(Yfdj YW5 en s actual bd als art ws c recovery_member(path_mapped _ en _ _ M R)En _ Ce(Keep _ _ R)Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c Yfdm Yfdn Yfdr Yfds Yfdo Yfdt scratchStart(bodyof YW5)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)Yfdu b0 e0 p s f actual A Here Wf)as(rs&Req&Range).
unfold Yfdn in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(_||_)%bool eqn:Cases in Req;[|discriminate Req].
repeat rewrite orb_true_iff in Cases.
destruct Cases as[NonHash|Hash].
2:{ apply bool_decide_spec in Hash;subst f.
refine(Yfdw s actual bd als art c rs Cs _ Front En Req Range).
pose proof(proj1(forallb_forall _ _)ProofBatch0082.QbB2.signature_keccak_keys YW5 recovery_member)as Keeps.
apply andb_true_iff in Keeps as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Sc&Pc).
unfold Yb5;rewrite(proj2(Yal _ _ Sc _ en _ _ Ce Ks R)),
(proj2(Yal _ _ Pc _ en _ _ Ce Kp R));exact Layout. }
assert(Writes:Ye0 bd(set_locals als(dec_clock s))c).
{ destruct NonHash as[[[Zero|Copy]|Read]|Serial].
- apply bool_decide_spec in Zero;subst f;exact(Yfcs s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Copy;subst f;exact(Yfcp s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Read;subst f;exact(YfdT s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Serial;subst f.
destruct(Yfd0 actual rs Req)as(a0&d& -> & ->).
destruct(Ydl s _[a0;d]bd als art _ _ _ 1%nat(strlit "out")d Cs En QbFj.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
destruct QbFt.serial_ok as(_&_&_&_&U256).
unfold YfdW in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(YfdX(set_locals als(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Range d 32 w(or_introl eq_refl)Ew)). }
intros r t Eval _;exact(Yg3 bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbG1.
Module QbG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QD2 Q8c.
Definition Yfdy:=List.map strlit["pre_alt_bn128_pairing_check"].
Definition Yfdz:=Eval vm_compute in flat_map rootSB Yfdy.
Definition Yfe0:=Eval vm_compute in iter3 16 Yfdz[].
Definition Yfe1(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else
if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook Yfe0 f.
Definition pair_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(Yfe1 f,[])].
Definition pair_in f:=memb f Yfdz.
Example pair_check:forallb(fun r=>chkA isWB wreqB pair_contract pair_in[] [] [] [] [] (bodyof r))Yfdy=true/\
forallb(fcheckA isWB wreqB pair_contract pair_in[])Yfdz=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfe2 f:pair_in f=true ->fcheckA isWB wreqB pair_contract pair_in[]f=true.
Proof. intro M;pose proof(proj2 pair_check)as A;rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
End QbG2.
Module QbG3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Import Q8c QBu QD2 QEp LinRel Qci Qd0 Qhv SiteTracker QoW Qa2 QFr QbE0 QbFN Qq6 QbDz QaY QcA Qfu Ql3.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Yfe3 {F} k sh f args q(s t:state 64 F)r:evaluate(DecCall k sh f args q,s)=(r,t) ->
(r=None \/r=Some Continue \/exists v,r=Some(Return v)) ->exists val u last,evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(clock s=?0)eqn:C;[injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r0|]z]eqn:Run;[destruct r0|];try solve[injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- _;destruct Nr as[D|[D|(v' &D)]];discriminate D].
destruct(evaluate(q,_))as[r' last]eqn:Body;injection E as<- <-.
exists v,z,last;split;[exact Body|reflexivity].
Qed.
Definition pdB:prog 64:=Seq(Assign Local(strlit "i")(Op asm.Sub[kv "i";panLang.Const(n2w 1)]))
(DecCall(strlit "z")One(strlit "is_zero_bytes")[Op asm.Add[kv "a";Panop Mul[kv "i";panLang.Const(n2w 32)]];panLang.Const(n2w 32)]
(If(Cmp asm.Equal(kv "z")(panLang.Const(n2w 0)))(panLang.Return(kv "i"))panLang.Skip)).
Definition pdW:prog 64:=While(Cmp asm.Lower(panLang.Const(n2w 0))(kv "i"))pdB.
Definition pdBody:prog 64:=Dec(strlit "i")One(kv "n")(Seq pdW(panLang.Return(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]))).
Lemma pd_eq:Yi guestFn_fq_poly_deg=pdBody.
Proof. reflexivity. Qed.
Lemma pdB_run {F}(s u:state 64 F)r iw:evaluate(pdB,s)=(r,u) ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->
(r=None/\FLOOKUP(locals u)(strlit "i")=Some(ValWord(iw-n2w 1)%w)) \/r=Some(Return(ValWord(iw-n2w 1)%w)) \/
(r<>None/\r<>Some Continue/\forall v,r<>Some(Return v)).
Proof.
intros E Li;unfold pdB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(Assign _ _ _,s))as[[r1|]m]eqn:Ea.
- injection E as<- <-;right;right.
rewrite evaluate_eqn in Ea;cbn[evaluate_body]in Ea.
destruct(eval s _);[destruct(is_valid_value _ _ _ _);[discriminate Ea|]|];injection Ea as<- _;
(split;[discriminate|split;[discriminate|intros v9 D;discriminate D]]).
- destruct(YHm _ _ _ _ Ea)as(v1&Ev1& ->).
unfold kv in Ev1;cbn[eval extra.OPT_MMAP]in Ev1;rewrite Li in Ev1;cbn in Ev1;injection Ev1 as<-.
set(m:=set_var(strlit "i")(ValWord(iw-n2w 1)%w)s)in E.
assert(Lm:FLOOKUP(locals m)(strlit "i")=Some(ValWord(iw-n2w 1)%w))by exact(YnN _ _ _).
destruct r as[[| | | |v|tag exn|ev']|];try(right;right;split;[discriminate|split;[discriminate|intros v' D;discriminate D]];fail).
+exfalso;destruct(Yfe3 _ _ _ _ _ _ _ _ E(or_intror(or_introl eq_refl)))as(val&u0&last&Eq&_).
destruct(YeSR _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _);rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;[destruct(eval _ _);[destruct(_<=?_)|]|];discriminate Eb.
+right;left;destruct(Yfe3 _ _ _ _ _ _ _ _ E(or_intror(or_intror(ex_intro _ v eq_refl))))as(val&u0&last&Eq&_).
destruct(YeSR _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _).
*assert(Ei:eval(set_var(strlit "z")val(set_locals(locals m)u0))(kv "i")=Some(ValWord(iw-n2w 1)%w)).
{ unfold kv;cbn[eval];rewrite Yti by discriminate;exact Lm. }
destruct(Yl7 _ _ _ _ _ Ei Eb)as(-> &_);reflexivity.
*rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;discriminate Eb.
+left;destruct(Yfe3 _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val&u0&last&Eq& ->).
destruct(YeSR _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _).
*exfalso;rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval _ _);[destruct(_<=?_)|];discriminate Eb.
*rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;injection Eb as<-.
split;[reflexivity|cbn[set_locals locals];rewrite YcLT;destruct(decide _)as[Q|_];[discriminate Q|]].
rewrite Yti by discriminate;exact Lm.
Qed.
Lemma pdW_ret {F}(nw:word 64):forall(s t:state 64 F)iw r,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None/\forall v,r<>Some(Return v)).
Proof.
assert(G:forall k(s t:state 64 F)iw r,clock s=k ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None/\forall v,r<>Some(Return v))).
{ intro k;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t iw r Ck Li Bi E.
destruct(while_step _ _ _ _ _ E)as[(w&Gv&W0& -> &_)|[(w&Gv&Nz&Cl&r1&u1&B&Rest)|(Nn&Nr)]];[left;reflexivity| |right;right;exact(conj Nn Nr)].
unfold kv in Gv;cbn[eval]in Gv;rewrite Li in Gv;cbn in Gv;injection Gv as Gv.
pose proof(YdPX asm.Lower(n2w 0)iw w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;change(w2n(n2w 0:word 64))with 0 in Tr.
assert(Sub:w2n(iw-n2w 1)%w=w2n iw-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia]).
destruct(pdB_run(dec_clock s)u1 r1 iw B Li)as[(-> &Lu)|[->|(N1&N2&N3)]].
- destruct Rest as[(_&E1)|[(Rb&_)|(N1&_)]];[|discriminate Rb|exfalso;exact(N1 eq_refl)].
assert(Lt:clock u1<k).
{ pose proof(panSem.evaluate_clock _ _ _ _ B)as Cb;change(clock(dec_clock s))with(clock s-1)in Cb;lia. }
exact(IH(clock u1)Lt u1 t _ r eq_refl Lu ltac:(lia)E1).
- destruct Rest as[([Q|Q] &_)|[(Rb&_)|(_&_&_&Rr&_)]];try discriminate Q;[discriminate Rb|].
right;left;exists(iw-n2w 1)%w;split;[exact Rr|lia].
- destruct Rest as[([Q|Q] &_)|[(_& -> &_)|(_&_&_&Rr&_)]].
+exfalso;exact(N1 Q).
+exfalso;exact(N2 Q).
+left;reflexivity.
+right;right;subst r;split;[exact N1|exact N3]. }
intros s t iw r;exact(G(clock s)s t iw r eq_refl).
Qed.
 
Theorem Yfe4 {F}(en t:state 64 F)nw v:FLOOKUP(locals en)(strlit "n")=Some(ValWord nw) ->evaluate(Yi guestFn_fq_poly_deg,en)=(Some(Return v),t) ->exists w,v=ValWord w/\(w2n w<w2n nw \/w=(n2w 0-n2w 1)%w).
Proof.
intros Ln E;rewrite pd_eq in E;unfold pdBody in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u1&V0&E1&_);unfold kv in V0;cbn[eval]in V0;rewrite Ln in V0;injection V0 as<-.
destruct(YLp _ _ _ _ _ E1)as[El|(m&El&Er)].
- destruct(pdW_ret nw _ _ nw _(YnN _ _ _)(N.le_refl _)El)as[Q|[(w&Q&Bw)|(_&N)]];[discriminate Q| |exfalso;exact(N v eq_refl)].
injection Q as ->;exists w;split;[reflexivity|left;exact Bw].
- assert(Ev:eval m(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)])=Some(ValWord(n2w 0-n2w 1)%w))by reflexivity.
destruct(Yl7 _ _ _ _ _ Ev Er)as(-> &_);exists(n2w 0-n2w 1)%w;split;[reflexivity|right;reflexivity].
Qed.
 
Definition nost(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false|_=>true end.
Definition SF:=map strlit["fq_sub";"fq_mul";"u256_add";"mod_sub";"u256_sub";"u256_lt";"u256_add_carry";"mod_half";"u256_is_zero";"modinv_bin";
"fq_inv";"is_zero_bytes";"fq_poly_deg"].
Local Example SF_ok:forallb(fun h=>forallb(fun f=>memb f SF)(callees(bodyof h)))SF=true/\forallb(fun h=>forallb nost(subs(bodyof h)))SF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfe5 {F} g(en:state 64 F)c:code en=Yh ->memb g SF=true ->Ye0(bodyof g)en c.
Proof.
intros Code Ig;destruct SF_ok as(Cl&Ns).
assert(Ns':forall h p,In h SF ->In p(subs(bodyof h)) ->nost p=true)by(intros h p Ih Ip;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Ns h Ih)p Ip)).
assert(Cl':forall h f,In h SF ->In f(callees(bodyof h)) ->In f SF)by(intros h f Ih If;exact(Yru f SF(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Cl h Ih)f If))).
pose proof(Yru g SF Ig)as Ig'.
assert(Scope:forall p(s:state 64 F),reached(bodyof g)en p s ->exists h,In h SF/\In p(subs(bodyof h))).
{ intros p s R;destruct(Ydjx(bodyof g)en SF Code(fun f I=>Cl' g f Ig' I)Cl' p s R)as[L|X];[exists g;split;[exact Ig'|exact(lreach_sub _ _ _ _ L)]|exact X]. }
split.
- intros de dv s dst v R;destruct(Scope _ _ R)as(h&Ih&Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
- intros de dv s dst R;destruct(Scope _ _ R)as(h&Ih&Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
Qed.
Lemma Yfe6 {F}(s:state 64 F)f args bd ls rt c:code s=Yh ->QJ.entry_call s f args bd ls rt ->memb f SF=true ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof. intros C En M;rewrite(entry_body s f args bd ls rt C En);exact(Yfe5 f(set_locals ls(dec_clock s))c C M). Qed.
Lemma Yfe7 {F} k f args(s u:state 64 F):evaluate(panLang.Call(Some(Some(Local,k),None))f args,s)=(None,u) ->exists v z,is_valid_value s Local k v=true/\u=set_var k v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z].
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _)eqn:Vv;[injection E as<-;exists v,z;split;[exact Vv|reflexivity]|discriminate E].
Qed.
Lemma Yfe8(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->length(flatten v)=4%nat.
Proof.
destruct v as[wl|vs|nm vs];cbn;try discriminate;intro Q;injection Q as Q.
destruct vs as[|a[|b[|c[|d[|e r]]]]];cbn in Q;try discriminate Q;injection Q as Qa Qb Qc Qd.
cbn;rewrite !length_app,(YdHY a Qa),(YdHY b Qb),(YdHY c Qc),(YdHY d Qd);reflexivity.
Qed.
Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
 
Definition c4:shape:=Comb[One;One;One;One].
Definition smAddr:exp 64:=Op asm.Add[kv "a";Panop Mul[Op asm.Add[kv "s";kv "i"];panLang.Const(n2w 32)]].
Definition smWB:prog 64:=Dec(strlit "bi")c4(panLang.Load c4(Op asm.Add[kv "b";Panop Mul[kv "i";panLang.Const(n2w 32)]]))
(DecCall(strlit "p")c4(strlit "fq_mul")[kv "q";kv "bi"]
(Dec(strlit "ai")c4(panLang.Load c4 smAddr)
(Seq(panLang.Call(Some(Some(Local,strlit "ai"),None))(strlit "fq_sub")[kv "ai";kv "p"])
(Seq(panLang.Store smAddr(kv "ai"))(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])))))).
Definition smW:prog 64:=While(Cmp asm.NotLower(kv "db")(kv "i"))smWB.
Definition smB:prog 64:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq smW(panLang.Return(panLang.Const(n2w 0)))).
Lemma sm_eq:Yi guestFn_fq_poly_submul=smB.
Proof. reflexivity. Qed.
Definition inbody(q:prog 64):bool:=match q with While _ _|panLang.Return _=>false|Dec x _ _ _=>negb(bool_decide(x=strlit "i")) |Seq(While _ _)_=>false|_=>true end.
Definition inai(q:prog 64):bool:=match q with Seq(panLang.Call _ _ _)_|panLang.Call _ _ _|Seq(panLang.Store _ _)_|panLang.Store _ _|Assign _ _ _=>true|_=>false end.
Definition SMI {F}(dbw:word 64)(q:prog 64)(u:state 64 F):=
(inbody q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n iw<=w2n dbw) /\
(inai q=true ->forall v,FLOOKUP(locals u)(strlit "ai")=Some v ->shape_of v=c4).
Lemma SMI_tr {F} dbw p q(s u:state 64 F):implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals s)(strlit "i") ->FLOOKUP(locals u)(strlit "ai")=FLOOKUP(locals s)(strlit "ai") ->SMI dbw p s ->SMI dbw q u.
Proof.
intros B1 B2 Ei Ea(H1&H2);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Ei;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite Ea;exact(H2 B2).
Qed.
Lemma SMI_vac {F} dbw q(u:state 64 F):inbody q=false ->inai q=false ->SMI dbw q u.
Proof. intros B1 B2;split;intro Q;congruence. Qed.
Lemma SMI_wbody {F} dbw q(s:state 64 F)w:eval s(Cmp asm.NotLower(kv "db")(kv "i"))=Some(ValWord w) ->w<>n2w 0 ->FLOOKUP(locals s)(strlit "db")=Some(ValWord dbw) ->inai q=false ->SMI dbw q(dec_clock s).
Proof.
intros Gv Nz Ld Ai;split;[|intro Q;congruence];intros _.
destruct(cmp_words _ _ _ _ _ Gv)as(a&b&La&Lb);rewrite Ld in La;injection La as<-.
rewrite(cmp_eval _ _ _ _ dbw b Ld Lb)in Gv;injection Gv as Gv.
pose proof(YdPX asm.NotLower dbw b w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
exists b;split;[exact Lb|].
destruct(N.le_gt_cases(w2n b)(w2n dbw))as[L|L];[exact L|apply(proj2(WORD_LO dbw b))in L;rewrite L in Tr;discriminate Tr].
Qed.
Lemma SMI_decai {F} dbw p q(s:state 64 F)val:c4=shape_of val ->implb(inbody q)(inbody p)=true ->SMI dbw p s ->SMI dbw q(set_var(strlit "ai")val s).
Proof.
intros Sh B1(H1&_);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Yti by discriminate;exact(H1 B1).
- intros _;rewrite YnN;intros v E;injection E as<-;symmetry;exact Sh.
Qed.
Lemma SMI_subret {F} dbw p q(s u:state 64 F)f args:evaluate(panLang.Call(Some(Some(Local,strlit "ai"),None))f args,s)=(None,u) ->implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->SMI dbw p s ->SMI dbw q u.
Proof.
intros E B1 B2(H1&H2);destruct(Yfe7 _ _ _ _ _ E)as(v&z&Vv& ->);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Yti by discriminate;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite YnN;intros v' E';injection E' as<-.
unfold is_valid_value,lookup_kvar in Vv;destruct(FLOOKUP(locals s)(strlit "ai"))as[w|]eqn:La;[|discriminate Vv].
apply bool_decide_spec in Vv;rewrite Vv;exact(H2 B2 w eq_refl).
Qed.
Lemma sm_inv {F}(en:state 64 F)dbw q u:FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->lreach smB en q u ->SMI dbw q u.
Proof.
intros Ld R;induction R as[|p s q u R IH L];[exact(SMI_vac dbw smB en ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))|].
pose proof(YiR(strlit "db")smB en p s ltac:(vm_compute;reflexivity)R)as Lds;rewrite Ld in Lds.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qci.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[refine(SMI_vac dbw _ _ _ _);vm_compute;reflexivity|match goal with Hx:evaluate(panLang.Call(Some(Some _,None))_ _,_)=(None,_) |- _=>refine(SMI_subret dbw _ _ _ _ _ _ Hx _ _ IH);vm_compute;reflexivity end|match goal with Gx:eval _(Cmp asm.NotLower _ _)=Some(ValWord _),Nx:_<>n2w 0|- _=>refine(SMI_wbody dbw _ _ _ Gx Nx Lds _);vm_compute;reflexivity end|match goal with Sx:Comb _=shape_of _|- SMI _ _(set_var(strlit "ai")_ _)=>refine(SMI_decai dbw _ _ _ _ Sx _ IH);vm_compute;reflexivity end|match goal with Hx:evaluate(?pp,_)=(None,_) |- _=>pose proof(YeJ(strlit "i")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K1;pose proof(YeJ(strlit "ai")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K2;refine(SMI_tr dbw _ _ _ _ _ _ K1 K2 IH);vm_compute;reflexivity end|refine(SMI_tr dbw _ _ _ _ _ _ _ _ IH);[vm_compute;reflexivity|vm_compute;reflexivity|first[reflexivity|rewrite Yti by discriminate;reflexivity]|first[reflexivity|rewrite Yti by discriminate;reflexivity]]].
Qed.
Definition isWsm(f:funname):bool:=bool_decide(f=strlit "fq_mul") ||bool_decide(f=strlit "fq_sub").
Lemma sm_act {F}(en:state 64 F)b0 e0 q u:act isWsm smB en b0 e0 q u ->lreach smB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YKc _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWsm(Qci.callees smB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Theorem Yfe9 {F}(en:state 64 F)(aw sw dbw c:word 64):code en=Yh ->FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->Ye0(Yi guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12 Ra Hc;rewrite sm_eq.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0.
apply(YfLH isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1&H2).
pose proof(YiR(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(YiR(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qci.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(Yfe8 v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32;
[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply YdJO;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]);
[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|right;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;cbv[smB smW smWB smAddr c4 kv Qci.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(YP _ _ Ce _ _(YjX _ _ _ _ _ _ _ A))as Cs.
refine(Yfe6 s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP Yh(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)],
(Yi guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YfeA {F}(s:state 64 F)args bd ls rt c:code s=Yh ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra Hc.
destruct(Ydl s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p& -> &Ep&Hp).
rewrite Ea in Ep;injection Ep as<-.
destruct(Ydl s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3&_&Ep3&Hp3).
rewrite Es in Ep3;injection Ep3 as<-.
destruct(Ydl s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4&_&Ep4&Hp4).
rewrite Ed in Ep4;injection Ep4 as<-.
exact(Yfe9(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=Yh)Hp Hp3 Hp4 B12 Ra Hc).
Qed.
End QbG3.
Module QbG4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Import Q8c QBu QD2 Qci Qd0 Qhv SiteTracker QoW Qa2 QFr QbE0 Qq6 QaY QcA Qfu Ql3 QaO QbG3 QbDz QsN.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbFb.
Theorem YfeB {F}(en:state 64 F)(aw sw dbw c:word 64):code en=Yh ->FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->YkL c scratchStart aw 416 ->Ye0(Yi guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12(Ra&Gap);rewrite sm_eq.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0.
apply(YfLH isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1&H2).
pose proof(YiR(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(YiR(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qci.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(Yfe8 v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32;
[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply YdJO;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]);
[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;cbv[smB smW smWB smAddr c4 kv Qci.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(YP _ _ Ce _ _(YjX _ _ _ _ _ _ _ A))as Cs.
refine(Yfe6 s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP Yh(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)],
(Yi guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YfeC {F}(s:state 64 F)args bd ls rt c:code s=Yh ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->YkL c scratchStart aw 416 ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra.
destruct(Ydl s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p& -> &Ep&Hp).
rewrite Ea in Ep;injection Ep as<-.
destruct(Ydl s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3&_&Ep3&Hp3).
rewrite Es in Ep3;injection Ep3 as<-.
destruct(Ydl s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4&_&Ep4&Hp4).
rewrite Ed in Ep4;injection Ep4 as<-.
exact(YfeB(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=Yh)Hp Hp3 Hp4 B12 Ra).
Qed.
End QbG4.
Module QbG5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Import Q8c QBu QD2 Qci Qd0 Qhv SiteTracker QoW Qa2 QFr QbE0 Qq6 QaY QcA Qfu Ql3 QaO QbG3 QbDz QsN.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbFb QbG4 Q5B Qacp.
Section Protected.
Variable c:word 64.
 
 
Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true|_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w/\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p/\YkL c scratchStart p 416.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&match args with[_;panLang.Const k]=>w2n k=?13|_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x&&inG y|_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with|Assign Local x e=>if vcons x then copyok x e else true|Dec x _ e b=>(if vcons x then copyok x e else true) &&vframed b|DecCall x sh f args b=>(if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 sh)else true) &&vframed b|While _ b=>vframed b|Seq a b|If _ a b=>vframed a&&vframed b|panLang.Call(Some(None,None))_ _=>true|panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x&&degcall f args else true|panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N&N3);apply orb_false_iff in N as(N1&N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F)x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F)x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP Yh(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yi guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F)f args vs b ls sh v z:code s=Yh ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df&Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa&wb& -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _<-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY|++list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yfe4 _ _ w v Ln E)as(w' & -> &B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F)r,code s=Yh ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;exact I0].
destruct(negb _);[|injection E as<- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false/\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F)x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx&Gy).
cbn[eval]in E;destruct(I _ _ E)as(R&_);destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F)x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F)x f args vs b ls sh v z:code st=Yh ->(if vcons x then inD x&&degcall f args else true)=true ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx&Dc);destruct(D_disj _ Dx)as(Gx&Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F)x shd f args vs b ls sh v z:code st=Yh ->
(if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 shd)else true)=true ->shape_of v=shd ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx&S4);destruct(C_disj _ Cx)as(Gx&Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[exact I0|contradiction]].
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce&Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
-   destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction];destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+injection E as<- <-;exact I0.
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx&Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as<- <-;contradiction];assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1&_);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as<- <-.
assert(Cz:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
 
Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true<->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_&L)|(Q&_)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q&_)|(Q&_)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
 
Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' &Q& [B|M])L;injection Q as<-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia)B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
 
Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' &Q& [B|M])B1 L;injection Q as<-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
 
Definition fqB:prog 64:=Eval cbv[Yi guestFn_fq12_inv]in Yi guestFn_fq12_inv.
Lemma fqB_eq:Yi guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x|_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x|[]=>false end.
Definition fcls(q:prog 64):nat:=match q with|DecCall x _ _ _ _=>if bool_decide(x=strlit "d0")then 1 else if bool_decide(x=strlit "linv")then 1 else
if bool_decide(x=strlit "cf")then 2 else if bool_decide(x=strlit "qz")then 3 else if bool_decide(x=strlit "ri")then 4 else 0|Dec x _ _ _=>if bool_decide(x=strlit "lead")then 1 else if bool_decide(x=strlit "top")then 2 else
if bool_decide(x=strlit "qj")then 3 else if bool_decide(x=strlit "si")then 4 else 0|Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0|panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else
if callhead f args "fq_poly_submul" "tmp" then 3 else 0|Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1|Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0|Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz")then 3 else 0|_=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\
1<=w2n w1/\w2n w1<=w2n w0/\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u/\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[]end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p ->
(forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_&HA&HB&HC&HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0&w1&L0&L1&B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&kk))=true ->
(kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq&Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F)r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(YeJ k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=Yh ->evaluate(a,s)=(None,u) ->
((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F)r:vframed b=true ->code s=Yh ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F)x v:good x v ->((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite Yti by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F)x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as<-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(YdPY asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F)w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I&HA&_).
destruct(HA Cp)as(w1&L1&B1).
destruct(cmp_words _ _ _ _ _ G)as(w0&w1' &L0&L1');rewrite L1 in L1';injection L1' as<-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(YdPX asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F)x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(YdPX asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F)x sh f args q body ls rt val u0:code s=Yh ->vframed(DecCall x sh f args q)=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs&Av&L&Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V&_).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F)x k body ls rt val u0:inG x=true ->code s=Yh ->QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k ->
(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(Yfcd c s u0 _ body ls rt k val C En eq_refl HA E)as(p& -> &B);unfold YkL in B.
destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exists p;split;[reflexivity|unfold YkL;lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F)q u:code en=Yh ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(Yc2 _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qci.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[match goal with Hx:eval _ ?e=Some ?v|- NI _(set_var ?x ?v _)=>refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val= ?sh|- NI ?qq(set_var ?x ?val(set_locals _ _))=>first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]]end|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity]end|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue|- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0|- NI _(dec_clock _)=>first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity]end|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F)b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YKc _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qci.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F)x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p/\YkL c scratchStart p 416.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
 
Lemma mem_call {F}(s:state 64 F)f args bd ls rt x p k:code s=Yh ->QJ.entry_call s f args bd ls rt ->
(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->FLOOKUP(locals s)x=Some(ValWord p) ->YkL c scratchStart p(w2n k) ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room;unfold YkL in Room;pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0.
destruct(ProofBatch0084.QbDt.helper_decls)as(_&Dz&Dc).
destruct Cs as[(-> & ->)|(sr& -> & ->)].
- destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(Ydl s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YdBy _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
- destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(Ydl s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YdOI _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x&& (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") &&roomok x k| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") &&roomok x k|_=>false end.
Lemma mem_site {F}(s:state 64 F)f args bd ls rt dw:code s=Yh ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->YkL c scratchStart dw 384 ->QJ.entry_call s f args bd ls rt ->memok f args=true ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M;destruct(ProofBatch0084.QbDt.helper_decls)as(_&Dz&Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->Ye0 bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr& -> & ->)];
[destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base&_&Eb&_)
|destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base&_&Eb&_)];cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p&Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx&Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' &Q&Rp);injection Q as<-.
exact(mem_call s f args bd ls rt x p k C En Cs Lx ltac:(unfold YkL in*;lia)).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as<-.
exact(mem_call s f args bd ls rt _ dw k C En Cs Ld ltac:(unfold YkL in*;lia)). }
unfold memok in M;repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;apply andb_true_iff in M as(Fz&Rk);apply bool_decide_spec in Fz;first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F)bd ls rt p:code s=Yh ->NI p s ->fcls p=2%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&HB&_)Cp En;destruct(HB Cp)as(w0&w1&L0&L1&B1&B01&B0).
destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(YfeC s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp).
Qed.
Lemma sub_C {F}(s:state 64 F)bd ls rt p:code s=Yh ->NI p s ->fcls p=3%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&_&HC&_)Cp En;destruct(HC Cp)as(j&Lj&Bj).
destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(YfeC s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp).
Qed.
Theorem YfeD {F}(en:state 64 F)(dw:word 64):code en=Yh ->FLOOKUP(locals en)(strlit "d")=Some(ValWord dw) ->YkL c scratchStart dw 384 ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Ye0(Yi guestFn_fq12_inv)en c.
Proof.
intros Ce Ld Rd I0 HA;rewrite fqB_eq.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0.
assert(Site:forall p(s:state 64 F),lreach fqB en p s ->code s=Yh/\FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) /\NI p s).
{ intros p s R;split;[exact(Yc2 _ _ _ _ Ce R)|split;[rewrite(YiR(strlit "d")fqB en p s ltac:(vm_compute;reflexivity)R);exact Ld|exact(f_inv en p s Ce I0 HA R)]]. }
assert(W:forall dst v,YkL c scratchStart dst(8*N.of_nat(length(flatten v))) ->misses_words c dst(flatten v)).
{ intros dst v B;unfold YkL in B;apply YdJO;lia. }
apply(YfLH isWF fqB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Lds&H);pose proof H as(I&_&HB&_&HD).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qci.subs app]in I1.
apply W;unfold YkL in Rd|-*.
repeat(destruct I1 as[E|I1];[first[discriminate E|injection E as<- <-]|]);[..|destruct I1].
+cbn[eval]in D;destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)D)as(p&Q&Rp);unfold YkL in Rp;injection Q as<-.
cbn in V;injection V as<-;cbn;lia.
+cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p& -> &Rp);unfold YkL in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-;cbn in V;injection V as<-;cbn.
rewrite N.mod_small;unfold scratchStart in*;lia.
+cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p& -> &Rp);unfold YkL in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-;cbn in V;injection V as<-;cbn.
rewrite N.mod_small;unfold scratchStart in*;lia.
+cbn[eval]in D;destruct(group_room s(strlit "s1")_ I ltac:(vm_compute;reflexivity)D)as(p&Q&Rp);unfold YkL in Rp;injection Q as<-.
cbn in V;injection V as<-;cbn;lia.
+destruct(HB eq_refl)as(w0&w1&L0&L1&B1&B01&B0).
cbn[eval]in V;pose proof(Yfe8 v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Lq;[|discriminate D].
destruct(group_room s(strlit "q")_ I ltac:(vm_compute;reflexivity)Lq)as(p& -> &Rp);unfold YkL in Rp.
rewrite L0,L1 in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
assert(Mu:w2n((w0-w1)*n2w 32)%w=(w2n w0-w2n w1)*32)by(rewrite w2n_mul_small;rewrite Sub;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia].
+destruct(HD eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(Yfe8 v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Lds,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(Mu:w2n(iw*n2w 32)%w=w2n iw*32)by(rewrite w2n_mul_small;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(f_act en _ _ _ _ A))as I1;cbv[fqB Qci.subs app]in I1;repeat(destruct I1 as[I1|I1];[discriminate I1|]);destruct I1.
- intros b0 e0 p s f args bd ls rt A Here Wf En;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Lds&H);pose proof H as(I&_).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qci.subs app]in I1.
repeat(destruct I1 as[<-|I1];[cbn[YN]in Here;try contradiction|]);[..|destruct I1];destruct Here as[<- <-].
all:first[exact(Yfe6 s _ _ bd ls rt c Cs En ltac:(vm_compute;reflexivity))
|match goal with En:QJ.entry_call _ ?f _ _ _ _|- _=>exact(YeT2 s f _ bd ls rt Cs ltac:(vm_compute;reflexivity)En c)end|exact(mem_site s _ _ bd ls rt dw Cs I Lds Rd En ltac:(vm_compute;reflexivity))
|exact(sub_B s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)
|exact(sub_C s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)].
Qed.
Example fq_decl:FLOOKUP Yh(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yi guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YfeE {F}(s:state 64 F)args bd ls rt d dw:code s=Yh ->QJ.entry_call s(strlit "fq12_inv")args bd ls rt ->nth_error args 0=Some d ->eval s d=Some(ValWord dw) ->YkL c scratchStart dw 384 ->
(forall y sh a tl(u:state 64 F),reached bd(set_locals ls(dec_clock s))(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Nd Ed Rd HA;pose proof En as(vs&Av&_).
destruct(entry2 s _ _ _ _ args vs bd ls rt C fq_decl Av En)as(wd&wa& -> & -> & ->).
destruct(mmap_nth _ _ _ 0 _ Av Nd)as(y&Ny&Ey);rewrite Ed in Ey;injection Ey as<-;cbn in Ny;injection Ny as<-.
match goal with|- Ye0 _ ?en c=>refine(YfeD en _ C _ Rd _ _)end;
[cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity| |intros y sh a tl u R;exact(HA y sh a tl u(Yac _ _ _ _ R))].
intros x v L;destruct(vcons x)eqn:V;[exfalso|exact(good_free x v V)].
cbn[set_locals locals]in L;rewrite FLOOKUP_FUPDATE_LIST in L.
unfold vcons,inG,inD,inC in V;repeat rewrite orb_true_iff in V;destruct V as[[V|V]|V];apply existsb_exists in V as(g&Ig&Eg);apply bool_decide_spec in Eg;subst g;repeat(destruct Ig as[<-|Ig];[vm_compute in L;discriminate L|]);destruct Ig.
Qed.
End Protected.
End QbG5.
Module QbG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Import Q8c QBu QD2 Qci Qd0 Qhv SiteTracker QoW Qa2 QFr QbE0 Qq6 QaY QcA Qfu Ql3 QaO QbG3 QbDz QsN.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true|_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w/\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p/\w2n p+416<=scratchStart.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&match args with[_;panLang.Const k]=>w2n k=?13|_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x&&inG y|_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with|Assign Local x e=>if vcons x then copyok x e else true|Dec x _ e b=>(if vcons x then copyok x e else true) &&vframed b|DecCall x sh f args b=>(if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 sh)else true) &&vframed b|While _ b=>vframed b|Seq a b|If _ a b=>vframed a&&vframed b|panLang.Call(Some(None,None))_ _=>true|panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x&&degcall f args else true|panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N&N3);apply orb_false_iff in N as(N1&N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F)x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F)x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP Yh(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yi guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F)f args vs b ls sh v z:code s=Yh ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df&Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa&wb& -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _<-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY|++list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yfe4 _ _ w v Ln E)as(w' & -> &B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F)r,code s=Yh ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;exact I0].
destruct(negb _);[|injection E as<- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false/\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F)x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx&Gy).
cbn[eval]in E;destruct(I _ _ E)as(R&_);destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F)x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F)x f args vs b ls sh v z:code st=Yh ->(if vcons x then inD x&&degcall f args else true)=true ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx&Dc);destruct(D_disj _ Dx)as(Gx&Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F)x shd f args vs b ls sh v z:code st=Yh ->
(if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 shd)else true)=true ->shape_of v=shd ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx&S4);destruct(C_disj _ Cx)as(Gx&Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[exact I0|contradiction]].
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce&Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
-   destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction];destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+injection E as<- <-;exact I0.
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx&Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as<- <-;contradiction];assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1&_);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as<- <-.
assert(Cz:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
 
Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true<->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_&L)|(Q&_)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q&_)|(Q&_)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
 
Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' &Q& [B|M])L;injection Q as<-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia)B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
 
Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' &Q& [B|M])B1 L;injection Q as<-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
 
Definition fqB:prog 64:=Eval cbv[Yi guestFn_fq12_inv]in Yi guestFn_fq12_inv.
Lemma fqB_eq:Yi guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x|_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x|[]=>false end.
Definition fcls(q:prog 64):nat:=match q with|DecCall x _ _ _ _=>if bool_decide(x=strlit "d0")then 1 else if bool_decide(x=strlit "linv")then 1 else
if bool_decide(x=strlit "cf")then 2 else if bool_decide(x=strlit "qz")then 3 else if bool_decide(x=strlit "ri")then 4 else 0|Dec x _ _ _=>if bool_decide(x=strlit "lead")then 1 else if bool_decide(x=strlit "top")then 2 else
if bool_decide(x=strlit "qj")then 3 else if bool_decide(x=strlit "si")then 4 else 0|Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0|panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else
if callhead f args "fq_poly_submul" "tmp" then 3 else 0|Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1|Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0|Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz")then 3 else 0|_=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\
1<=w2n w1/\w2n w1<=w2n w0/\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u/\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[]end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p ->
(forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_&HA&HB&HC&HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0&w1&L0&L1&B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&kk))=true ->
(kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq&Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F)r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(YeJ k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=Yh ->evaluate(a,s)=(None,u) ->
((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F)r:vframed b=true ->code s=Yh ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F)x v:good x v ->((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite Yti by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F)x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as<-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(YdPY asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F)w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I&HA&_).
destruct(HA Cp)as(w1&L1&B1).
destruct(cmp_words _ _ _ _ _ G)as(w0&w1' &L0&L1');rewrite L1 in L1';injection L1' as<-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(YdPX asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F)x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(YdPX asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F)x sh f args q body ls rt val u0:code s=Yh ->vframed(DecCall x sh f args q)=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs&Av&L&Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V&_).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F)x k body ls rt val u0:inG x=true ->code s=Yh ->QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k ->
(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(YdOO s u0 _ body ls rt k val C En eq_refl HA E)as(p& -> &B).
destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exists p;split;[reflexivity|lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F)q u:code en=Yh ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(Yc2 _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qci.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[match goal with Hx:eval _ ?e=Some ?v|- NI _(set_var ?x ?v _)=>refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val= ?sh|- NI ?qq(set_var ?x ?val(set_locals _ _))=>first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]]end|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity]end|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue|- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0|- NI _(dec_clock _)=>first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity]end|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F)b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YKc _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qci.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F)x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p/\w2n p+416<=scratchStart.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
 
Lemma mem_call {F}(s:state 64 F)f args bd ls rt c x p k:code s=Yh ->QJ.entry_call s f args bd ls rt ->
(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+w2n k<=scratchStart ->scratchStart<=w2n c ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room Hc;pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0.
destruct(ProofBatch0084.QbDt.helper_decls)as(_&Dz&Dc).
destruct Cs as[(-> & ->)|(sr& -> & ->)].
- destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(Ydl s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YcNy _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
- destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(Ydl s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YbeM _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x&& (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") &&roomok x k| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") &&roomok x k|_=>false end.
Lemma mem_site {F}(s:state 64 F)f args bd ls rt c dw:code s=Yh ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->w2n dw+384<=scratchStart ->QJ.entry_call s f args bd ls rt ->memok f args=true ->scratchStart<=w2n c ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M Hc;destruct(ProofBatch0084.QbDt.helper_decls)as(_&Dz&Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->Ye0 bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr& -> & ->)];
[destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base&_&Eb&_)
|destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base&_&Eb&_)];cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p&Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx&Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' &Q&Rp);injection Q as<-.
exact(mem_call s f args bd ls rt c x p k C En Cs Lx ltac:(lia)Hc).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as<-.
exact(mem_call s f args bd ls rt c _ dw k C En Cs Ld ltac:(lia)Hc). }
unfold memok in M;repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;apply andb_true_iff in M as(Fz&Rk);apply bool_decide_spec in Fz;first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F)bd ls rt c p:code s=Yh ->NI p s ->fcls p=2%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->scratchStart<=w2n c ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&HB&_)Cp En Hc;destruct(HB Cp)as(w0&w1&L0&L1&B1&B01&B0).
destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(YfeA s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Lemma sub_C {F}(s:state 64 F)bd ls rt c p:code s=Yh ->NI p s ->fcls p=3%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->scratchStart<=w2n c ->Ye0 bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&_&HC&_)Cp En Hc;destruct(HC Cp)as(j&Lj&Bj).
destruct(Ydl s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(YfeA s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Example fq_decl:FLOOKUP Yh(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yi guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
 
End QbG6.
Module QbG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC Q8c QD2 QbFr QcR Qaa QbDz QbFj.
Open Scope N_scope.
 
Definition pR:=strlit "pre_alt_bn128_pairing_check".
Definition handledP(f:funname):bool:=handled5 f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition hardP_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isWB f&&negb(handledP f) |_=>false end.
Definition hc_tableP:=filter(fun it=>negb(handledP(fst it)))YfVw.
Fixpoint hc_growP(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_growP n(bad++map fst(filter(fun it=>negb(YfVv(fst it)bad) &&existsb(fun g=>YfVv g bad)(snd it))hc_tableP))end.
Definition hardP_reachers:=Eval vm_compute in hc_growP 40(filter(fun f=>isWB f&&negb(handledP f))(map fst(functions guestAst))).
Definition hardP_allowed f:=negb(YfVv f hardP_reachers).
Definition bnI:=strlit "bn254_init".
Local Example pm_ok:forallb(YaG hardP_call hardP_allowed)(functions guestAst)=true/\excludes_site hardP_call hardP_allowed(bodyof pR)=true/\
In pR closed5/\YoT pR=true/\
chkA isW1 wreq1 nalts(fun g=>memb g[])statB[] [] [] [] (bodyof bnI)=true/\
forallb(fun f=>isW1 f)(Qci.callees(bodyof bnI))=true/\
forallb(fun p=>match p with panLang.Store de _=>match Yju de with Some _=>false|None=>true end|_=>true end)(Qci.subs(bodyof bnI))=true/\
wreqB(strlit "fq12_inv")=fun args=>match args with[d;_]=>Some[(d,384)] |_=>None end.
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;auto 10|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|reflexivity]]]]]]]. Qed.
Import QbG6.
Local Opaque Yh guestAst evaluate dispatcher.
Section Pairing.
Context {F:Type}(caller:state 64 F)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis C:code caller=Yh.
Hypothesis Entry:QJ.entry_call caller pR args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YKl rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))q u ->okG scratchStart statB u.
End Pairing.
End QbG7.
Module QbG8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoI QAY Qnr QbDs Qnq QBd QwQ QbDt QbDu Qv4 QY2 QBB Qq6 QQ QoJ QCA QDM QiF Q4z QayB Q5A Qax QxP QgC.
Open Scope N_scope.
Import QbFb QbFc QFp QbFV Q5B QbFd QbFe Qacp QbFk QbFj QbFN QbE0 Qd0 QbFl QbFf QbFg QvF QGk QbFO QAg QaSE QAz Qan QbFQ QD2 QbFq QbFr QbFs QbFt QbFp Q8c QbG2 QbG5 QbG7 QbB4 QbB6 Qci.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem YfeF {F}(caller:state 64 F)args ls rt ev c:code caller=Yh ->QJ.entry_call caller pR args(bodyof pR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof pR)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
(forall q u,reached(bodyof pR)en q u ->YfGU u) ->Yod c caller(bodyof pR)ls.
Proof.
intros C Entry Ev Fr Below en HAall Warm res last Run Flow.
destruct QbG7.pm_ok as(Cl&X&_&Port&_&_&_&Wfq).
pose proof(proj1(forallb_forall _ _)(proj1 pair_check)pR(or_introl eq_refl))as Root;cbv beta in Root.
assert(Ce:code en=Yh)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof pR)en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[]en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
destruct QbFt.serial_ok as(_&_&S64&S32&U256).
refine(YeSn isWB(bodyof pR)en c Ce(checked_callee _ _ _ _ _ _ C Entry)
(YeSr _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yju de)as[k|]eqn:K end.
*exact(YeSt caller s pR args(bodyof pR)ls rt _ _ k dst v ev c C Port Entry Ev(YjX _ _ _ _ _ _ _ A)Fr Out K D V).
*pose proof(sep_actA_store c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs Yfe2 b0 e0 _ _ s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply YYd;exact Under|apply YeN7;lia].
+intros dst D E.
pose proof(sep_actA_byte c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs Yfe2 b0 e0 _ _ s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeQV dst);lia|exact(YeN8 c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YP _ _ Ce _ _(YjX _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root
HG Ro Rs Yfe2 b0 e0 p s f args' A Here Wf)as(ie&rs&Ii&Wq&Rg&Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(handledP f)eqn:Hp.
2:{ exfalso;pose proof(YaU hardP_call hardP_allowed Cl _ _ _ _ Ce X(YjX _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[hardP_call]in M;rewrite Wf,Hp in M;discriminate M. }
unfold handledP in Hp;apply orb_true_iff in Hp as[Hp|Bf];[apply orb_true_iff in Hp as[H5|Bb]|].
2:{ apply bool_decide_spec in Bb;subst f.
pose proof(Qci.entry_body s _ args' bd ls' rt' Cs En)as Eb.
assert(Eb':bd=bodyof bnI)by(rewrite Eb;reflexivity);clear Eb;subst bd.
intros rr t Eval _.
pose proof(YfGv(set_locals ls'(dec_clock s)) (Warm _ _(YjX _ _ _ _ _ _ _ A)))as G.
change(evaluate(bodyof bnI,set_locals ls'(dec_clock s))=(Some(panSem.Return(ValWord(n2w 0))),empty_locals(set_locals ls'(dec_clock s))))in G.
rewrite G in Eval;injection Eval as<- <-;reflexivity. }
all:assert(Whole:Ye0 bd(set_locals ls'(dec_clock s))c ->Yod c s bd ls')by(intros Writes rr t Eval _;exact(Yg3 bd(set_locals ls'(dec_clock s))c Cs Writes(bd,set_locals ls'(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)rr t Eval)).
all:apply Whole.
2:{ apply bool_decide_spec in Bf;subst f;rewrite Wfq in Wq.
destruct args' as[|d[|a[|x r]]];cbn in Wq;try discriminate Wq;injection Wq as<-.
destruct(Ydl s _ _ bd ls' rt' _ _ _ 0%nat(strlit "d")d Cs En ltac:(vm_compute;reflexivity)eq_refl eq_refl)as(dw&_&Ed&_).
refine(YfeE c s _ bd ls' rt' d dw Cs En eq_refl Ed(Rg _ 384 dw(or_introl eq_refl)(Same _ _ Ed))_).
intros y sh a2 tl u R1;apply HAall with(y:=y)(sh:=sh)(args':=a2)(tl:=tl).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(YjX _ _ _ _ _ _ _ A)(call_child p s _ _ _ _ _ Here En))R1).
}
destruct(YfVt f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YCs caller pR args(bodyof pR)ls rt ev C Port Entry Ev _ _(YjX _ _ _ _ _ _ _ A))as Evs.
exact(YfVu s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeT2 s f args' bd ls' rt' Cs Hh En c).
+rewrite(wreqB_handled f _ H5 Ez)in Wq.
set(a2:=map(csub ie)args')in*;clearbody a2.
pose proof H5 as Hf';unfold handled5,YfW1 in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(Yfcs s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(Yfcp s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfVz a2 rs Wq)as(d&v& -> & ->).
destruct(Ydl s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.QbDt.helper_decls)eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold YfdW in S64;apply andb_true_iff in S64 as(Rt&Xs).
exact(YfdX(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw(Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfW0 a2 rs Wq)as(d&v& -> & ->).
destruct(Ydl s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.QbDt.sb32_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold YfdW in S32;apply andb_true_iff in S32 as(Rt&Xs).
exact(YfdX(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw(Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(YfdT s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(Yfd0 a2 rs Wq)as(a0&d& -> & ->).
destruct(Ydl s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 QbFj.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold YfdW in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(YfdX(set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Rg d 32 w(or_introl eq_refl)Ew)).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbG8.
Module QbG9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiF Qun QBB QD2 QE7 LinDom Qhv QE6 Qd0.
Local Opaque Yh guestAst evaluate.
Import LinRel QbFb.
Section SeparatedLinearRooms.
Variable cell:word 64.
 
Definition Y6v(H:N)(p:word 64)(n:Z):Prop:=
(Z.of_N(w2n p)+n<=Z.of_N H/\
(Z.of_N(w2n p)+n<=Z.of_N(w2n cell) \/Z.of_N(w2n cell)+8<=Z.of_N(w2n p)))%Z.
Lemma YfeG H p n:Y6v H p(Z.of_N n) <->YkL cell H p n.
Proof. unfold Y6v,YkL;lia. Qed.
Definition sepRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->exists v,leval s L=Some v/\Y6v H px v.
Lemma YfeH {F} H env rm(s:state 64 F)x L px:sepH cell H env s ->sepRm H rm s ->In L(YeRo env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->exists v,leval s L=Some v/\Y6v H px v.
Proof.
intros O Om I Lx;unfold YeRo in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- &I);apply filter_In in I as(I&B);apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite YeRT;split;[reflexivity|];apply YfeG;exact(O x c px I Lx).
- exact(Om x c px I Lx).
Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Lemma pokR_apart {F} H(s:state 64 F)de n d:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y0p R s ->pokR env rm ie R de n=true ->(0<=n)%Z ->eval s de=Some(ValWord d) ->Y6v H d n.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx&I&En).
destruct(YeRq s de x o d Pd E)as(px&ov&Lx' &Eo& ->).
destruct(YfeH H env rm s x Lx px O Om I Lx')as(vx&Ex&Bx).
destruct(YeRe ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
pose proof(YeRS ie R s _ _ Ii Rk En(YeRJ s _ _ _ _(YX4 s _ _ _ _ Ub Ex)(YeRT s n)))as W.
destruct(YeRr px ov H vx b n Hd(proj1 Bx)(proj2 Bo)ltac:(lia)Np)as(Ad&_);unfold Y6v in*;rewrite Ad;lia.
Qed.
Lemma YfeI {F} H(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y0p R s ->eval s e=Some val ->sepRm H(drm env rm ie R y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0&I0&I);destruct(negb(memv y L0) &&ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as<- <-;apply andb_true_iff in C as(M0&En);apply negb_true_iff in M0.
rewrite YnN in Lx;injection Lx as ->.
destruct(YeRq s e x0 o px Pd E)as(p0&ov&Lx0&Eo&Qd).
destruct(YfeH H env rm s x0 L0 p0 O Om I0 Lx0)as(vx&Ex&Bx).
destruct(YeRe ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
pose proof(YeRS ie R s _ _ Ii Rk En(YX4 s _ _ _ _ Ub Ex))as W.
destruct(YeRr p0 ov H vx b 0 Hd(proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad&_).
exists(vx-b)%Z;split;[|unfold Y6v in*;rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false)by exact(YeRi y L0 Uo M0 My).
rewrite(YeRm s y _ _ Ml);exact(YX4 s _ _ _ _ Ex Ub).
Qed.
End Rooms.
Definition YfeJ(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->exists pv,pval(snd jp)vs=Some pv/\Y6v H p pv.
Lemma YfeK {F} H env rm ie R(s:state 64 F)args vs jp:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y0p R s ->extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->YfeJ H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx&I&C);apply andb_true_iff in C as(E1&E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v&Nv&Ev);rewrite Np in Nv;injection Nv as<-.
destruct(YeRq s e x o p Pd Ev)as(px&ov&Lx' &Eo& ->).
destruct(YfeH H env rm s x Lx px O Om I Lx')as(vx&Ex&Bx).
destruct(YeRe ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
destruct(YeRv ie R args s vs true _ U Ii Rk Av Ps)as(pv&u&Pv&Eu&Bu).
pose proof(YeRS ie R s _ _ Ii Rk E1(YX4 s _ _ _ _ Ub Ex))as W1.
pose proof(YeRS ie R s _ _ Ii Rk E2(YX4 s _ _ _ _(YeRJ s _ _ _ _ Ub Eu)Ex))as W2.
destruct(YeRr px ov H vx b 0 Hd(proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad&_).
exists pv;split;[exact Pv|unfold Y6v in*;rewrite Ad;lia].
Qed.
End SeparatedLinearRooms.
End QbG9.
Module QbGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiF Qun QBB QD2 QE7 LinDom LinRel Qab QaC QEZ Qa0 QsN Qd0.
Local Opaque Yh guestAst evaluate.
Import QEp QbFb QbFc QbFq QbG9.
Section SeparatedR.
Variable cell:word 64.
Definition sepR {F} H(lr:lrE)(s:state 64 F):=sepRm cell H(fst lr)s/\Y0p(snd lr)s.
Lemma sepR_keep {F} H lr pr(s u:state 64 F):sepR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepR H(ckR pr lr)u.
Proof.
intros(Om&Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I&P);apply andb_true_iff in P as(Px&PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v&Ev&B);exists v;split;[rewrite(YeRn s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I&P);destruct(Rk L I)as(v&Ev&B);exists v;split;[rewrite(YeRn s u pr L P K);exact Ev|exact B].
Qed.
Lemma sepR_same {F} H lr(s u:state 64 F):locals u=locals s ->sepR H lr s ->sepR H lr u.
Proof.
intros Q(Om&Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v&Ev&B);exists v;split;[rewrite(YeRk s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v&Ev&B);exists v;split;[rewrite(YeRk s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma sepR_nil {F} H(s:state 64 F):sepR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma sep_gaddR_ok {F} H ie lr(s:state 64 F)pos g w:iok ie s ->sepR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->sepR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om&Rk)G P;split;[exact Om|exact(YeS1 _ _ s(YeRf ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Lemma sepRm_app {F} H A B(s:state 64 F):sepRm cell H A s ->sepRm cell H B s ->sepRm cell H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma sep_decR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR H lr s ->eval s e=Some val ->sepR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om&Rk)E;pose proof(sepR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>YgA s y val k(Yr2 y k K)))as(Om' &Rk').
split;[exact(sepRm_app H _ _ _(YfeI cell env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(YeS1 _ _ _(YeRt ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
Lemma sep_postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->sepR H lr s ->evaluate(p,s)=(None,t) ->sepR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k)by(intros k K;exact(YeJ k(p,s)K None t E(or_introl eq_refl))).
pose proof(sepR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT[]e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok[]e ie s w Ii(YsK s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om&Rk);destruct Df as(Om' &Rk');split;[exact Om'|].
apply YeS1;[|exact Rk'].
pose proof(YeRf ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I&Pk);destruct(Gr L I)as(v&Ev&B);exists v;split;[rewrite(YeRn s t _ L Pk Kp);exact Ev|exact B].
Qed.
Section ProvR2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma sep_prelokS_sound {F} H env ix ie R(s:state 64 F)args vs jp:H<dimword 64 ->sepH cell H env s ->okIx ix s ->iok ie s ->Y0p R s ->sepG cell H stat s ->extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->YfeJ cell H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v&Nv&Ev);rewrite Np in Nv;injection Nv as<-.
pose proof(Yfce cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(YeRC ie s e _ Ii Ev))as B.
destruct(YeRv ie R args s vs true _ U Ii Rk Av Ps)as(pv&t&Pv&Et&Bt).
destruct(YeRO ie s U c Ii Mx)as(t' &Et' &Bc);rewrite Et in Et';injection Et' as<-.
exists pv;split;[exact Pv|unfold Y6v,YkL in*;lia].
Qed.
Lemma sep_cokR_req {F} H env lr ix ie(s:state 64 F)f args vs:H<dimword 64 ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->YfeJ cell H jp vs) /\(forall P,In P(prr f) ->YeRw P vs).
Proof.
intros Hd O(Om&Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C&Cr);apply andb_true_iff in C as(_&Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+exact(YfeK cell H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+exact(sep_prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(YeRy ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yh ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yh ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkR_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(sep_decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply YgA;exact(Yr2 x k K).
+exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+exact(YEG se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfcY cell H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(sep_postR_ok H ie lr p s u Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(postS_sound ie p s u Ii H0).
+exact(sok_SP se s u So(YFc(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeRB ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(YsK s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeRB ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YsK s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydjg(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfcY cell H env _ s _ O);intros k K;reflexivity.
+exact(sepR_same H _ s(dec_clock s)eq_refl(sep_gaddR_ok H J _ s true g w(Mono s Ii)(sepR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+exact(YdjE g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YsK s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydjg(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:Y71 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkR];rewrite(Ydjh _ 7 J Cl),!YdPF,ckR_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(YfcY cell H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|apply(sepR_keep H lr _ s u OR);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|refine(Ydje _ _ u Cl(Ydjl[](p,dec_clock s)(refT[]g J)r u eq_refl _(YsK _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YsK s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YFc(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfcY cell H env _ s _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(sepR_keep H lr _ s _ OR);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(Y3q key ie s _ Ii);intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Y8K se s _ key So);intros x N;rewrite YgA by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YfcY cell H env _ s _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeRA ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(Yfcd cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YnN;intro Q;injection Q as<-;unfold YkL in*;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>Yr2 key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply sepRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YeRe ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(Yfcd cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite YnN;intro Q;injection Q as<-.
exists l0;split;[rewrite(YeRk s _ La(fun k I=>Kk k(fun Q=>YeRl key La k M I(eq_sym Q))));exact El|unfold Y6v,YkL in*;lia].
*apply YeS1;[|exact Rk'].
refine(YeS0 ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply YnN|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(Ydjb key(lo,hi)ie _ w Ii' Bw).
*apply(Y3q key ie s _ Ii);intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YEG se _ key sh val So' Hs)end.
Qed.
Theorem sep_chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(sep_chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma sep_storeR_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Yju de=None ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->YkL cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om&Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydj9 se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yfce cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfdL cell isW(fun _ _=>None)alts inS stat[]H env ie s de(8*n)dst Hd O Og Ii(YsK s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y6v,YkL in*;lia.
Qed.
Lemma sep_byteR_site {F} H se env lr ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->YkL cell H dst 1.
Proof.
intros Hd A O(Om&Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yfce cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfdL cell isW(fun _ _=>None)alts inS stat[]H env ie s de 1 dst Hd O Og Ii(YsK s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y6v,YkL in*;lia.
Qed.
Lemma entry_sepR {F} H(s:state 64 F)f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yh ->entry_call s f args bd ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->YkL cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
(forall jp,In jp(prel f) ->YfeJ cell H jp vs) ->(forall P,In P(prr f) ->YeRw P vs) ->chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true/\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\sepR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:sepR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YO8 _ _ Rel)).
set(x0:=set_locals(FEMPTY|++ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply YdjP;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- &I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc&_);apply andb_true_iff in Fc as(Fp&Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] &Eq&I);injection Eq as<- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj&Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv&Pv&B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YeS4 x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P& <- &I).
destruct(Pq _ I)as(pv&Pv&B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YeS4 x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP Yh f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_&Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YO8 _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YdjP;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YdjS _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(YdjQ ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YdjR _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YO8 _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YO8 _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YdjS _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
End ProvR2.
Section GlobalR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv)(lrs:lrE).
Hypothesis C:code start=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rl:sepR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yh ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F)f args vs body ls rt val u,code s=Yh ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem sep_actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true/\sepH cell H env u/\sepR H lr u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs[] []q u Root Ro Rl(okIx_nil _)(YeR6 _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(YdjT rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(YdjT rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs&Av&_).
pose proof(HGall p s(YjX isW rb start _ _ _ _ A))as Og.
destruct(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr&Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok&_);apply andb_true_iff in Cok as(Cok&_).
apply andb_true_iff in Cok as(Si&Ex);apply existsb_exists in Ex as(al&Ial&Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms&Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->YkL cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yfce cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s _ r a Hd Op Oix Og P(YeRC ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v&_&Ev).
destruct(YeS2 ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w& -> &Bw);exists w;split;[exact Ev|lia]. }
pose proof(YP _ _ C _ _(YjX isW rb start _ _ _ _ A))as Cs.
destruct(entry_sepR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab&Ob&Sb&Ib&Rb).
refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yh)Hd HS _ _ HRall HRRall _ _ _[]_ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YjX _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YjX _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actR_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yju de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->YkL cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(YjX isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actR_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->YkL cell H dst 1.
Proof.
intros A D;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(YjX isW rb start _ _ _ _ A))D).
Qed.
 
Theorem sep_actR_wcall b0 e0 q(s:state 64 F)f args vs:act isW rb start b0 e0 q s ->YN q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->YfeJ cell H jp vs) /\(forall P,In P(prr f) ->YeRw P vs).
Proof.
intros A Here Av;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(YjX isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.
End GlobalR.
End SeparatedR.
End QbGA.
Module QbGB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP Qag QCQ Qq6 QgC.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBu QbG9 QbFb QbGA.
Definition YfeL:renv:=[(strlit "pre_hdr_buf",96)].
Example modexp_check:chkR isWR ralts(fun g=>memb g rS)YfeL retsR prelR prrR rrelR[] [] ([],[]) [] [] (bodyof mR)=true/\
forallb(fcheckR isWR ralts(fun g=>memb g rS)YfeL retsR prelR prrR rrelR)rS=true/\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfeM f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)YfeL retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 modexp_check))as A;rewrite forallb_forall in A;exact(A f(Yru f _ M)). Qed.
Section Apart7.
Variable cell:word 64.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Start:sepG cell H YfeL start.
Lemma YfeN q(u:state 64 F):reached(bodyof mR)start q u ->sepG cell H YfeL u.
Proof.
intros R g n p I L;assert(J:In(g,n)statT)by(destruct I as[<-|[]];right;right;left;reflexivity).
pose proof(proj2(proj2 modexp_check))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(Yal _ _(YGJ _ _ J)_ _ _ _ C(K _ J)R))in L.
exact(Start g n p I L).
Qed.
Lemma YfeO:sepH cell H[]start.
Proof. intros x c p[]. Qed.
Theorem YfeP b0 e0 q(s:state 64 F)f args vs:act isWR(bodyof mR)start b0 e0 q s ->YN q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prelR f) ->YfeJ cell H jp vs) /\(forall P,In P(prrR f) ->YeRw P vs).
Proof.
exact(sep_actR_wcall cell isWR ralts _ YfeL retsR prelR prrR rrelR H(bodyof mR)start[] [] ([],[])C Hd HS HAall(proj1 modexp_check)YfeN YfeO(sepR_nil cell H start)(sok7 start)YfeM(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite YeSe in Q by reflexivity);rewrite YeSd in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z|None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in*.
 
Theorem YfeQ b0 e0 q(s:state 64 F)args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->YN q(strlit "bn_divmnu")args ->extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->exists m n,vm=ValWord m/\vn=ValWord n/\w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\
(forall p,vq=ValWord p ->YkL cell H p(8*w2n m)) /\(forall p,vr=ValWord p ->YkL cell H p(8*w2n n)) /\
(forall p,vun=ValWord p ->YkL cell H p(8*w2n m+8)) /\(forall p,vvn=ValWord p ->YkL cell H p(8*w2n n)).
Proof.
intros A Here Av;destruct(YfeP b0 e0 q s _ args _ A Here Av)as(Pr&Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv&Pv&B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1&Pv1&B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2&Pv2&B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Y6v,YkL in*;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Y6v,YkL in*;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Y6v,YkL in*;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Y6v,YkL in*;lia.
Qed.
End Apart7.
End QbGB.
Module QbGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiF Qun QBB QD2 QE7 LinDom LinRel QEp Qab QaC QEZ Qa0 QsN Qd0 QaO QGJ Qyo QEW.
Local Opaque Yh guestAst evaluate.
Import QKA QbFb QbFc QbFq QbG9 QbGA.
 
Section SeparatedL.
Variable cell:word 64.
Lemma sep_asgR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->eval s e=Some val ->sepR cell H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(sep_decR_ok cell H env ie lr s y e val Hd O Ii OR E)].
pose proof(YeS7 y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(sepR_keep cell H lr(neqv y)s _ OR(fun k K=>YgA s y val k(Yr2 y k K)))].
destruct(YdIe s _ _ _ E)as(w&c' &Ew&Ec& ->);cbn[eval]in Ew,Ec;injection Ec as<-.
destruct OR as(Om&Rk).
pose proof(YeRS ie(snd lr)s _ _ Ii Rk En(YX4 s _ _ _ _(YeRT s _)(YeRU s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] &Eq&I);injection Eq as<- <-;apply filter_In in I as(I&Nx);cbn[fst snd]in*.
apply negb_true_iff in Nx;assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite YgA in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v&Ev&B);exists v;split;[exact(YeS8 s y w c L0 v Ew ltac:(lia)Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0& <- &I);destruct(Rk L0 I)as(v&Ev&B).
exists v;split;[exact(YeS8 s y w c L0 v Ew ltac:(lia)Ev)|exact B].
Qed.
Lemma sep_postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->evaluate(p,s)=(None,t) ->sepR cell H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(sep_postR_ok cell H ie lr _ s t Ii OR E).
destruct v;[|exact(sep_postR_ok cell H ie lr _ s t Ii OR E)].
destruct(YHm _ _ _ _ E)as(val&Ev& ->);exact(sep_asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
 
Lemma YfeR {F} H j b lr(s u:state 64 F)wj wj':sepR cell H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->sepR cell H(cdkeep j b lr)u.
Proof.
intros(Om&Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b||bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P];
[exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(YeS6 s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&P);repeat rewrite andb_true_iff in P;destruct P as((Px&PL) &Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v&Ev&B);destruct(T L v PL Pc Ev)as(v' &Ev' &B');exists v';split;[exact Ev'|unfold Y6v in*;lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&P);apply andb_true_iff in P as(PL&Pc).
destruct(Rk L I)as(v&Ev&B);destruct(T L v PL Pc Ev)as(v' &Ev' &B');exists v';split;[exact Ev'|lia].
Qed.
Lemma sep_lkeepW_same {F} H g b lr(s:state 64 F):sepR cell H lr s ->sepR cell H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(sepR_keep cell H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(YfeR H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
Qed.
Section ProvL2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yh.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->scratchStart<=H/\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yh ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yh ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkL_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR cell H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(sep_decR_ok cell H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply YgA;exact(Yr2 x k K).
+exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+exact(YEG se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfcY cell H env _ s u O);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(sep_postL_ok H env ie lr p s u Hd O Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,s)K None u H0(or_introl eq_refl)).
+exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+exact(sok_SP se s u So(YFc(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeRB ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(YsK s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeRB ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YsK s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydjg(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfcY cell H env _ s _ O);intros k K;reflexivity.
+exact(sepR_same cell H _ s(dec_clock s)eq_refl(sep_gaddR_ok cell H J _ s true g w(Mono s Ii)(sep_lkeepW_same H g p lr s OR)H0 Pw)).
+exact(YdjE g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YsK s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydjg(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:Y71 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkL];rewrite(Ydjh _ 7 J Cl),!YdPF,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(YfcY cell H env _ s u O);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp;
[destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj&wj' &Lj&Lj' &Le);exact(YfeR H j p lr s u wj wj' OR(fun k K=>YeJ k(p,dec_clock s)K r u Ev NE)Lj Lj' Le)
|apply(sepR_keep cell H lr _ s u OR);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)]
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeJ k(p,dec_clock s)K r u Ev NE)
|refine(Ydje _ _ u Cl(Ydjl[](p,dec_clock s)(refT[]g J)r u eq_refl _(YsK _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YsK s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YFc(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(YfcY cell H env _ s _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(sepR_keep cell H lr _ s _ OR);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+apply(Y3q key ie s _ Ii);intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Y8K se s _ key So);intros x N;rewrite YgA by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YfcY cell H env _ s _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeRA ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(Yfcd cell s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YnN;intro Q;injection Q as<-;unfold YkL in*;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep cell H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>Yr2 key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply(sepRm_app cell);[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YeRe ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(Yfcd cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite YnN;intro Q;injection Q as<-.
exists l0;split;[rewrite(YeRk s _ La(fun k I=>Kk k(fun Q=>YeRl key La k M I(eq_sym Q))));exact El|unfold Y6v,YkL in*;lia].
*apply YeS1;[|exact Rk'].
refine(YeS0 ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply YnN|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(Ydjb key(lo,hi)ie _ w Ii' Bw).
*apply(Y3q key ie s _ Ii);intros k Nk;rewrite YgA by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YEG se _ key sh val So' Hs)end.
Qed.
Theorem sep_chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR cell H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR cell H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(sep_chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma sep_storeL_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Yju de=None ->sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->YkL cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om&Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydjm se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yfce cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfdL cell isW(fun _ _=>None)alts inS stat[]H env ie s de(8*n)dst Hd O Og Ii(YsK s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y6v,YkL in*;lia.
Qed.
End ProvL2.
End SeparatedL.
End QbGC.
Module QbGD.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qci QiF Qbt QJ Qac QbX SiteTracker Qm8 SiteEm QN QT.
Open Scope N_scope.
Import QKu QbFb QFp.
Local Opaque Yh evaluate.
Definition YfeS {F}(en:state 64 F)(a:word 64)(H:N):Prop:=forall de dv s dst v,lreach YXz en(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->YkL a H dst(8*LENGTH(flatten v)).
Theorem YfeT {F}(en t:state 64 F)a r H:code en=Yh ->H<dimword 64 ->YfeS en a H ->evaluate(YXz,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Hd Bound Run.
destruct ProofBatch0072.QKu.bn_division_sites_checked as(Root&NoBytes&Checked).
destruct dvC_ok as(_&Closed&Stores).
assert(Scope:forall p(s:state 64 F),reached YXz en p s ->lreach YXz en p s \/exists g,In g dvC/\In p(subs(bodyof g))).
{ intros p s R;exact(Ydjx YXz en dvC Code(fun f I=>Yru f dvC(proj1(forallb_forall _ _)Root f I))
(fun g f Ig I=>Yru f dvC(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:Ye0 YXz en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g&G&I)].
+destruct(Bound _ _ _ _ _ L D V)as(Fit& [Low|High]);[apply YYd;exact Low|apply YeN7;lia].
+exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g&G&I)].
+pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(Yg3 YXz en a Code Layout(YXz,en)
(reached_root _ _)Checked r t Run).
Qed.
End QbGD.
Module QbGE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QE6 QiF QoW Qag QCQ.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiF Qun QBB QD2 QE7 LinDom LinRel QEp Qab QaC QEZ Qa0 QsN Qd0 QaO QGJ Qyo QEW.
Import QKA Qci QKu QKQ QJ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbBL QbG9 QbGA QbGC QbFb QbGD.
Theorem YfeU {F}(a:word 64)(en:state 64 F)(H:N)q r m n un vn:code en=Yh ->H<dimword 64 ->FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->YkL a H p(8*w2n m)) ->(forall p,r=ValWord p ->YkL a H p(8*w2n n)) ->
(forall p,un=ValWord p ->YkL a H p(8*w2n m+8)) ->(forall p,vn=ValWord p ->YkL a H p(8*w2n n)) ->YfeS en a H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck&Na&No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach YXz en(DecCall y sh(strlit "alloc")args tl)s0 ->scratchStart<=H/\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n a+8<=w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold YeSG in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach YXz en p s0 ->sepG a H[]s0)by(intros p s0 _ g c p0[]).
assert(OR:sepR a H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-.
+rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);unfold YkL in*;unfold Y6v;exists(8*Z.of_N(w2n m))%Z;split;[exact(YeRK en 8(lx vm)_(YeRU en vm m Lm))|lia].
+rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);unfold YkL in*;unfold Y6v;exists(8*Z.of_N(w2n n))%Z;split;[exact(YeRK en 8(lx vn')_(YeRU en vn' n Ln))|lia].
+rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);unfold YkL in*;unfold Y6v;exists(8+8*Z.of_N(w2n m))%Z;split;
[exact(YeRJ en(lconst 8)(lscale 8(lx vm))_ _(YeRT en 8)(YeRK en 8(lx vm)_(YeRU en vm m Lm)))|lia].
+rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);unfold YkL in*;unfold Y6v;exists(8*Z.of_N(w2n n))%Z;split;[exact(YeRK en 8(lx vn')_(YeRU en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(YX4 en(lx vn')(lx vm)_ _(YeRU en vn' n Ln)(YeRU en vm m Lm))|lia].
+exists(1-Z.of_N(w2n n))%Z;split;[exact(YX4 en(lconst 1)(lx vn')_ _(YeRT en 1)(YeRU en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(sep_chkL_sound a(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H YXz en C Hd HA HG(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I))
[] []dv_lr[]dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)as(se&env&lr&ix&ie&A&O&ORs&Oi&Is&So).
assert(K:Yju de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[YeSH]in X;destruct(Yju de);[discriminate X|reflexivity]. }
exact(sep_storeL_site a(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
Theorem YfeV {F} a(s:state 64 F)args body ls rt q r u m v n un vn(H:N):code s=Yh ->H<dimword 64 ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->YkL a H p(8*w2n m)) ->(forall p,r=ValWord p ->YkL a H p(8*w2n n)) ->
(forall p,un=ValWord p ->YkL a H p(8*w2n m+8)) ->(forall p,vn=ValWord p ->YkL a H p(8*w2n n)) ->forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs&Args&Look&_)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as<-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s))in Run.
assert(Ce:code en=Yh)by exact Code.
assert(Bd:YfeS en a H).
{ apply(YfeU a en H q r m n un vn Ce Ha);try reflexivity;assumption. }
exact(YfeT en t a res H Ce Ha Bd Run).
Qed.
End QbGE.
Module QbGF.
Import QMi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QBu QFq QgC Qv4 QiF QEp LinRel QCA QGk QG9 QHK Qnq QvF Qap QDM QdT Qfb QqK QIv QwQ QBd QJ Qao Qaf QN QT QG QQ Qm8 SiteEm QoJ QU Qq6.
Open Scope N_scope.
Local Opaque evaluate.
Import QxV QbG9 QbFb QbGA QbGB Q5B Qacp QbFs QbGE.
Local Opaque Yh.
Local Lemma YfeW {F} (a:word 64)(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YfeJ a scratchStart(i,(0%Z,[(j,1%Z)]))vs ->YkL a scratchStart dst(w2n len).
Proof.
intros Map D L EvalD EvalL Room.
pose proof(ProofBatch0073.QxV.evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(ProofBatch0073.QxV.evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeSe vs j 1%Z[]len AtL),YeSd in PV.
cbn[option_map]in PV;injection PV as<-.
change(Y6v a scratchStart dst(0+(1*Z.of_N(w2n len)+0))%Z)in Fit.
apply YfeG;rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma YfeX {F}(s:state 64 F)args vs body ls rt a:code s=Yh ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YfeJ a scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->Yod a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QxV.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QxV.memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydl s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0073.QxV.memcpy_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydl s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter ProofBatch0073.QxV.memcpy_decl eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(YfeW a s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold YkL in Fits.
apply(YFv s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YdOI(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof ProofBatch0073.QxV.YpM;lia)ltac:(pose proof ProofBatch0073.QxV.YpM;lia)ltac:(lia)).
Qed.
Local Lemma YfeY {F}(s:state 64 F)args vs body ls rt a:code s=Yh ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YfeJ a scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->Yod a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QxV.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QxV.memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydl s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0073.QxV.memzero_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydl s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter ProofBatch0073.QxV.memzero_decl eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(YfeW a s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold YkL in Fits.
apply(YFv s _ _ _ ls rt a Code Enter).
refine(YdBy(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof ProofBatch0073.QxV.YpM;lia.
- pose proof ProofBatch0073.QxV.YpM;lia.
- lia.
Qed.
Local Lemma YfeZ {F}(s:state 64 F)args vs body ls rt a:code s=Yh ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YfeJ a scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->Yod a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QxV.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QxV.buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Ydl s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter ProofBatch0073.QxV.buffer_decl eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Ydl s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter ProofBatch0073.QxV.buffer_decl eq_refl eq_refl)as(n&_&EvalL&Size).
apply(YFv s _ _ _ ls rt a Code Enter).
exact(YfdS s _ _ ls rt a Code Enter size out dst n eq_refl eq_refl EvalL EvalD(YfeW a s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)).
Qed.
Import QayB QbDs Qbt QFp Q4z Qnr.
Theorem Yfea {F}(caller:state 64 F)args ls rt ev c:code caller=Yh ->QJ.entry_call caller mR args(bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof mR)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->sepG c scratchStart YfeL en ->Yod c caller(bodyof mR)ls.
Proof.
intros C Entry Ev Fr Below en HAall Statics res last RunAll Flow.
pose proof ProofBatch0073.QxV.modular_portable as Port.
pose proof ProofBatch0073.QxV.YpM as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(Ce:code en=Yh)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
refine(YeSn isWR(bodyof mR)en c Ce(checked_callee _ _ _ _ _ _ C Entry)
(YeSr _ _ _ _ _ _ C Port Entry)_ _ res last RunAll _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yju de)as[k|]eqn:K end.
*exact(YeSt caller s mR args(bodyof mR)ls rt _ _ k dst v ev c C Port Entry Ev(YjX _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actR_store c isWR ralts _ YfeL retsR prelR prrR rrelR scratchStart(bodyof mR)en[] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check)
(YfeN c scratchStart en Ce Statics)(YfeO c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)YfeM(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 _ _ s dst v A K D V)as(Fit& [Under|Over]);
[apply YYd;exact Under|apply YeN7;lia].
+intros dst D E;destruct(sep_actR_byte c isWR ralts _ YfeL retsR prelR prrR rrelR scratchStart(bodyof mR)en[] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check)
(YfeN c scratchStart en Ce Statics)(YfeO c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)YfeM(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 _ _ s dst A D)as(_& [Under|Over]);
[subst c;pose proof(YeQV dst);lia|exact(YeN8 c dst Over E)].
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ en C _ _ AtSite)as Cs.
pose proof(YTc isWR(QgC.bodyof mR)en rS
ProofBatch0073.QxV.modular_helpers b be p s f actual C ProofBatch0073.QxV.modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YfeP c scratchStart en Ce Hd(N.le_refl _)HAall Statics
b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold ProofBatch0073.QxV.modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeT3 s out f actual bd als art r Cs Heap Enter Run c).
+apply Yru in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YCs caller mR args _ ls rt ev C Port Entry Ev
_ _ AtSite)as Current.
apply(YFv s _ _ _ als art c Cs Enter).
exact(YfVu s actual bd als art ev c Cs Current Enter Fr Out).
*exact(YfeZ s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*exact(YfeX s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*exact(YfeY s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*pose proof(ProofBatch0073.QxV.entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ ProofBatch0073.QxV.division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YfeQ c scratchStart en Ce Hd(N.le_refl _)HAall Statics
b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
intros rr t Run _;exact(YfeV c s actual bd als art q r u mw v nw un vn scratchStart Cs Hd Enter Operands
Order Pos Limit Q R Un Vn rr t Run).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGF.
Module QbGG.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QGs QUe Qac Qqj Q8D Qaww QeB.
Open Scope N_scope.
Import QayW Qq6 Qaf Qcf Qah QF0 Qawv Qzp QjF Qbp QY.
Definition header_key:=strlit "pre_hdr_buf".
Local Example header_kept:keeps_key header_key(sallow header_key)YEj=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Theorem Yfeb {F}(s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(Yi guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\Yo t hp/\
w2n hdr+96<=w2n hp<=w2n Yz.
Proof.
intros M A Run;destruct YeL3 as(Checked&Good).
destruct(YeL0 _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u&last&Path&At&_&Tail).
destruct(YjU _ _ _ _ _ Path _ _ Tail)as(z&Same&Exit);rewrite Run in Same;injection Same as<-.
destruct(YfJ _ _ _ _ _ Path)as(c&Prefix&SameGlobals).
destruct(YafX Yy6 YIE _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)as(key&fp&sp& (H&_) &Base&Limit&_&_&_&Al&_).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YaD(Yls Yef 32)_ u last ret eq_refl Tail)as(b&Key&Rest).
destruct(Ysx u b Yef 32 key C H Limit eq_refl Key)as(Grow&High&_&G).
set(next:=Yab key(n2w 32))in*.
destruct(YaD(Yls(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y&Header&End).
assert(P:Yo b next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ysx b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' &High' &_&G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists next,(Yab next(n2w 96));split;[|split].
- change(FLOOKUP(globals(Yl t))header_key=Some(ValWord next));rewrite Exit;change(FLOOKUP(globals y)header_key=Some(ValWord next));unfold header_key;rewrite G',FLOOKUP_UPDATE;reflexivity.
- change(Yo(Yl t)(Yab next(n2w 96)));rewrite Exit;change(Yo y(Yab next(n2w 96)));unfold Yo;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- lia.
Qed.
Lemma Yfec {F}(s t:state 64 F):mapped s ->Y8 s ->evaluate(YQK,s)=(None,t) ->exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\Yo t hp/\w2n hdr+96<=w2n hp<=w2n Yz.
Proof.
intros M A Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Ev&_& ->).
assert(Fn:FLOOKUP Yh(strlit "evm_init")=Some([],(Yi guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Yfeb(set_locals ls(dec_clock s))z v M A Ev).
Qed.
Theorem Yfed {F}(s t u:state 64 F)p:mapped s ->Y8 s ->evaluate(YQK,s)=(None,t) ->reached YEj t p u ->YeYR p=true ->exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaJ(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(Yfec s t M A Run)as(key&hp&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;split.
- rewrite(proj2(Yal _ _(YGJ header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(Ynf YEj t(w2n key+96)Ct _ YeYR(proj2 block_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma Yfee {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YeYR Y1E a&&arena_check Yy6 a)xs=true ->mapped e ->Y8 e ->YeYR p=true ->reached(YPS xs)e p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaJ(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YeYT YQK YEj e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
exact(Yfed e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YeYT a(YPS rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
exact(IH mid Rest(YQ _ _ _ _ Run M)(Yv9 Yy6 YIE _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem Yfef {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YeYR p=true ->reached QG.entry_call start p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaJ(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf3(YPS Y7M))en p u)in Tail.
destruct(YeYT Yf3 _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
exact(Yfee Y7M mid u p ltac:(vm_compute;reflexivity)(YQ _ _ _ _ Mem M)(Yx1 en mid M Base Mem)Mark Rest).
Qed.
End QbGG.
Module QbGH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Import QbFY QbFX QbFV Qq6 QoJ QjC Qav Qqj QDz Qcd Qan Qm2 QaB Qe8 QfS Qcf QF0 Qd9 Qbp.
Local Opaque guestAst Yh evaluate.
Import QbGG QayW QaS.
Theorem Yfeg input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yeo st ->exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
exists hdr,FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n bs.
Proof.
intros D Site;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root _ _ last v(reached_root _ _)Run)as(u&stop&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ E At)as Creation.
assert(AllocAt:reached QG.entry_call start(Yls(strlit "bs")80)u).
{ eapply reached_child;[exact Creation|apply seq_left_run]. }
destruct(Yfef start u(Yls(strlit "bs")80)M(Yae _ _ _ D)eq_refl AllocAt)as(hdr&Header&bs&Ptr&Low&High).
pose proof(YP _ _(proj1 M)_ _ Creation)as Cu.
destruct(YaD(Yls(strlit "bs")80)YBc u stop v eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_&_&_&Gl).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(Yar _ _(proj1 Qm2.block_pointer_after_init)
(YBc,mid)Cm ltac:(vm_compute;reflexivity)_ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exists hdr;split;[|exact Low].
assert(Member:List.In(header_key,96)statT)by(right;right;left;reflexivity).
assert(Checked:root_keeps YOv=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(Yar _ _(YGJ _ _ Member)(YOv,u)Cu(Checked(header_key,96)Member)_ _ Whole).
exact Header.
Qed.
End QbGH.
Module QbGI.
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
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby QZ Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Local Opaque evaluate Yh.
Definition Yfeh {F}(head:state 64 F)(floor a:word 64):Prop:=forall site s args ls rt p f actual als art,reached(Yi guestFn_frame_start)head site s ->YN site(strlit "run_precompile")args ->QJ.entry_call s(strlit "run_precompile")args Yhh ls rt ->let en:=set_locals ls(dec_clock s)in
reached Yhh en p en ->YN p f actual ->YoT f=true ->QJ.entry_call en f actual(QgC.bodyof f)als art ->let entry:=set_locals als(dec_clock en)in
code entry=Yh ->Yy entry=Yy head ->
(forall z y sh xs tail,reached(QgC.bodyof f)entry(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yo z hp/\ w2n floor<=w2n hp<=scratchStart) ->Yod a en(QgC.bodyof f)als.
Lemma Yfei {F}(head:state 64 F)floor a:code head=Yh ->YaJ(w2n floor)(globals head) ->Yfeh head floor a ->Yfbx head a.
Proof.
intros C Init Keep site s args ls rt r t Reach Here Call Same Run Flow.
pose proof(YP _ _ C _ _ Reach)as Code.
set(en:=set_locals ls(dec_clock s))in*.
refine(YfGF en t r(YiE a(memory s a))Code _ Run Flow _);[|reflexivity].
intros p z f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yfc0 en z p f actual Code At Called Name)as Origin;subst z.
pose proof(Qci.entry_body en f actual bd als art Code Enter)as ->.
refine(Keep site s args ls rt p f actual als art Reach Here Call At Called Name Enter Code Same _).
intros z y sh xs tail Visit.
refine(YeQq(set_locals als(dec_clock en))z f _ y sh xs tail Name Code _ Visit).
change(YaJ(w2n floor)(globals s)).
assert(G:globals s=globals head)by exact(f_equal snd Same);rewrite G.
exact Init.
Qed.
End QbGI.
Module QbGJ.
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
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby QZ Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QbFQ Qan QiF QIK QbFU QJJ.
Local Opaque evaluate.
Import Qq6 Qag QbFV.
Import QbFZ Qbi Qa7 Qm2 QaT QbFa QbFe QY2 QbX QbFh QbFi Qbt QAg QAz QbFn QbFo QbFp QbFu QbFx QbFv QrB QbFy QbG1 QJo QbG8 QbG7 QbB6 QbGF QFq QbGH QbGG QbFb QbGB QbGI.
Local Lemma remaining_cases name:List.In name Yfcx ->name=YfdC \/List.In name YfdH \/name=YYh \/name=YW5 \/name=pR \/name=mR.
Proof.
unfold Yfcx,YfdC,YfdH,YYh,YW5,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
 
Theorem Yfej input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi f)s ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yi f)s(Yi guestFn_frame_start)head ->YF head child ->YH child ->FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->Yo head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->Yfbx head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Name Ptr High Above Bound.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct QbFa.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yfc Yd4 QbFa.YfcW QbFa.YfcX(Yi f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc4 Yd4 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YfcV input ctxt s0 k st D InitAt)as(base&Bs&Front&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YG4 head(w2n a)).
{ refine(YfcI _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yfei head hp a(YP _ _ C _ _ Root)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YG4 handler(w2n a))by(unfold YG4;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply Yn;[exact Site|];eapply Yn;[exact Reach|].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YL5 p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQo input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yi guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc5 entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yi guestFn_frame_start)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTo input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfcJ head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YD8 entry h x pad)by(unfold YD8;rewrite G;exact RG).
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yi guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfcG entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Ye0(QgC.bodyof b2R)handler a).
{ refine(Yfcr entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfcy name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
destruct(YeQy input ctxt s0 k st _ head D InitAt ToHead)as(ws&digitBase&Ws&Bs' &Fit).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as<-.
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfdB YfdF kzg_in entry actual als art child a(proj1 kzg_check)YfdG M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdZ entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdl entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQs input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfdx entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfeF entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH4 input ctxt s0 k p entry D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry)
(call_child p entry _ actual _ als art Called Enter))VisitZ).
- destruct(Yfeg input ctxt s0 k st D InitAt)as(headerBase&Bs' &hdr&Header&Limit).
rewrite Bs in Bs';injection Bs' as<-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yal _ _(YGJ _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfea entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkL;lia. }
assert(Full:Ye0(QgC.bodyof name)handler a).
{ refine(Yfcw entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbGJ.
Module QbGK.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QQ1 Qpa Qj4 QbDQ QbFA QO7 Qfq QbFG QbFH Qyh QbFI QbFJ Qan QbFL Qd2.
Theorem Yfek input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybo s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->Yet s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydc s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymd s ->w2n YG<=w2n bs ->exists head child cr,reached Ybo s(Yi guestFn_frame_start)head/\
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yet head bs pl rows n bo arr tx log builder rootmsg fence first/\
Yg5 head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\
((forall hp,Yo head hp ->w2n hp<=scratchStart ->forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->Yfbx head addr) ->Ydgg t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(Yfbu input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b
D Site Ev Arenas Ar Geo Ix G Run Q)as(head&last&out&child&cr&R&Fr&Sep&Low&Gap&Ih&Live&Quiet&Body&End&St&Finish).
exists head,child,cr;split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Ih|split;[exact Live|]]]]]].
intro Calls;apply Finish.
pose proof(Yn _ _ _ _ _ _ Site R)as At.
apply(Yfbt input ctxt s0 k head last out bs pl rows n bo arr tx log builder rootmsg fence first
D At Ih Floor Body).
intros hp Ptr Roof addr Above Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(proj1 Live)as(Active&Cur&Empty&_).
refine(Yfbz head last child cr out addr(path_mapped _ _ _ _ M At)Empty Active Cur Fr Gap _ Quiet(Calls hp Ptr Roof addr Above Below)Body).
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst addr;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst addr;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbGK.
