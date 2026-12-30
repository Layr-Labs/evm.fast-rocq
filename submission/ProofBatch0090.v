From Candidate Require Import ProofBatch0006 ProofBatch0001 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0007 ProofBatch0002 ProofBatch0010 ProofBatch0009 ProofBatch0011 ProofBatch0004 ProofBatch0038 ProofBatch0037 ProofBatch0081 ProofBatch0012 ProofBatch0040 ProofBatch0025 ProofBatch0073 ProofBatch0039 ProofBatch0046 ProofBatch0032 ProofBatch0024 ProofBatch0066 ProofBatch0023 ProofBatch0022 ProofBatch0067 ProofBatch0036 ProofBatch0057 ProofBatch0063 ProofBatch0021 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0013 ProofBatch0056 ProofBatch0035 ProofBatch0008 ProofBatch0058 ProofBatch0082 ProofBatch0074 ProofBatch0079 ProofBatch0044 ProofBatch0051 ProofBatch0083 ProofBatch0062 ProofBatch0077 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0084 ProofBatch0043 ProofBatch0070 ProofBatch0045 ProofBatch0078 ProofBatch0086 ProofBatch0041 ProofBatch0026 ProofBatch0034 ProofBatch0061 ProofBatch0072 ProofBatch0089 ProofBatch0085 ProofBatch0029 ProofBatch0053 ProofBatch0049 ProofBatch0052 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0080 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0065 ProofBatch0060 ProofBatch0069 ProofBatch0019 ProofBatch0068 ProofBatch0075 ProofBatch0087 ProofBatch0088 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
Module Qsi.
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
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qkk QfQ QoS QbO Qaq Qip QzS QOd QbV Qa8 Qs5 QEM QDA QG1 QiJ QHF QdH Qb0 Qce QdZ Qqn.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP Qc0 Qbo Qag QbX Qf5 Qak QY Qhy Qe0 Qam Qao Qbg Qa6 QhI Qe3 Qaf Qe5 QbD QaJ Qlv QaE Qat QkX QiX Qnz QlM QdE QQR QSA QdV QVr QVA QVI QBe Qi1 Qjo QpS Qa8 Qd5.
Import QoF Qdv Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn Qgk QkM Qqe QaU QeU QjV QaF Qgx Qd2 Q5S Qkk Qvd QWw QeN QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 Qau QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qaw Qjn Qeq Qbe Qbu QQ QbD6 QbCx QbAN QyR Qay Qhv Qnq SiteTracker Qbn Qah QJb Qj2 Qgq Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QZ QbK QeF Qab Qaa QEh Qnj QVc Qt2 Qb0.
Import SourceSemantics.
Import QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 Qpi QbDI Qrq QqV Q1L QJb Qbg Qj2 QaB.
Import Qyw Qd3 Qau QbK QyR QjI Qk7 Qot QhN Qkh Qbe Qfb Qkx Qye Qi2 QbU QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr QaN Qpa.
Import QbDM.
Import QpL Qgk Qxd QBX Qmt QiO QqV QeY Qyj Qbp QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qth QuB QC3 QDj QgQ QnT QCz Qqi.
Import QbDN Qjz QbDO QDl QJb QbHG Qx7 QyR QaN Qfb Qeq QaKv Q2Q Qa7Z.
Import QI0 QI2 QIA QKT QqK QKl QlM QJw QjU Qio QIT QaL Qacs QnW Qk9 Q0E QGi Qa61 Qi0 QtM QEK QDQ QCL Qbh QwR QCT QDI QdE QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QBF QGX Qnz Qzq Qrg Qw4 QnZ QbY.
Import QNk QBe QJg QLg QkD Qcw Qai QcM Qbx Qav Qa1 Qaj Qcg Qct Qh4 QAF QOq QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 Qo1 QiW Qgp Qkl QpS QaP Qa5 QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 Qay QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG Qab QbBQ QsL QqQ QBP Qks Qk5 QbDX QaF.
Import QzS QXR QyQ QAT QXf QRY QdO QaH Qad QkJ QbAD Q5S QG1 QdZ QdH QHF QOX QNR QxX QtV QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 Qat QaE Qaqf QHE Qxb Qqn Qt2 Qrk Qby Qqy Qbb QOd QaS Qae Qb0 QV7 QFm QkF Qgq QcW Qj2 Qfa Qh5 QAw QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 QjI Qk7 Qbu Qes Qau.
Import Qzt.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF QCF QbDL QpP QbDK Qom Qpi Qa0.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QbER Qqv Q8y QEe QRl QcJ QaB QbG Qbf Qbg QjX QUH QJc Q4s Qd3 QbK Qce.
Import Base.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QaN Qat QaE QcS QcB QbM Qqd QP6 Qk7 Qa4 Qbf.
Import QEe QUH QJc QYH QCF QaER.
Import QbNL QjX Qpi Qkd QyZ QbEX QWN QRl QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU QZ QY Qdn QfU Qgj Qg8 Qjf QCg Qdy QdO Qgg Qc6 QaG QqE Qp5 Qdi QfF Qbm QaB Qfs Qaw Qv2 Qly QnK Qfp Qb3 Qag QvB Qfn QaX QiH Qcy QAe Qdm QaW QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qbs QbK QlN QaAC Qgl QaI QTw QgH QcQ Qas Qbq QzI Qbh.
Import Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 Qoy QnQ QTb QAu QeQ Qa9 QgT Qbd QNG Qaix Qar.
Import words alignment.
Import panSem.
Import QaA Qbd QcK Qbs Qbh QaI Qaq Qas QaQ Qae Qbq QaW Qad.
Import SourceSemantics Parameters.
Import Qcs QdA Qaiw QfX QNq QdC Qgr Qkn Qgc Qgn.
Import QQK Qcy Qj5 Qcz Qdu Qjg Qm2 Qii QW5 QcK Qbs QaV Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qc0 Qaq QaI Qfh Ql7 Qbo.
Import Ast HostMemory.
Import Qb21 Qav Qan Qaj Qvc QbJ Qfc QgG Qaa QdC Qqq QG Qam QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qbu QD0 QSl QTw QeQ QcQ QbF QbY QaF Qadd Qb9 QVz Qfh Qp2 Qade QjS QHH QAu Qacz QtF Qad0 QfF QuY.
Import Qaw.
Import QaB QU QQ Qn5 Qab QJ Qac QnK QfV Qh3 Qb3 Qcm Qbs Qf6 Qeb Qb1 Qgr QcK QiS QgH Qbq.
Import Qaao Qacw Qby.
Import Qoy QQD Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QxH QBY Qb7 Qym QgJ Qbm QTi QI7 Q7P Q6x Qga QZC Qi0 Qap QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw Qaz Q1J QwN Qr1 QML.
Import QO4 Q9d QeI Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 QnQ QCD QN QT QaR Ql7 QP2 QoD Qa9 QaA QaW Qbd QmI QZ QaH QY QaI Qas Qa3 QaQ Qaq Qae Qad Qiv QiN Qaif Qaih Qaig Qail Qcp QPA Qaip QNG Q3A Qaj8 Qain Qaim Qm3 Qb9J Qb9K QTb QgT QU2 Qs4 QXJ Qgl Qbh Qbo QPQ Q5I QSw.
Import extra.
Import Qah QcD QaO QaP QbI QaG QZ Qg1 Qfs QdR Qdd QaL Qbf Qc1 Qlj QbN QgO Qai QbE QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO QlI Qiw Qjm Qdn Qgj QiU QhS QfU QfF QmC Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ Qak Qd4 QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 Qcd Qau QbH QDz Qc9 QeB Qa7 Qan Qab Qdg Qdl QaVg QdK QaYA QqW Qrh QpV Qxj QxM Qjg Qcz QaYB Qii.
Import QQK QNq QajG Qb9L QWq Qxn Q5I QSw Qs4 QPQ Qbh Qbo QU2 QXJ.
Import QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QNe QaI QgT QwN Qr1 Qgl QNG QeI Qaiy Qaj1 Qb9M Qb9I Qb9N QnQ QZ9 QN QT Qad Qae Qbc QBA Qtq Qfu Qam QxK QAc Qc5 QbJ QaB QaS Qag QHX Q28 Q1U Qfj Qdk QvJ Qaf QG Qav QQ QacT Qbu QJ QaN QaC Qaw Qac QU Qb9P Qb9O QOQ QgG Qqq QOL QbS.
Import option.
Import Qa2 ProtectedGlobal Qdj QaK Qah QaE.
Import QyF QajD QJe Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qj1 QmV.
Import QfX QfR QsC Qbr QbX Qcs Qco Qqp Qow QqO Qao QbL Qld Qll Qax Qae Qv6 QMQ QiU Qfl Qy8 Qrj Qqs Qan Qkc QcU QGs QaS Qcd Qmd Qc4 QfE QeB Qge QdS QoM QcG Qdx Qi3 Qgm QR8 QPS Q1L Qvd QEM Qbo Qad QbI Qjn QCF Qeq QVc Qh7 Qye QlJ.
Import QaZ QYr Q0M Q1b Qag Qaqf QHE Qaqg QGX Qzq Qbx Qai QG QeN QqQ QbER Q8y QbEP QXS QbS QaM Qzt Qpy Qje QbET QEe QRl QbES Qam QXX QyC Qbk Qf1 QzX Qaa QdL QjI Qk7 QbU Qzh QbV QaJ Qat QaE Qcg Q3g QiD QcZ QcW QoT Qb5 QIe QVl QkF QYX QJE QoS QzT QFm Qes QxD QSD QAw QbDP QbDX Qm9 Qba QbDa Q3W QaR Qm3 Q45 QTY QbDb QSg Qaz QTR QCq Qcw QnC QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker Qac.
Import Qx7 Qbp QbEV QUH QJc QbEW QWN QbEX QYH QbEY QbEZ Qkd Qyw Qfa QwS Qqv Qg2 QRg Qcn QFy.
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
Import QBW QwF Qx3 QG3 Qvz Qeh Qfe Qto QCo QCp QFH QGK Qju Qyi QiD QGD QGh Qf9 Qi1 QbV QGW QIN QzM QqB.
Import Qq5 QcP QD5 QnJ.
Import Q2V QJ2 QLs Q3o QTt QnO Q36 QZb Q3O Q0k Q4l Q2k QLO Qf7 QbA2 QYV Qzg QbH Qf4 QbA5 Q7A QzS QmI.
Import QsU QLv QPN Qb9l QbA6.
Import Q2l QgU Qi5.
Import Qn0 Qd6 QbAC QRV QAT QXR Qpz QEM QDA.
Import Qm3 QoD.
Import Qmv QsL QbAF Qf5 QxC QkT Qvd Qbo QbAS QbAR QbAA QPm Qxa QeP QbM Ql2 Qg1 QgA Qos Qi6 Qbb Qmk Qgy QnU QdO QlC.
Import Qnl Qvk Qeo QxB Qph Qy3 Qdi QPu QLC QuW QdI.
Import Qx0 QaCj Qly Qef Q6e QRY Q6M Q5Q QaBh QaP QS1 QyQ QSs QRW QSF Qv2 QSG QyO QLR Qgj Qs6 QPK QgZ QSp Qx4 QTa QSH QTI Ql5 QKb QTB QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG QIE QjQ QWT QWU QCD QUi QXl QeW QXx QXu QfF Qp2 QX7 QXm QX4 Qme QabV QfU QYN Q3G Qabb Qabf Qabc Qip Qdk QbEY QbEZ QadD QadE QadF QVq QaAB Q51 Qar0 Qt2 Qgq QYO QbBx QbBd Q7B QrB QaMk Qkx.
Import QbDa QbCU Q3W Qgv QkJ Q9N Qd2 QUJ QCS Qwk Qmp QbO QHL QuX Qxk QjC QdD QhQ QMT QEL QWe Qe0 QeF Qei QoF Qb4D Qka Qo3 Qb4E QO6 QPS QoS QOd QG1 Qkk QWw QiI Q2P Qb7b QbEx QP3.
Import Qmy QQB Q2q QvS QacL QaZZ Q9h Qc8 Qch QaEy Qe9 Qik QLN QT5 QjA QjW QaqU Qd5 QVN QV2 QkV.
Import Qiz Qmh Qcc Qb4 QdM Qrk QKF QMs Qk1 QOq Qqn Qcw QtU Qc7 QcM Qg2 QgP QgE QdZ QPW QnZ Qgx QaU Qui QJm QlO Qw2 QdN Qbn Q1t QjG QmL QNz QbEz QbBQ QfQ Qs5 QbDT QSf QiJ Qw3 Qno QdF QaqV Qj8 QdG QV7 QwS Qes Qb0 Qct Qh4 QkD QFm QXS QeN Qzt Q3e QI7 QQD QaV Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 Qbv Qck Qa7 Qbi Qf3 QbC QfC Qam QaZ Qah Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 QbL Qab QcU QeB Qd4 Qdn Qbj Qc6 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qev Qf0 QbA Qdc Qdy Qa3 QfV Qh3 Qb3 Qcm Qbs Qf6 Qeb Qb1 Qgr QcK QiS Qkn QfX Qco Qcs Qgc Qgn Qcz Qcy Qj5 QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qym QgJ Qc0 QTi Q7P Q6x Qga QZC Qi0 Q8k Q8K QwR QZD Q6X Q8l Quw Q1J QXZ QwN QXJ QU2 Q9d Q8m Q9i Q9s Q9H QpL Qgk QhO QcY Qa8 Qxd QBX Qmt QiO Qa0 Qom QqV Ql8 Qyj Qks QnT Qrl QcD QB6 Qk5 Qbf QeD QcH Qe8 QkU Qth QuB QC3 QDj Qcx QgQ Qgp QiW QbD QbG QCz Qqi QtM QEK QDQ QCL Qa2 Qo1 Qkl Qbg QCT QDI QiZ QDE QF3 QBt QGY Qgw QHk Qeg QmH QHc Qxy QBP QkI QHd QjI.
Import QYF Qadt QCe QajN QajS QajW Q8L.
Import Q8w QajJ.
Import Qpg Qbu QbX QadZ QaMj QEk QadY Qbt QE0 Qada Qbe Qk7 Qado.
Import QEB QE1 Qhy Q2z Qbc Q5g Qads QXY QK6 Q8g Qajc QiA Qajs Qajb.
Import QbF4 QAU.
Import QZ9.
Import QaK QaE Qat QbZ QaJ FrameIterationWork.
Import Qrg Qa1 Qba QbF5 Qk3 QbGl QbES QbGm Qaf QbGn QbGq QQQ QAs Qf1 QbGr QbGs QbGj Qpa QbGt QbGx QbH0 QHu Qaja QbGa QbH5 QiK QuJ Qav Qb5 Qjo QkF QbH6 QbH7.
Import QbH8 QbH9 Qpy Qcg Qje QbHL.
Import QGf QbEw QbEy QT QU QaY Qaw Qio Qay QbB QdU Qdr QcJ Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import QNs Qlk QFf Qv9 QQ.
Import QdA Qss QjL QWv Qe5 Qbd QY QjS QNG QgT Qa9 Qac QbQ Qae Qbq QaW QbEa QPQ QxJ QbI Qfc Qad7 Qce Qgd Qsk QEh.
Import Qaj QG Qil QVH Qde QbEu Qbl Qa5 Qan Qai QbE Qau QakM QbEv QnW Q1y Qqv Qkd Qbx QDl Qpi QRU QGF Q14 Q2g Qad QVu Qh8 Q9c QdV QiT QIl QHQ QdE Qb9e QO7 Qqf Qfq QakV QoR Qwj QoT Qfa Qyh QzI QnQ QSw QkC QTw QeQ Qas Qaq QaF Qbm QaB QgG Qih QaH Qak Qadb QC1 Qadl Qadm Qadc Qadn QO4 QPA Qgl Qaz QgB QG6 QV6 Qr1 QeI QajY QajZ Qmf QTb QWV QFy Qj2 Qd3 QbK Qh5 Qqy.
Import QwT QaA QbF.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Import QVz QD0 QSl QcQ Qo0 Qcp Qb9 QhF Qacr Qby QaxZ QaR Qxm QDL Qt6 QaxY QaQ QkA QEX QCX QHZ Qawh QIm Qb0B QkZ QaD QaxR Qax5 QzO Qax Qdj Q0h QqJ QwG QJ QaN Qbp QN Qao QjM QNd QbY Q0w QaMT QdT Qaa Qap QfZ QrR QbHM QKJ QbNM Qjh Ql9 Qnm Qkh QbS.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YWB {F}(x z:state 64 F)r:panSem.code x=Yh ->evaluate(Yi guestFn_htab_set,x)=(r,z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];try match goal with|- FLOOKUP _ ?k=_=>exact(YbI k _(Ybx k 7)(Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.
 
Theorem Yfzf {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeYy en fin hp r addr(n2w 1)rv(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YWB en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YCh o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
exact(Yg6 o fin t ev rec FrT(conj Bf Pf)).
Qed.
 
Theorem Yfzg input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yao en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y3i input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Ys7 en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Ys7 en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKR en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YCh o en z ev rec Fe Gap Gk High Bs Ps).
Qed.
Lemma Y2y {F}(s t:state 64 F)ex:panSem.code s=Yh ->evaluate(Yi guestFn_warm_address,s)=(Some(Exception(strlit "EvmErr")ex),t) ->False.
Proof.
intros C Run.
assert(Ck:evm_error_free(evm_safe_callee 16)(Yi guestFn_warm_address)=true)by(vm_compute;reflexivity).
exact(YAt _(Ynd 16)_ Ck s t ex C Run).
Qed.
 
Definition Yfzh {F}(rec:word 64)(x:state 64 F):=exists ev r hp addr,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Yj x ev 168=Word(Yx r) /\
YaP x hp r/\Yo x hp/\w2n hp<=w2n Yz/\Ya x(strlit "addr")addr/\w2n Yz<=w2n rec.
 
Lemma Yfzi {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x))) ->YcF root start(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypi o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yfzf(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2y(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
 
 
Definition ga_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,Yao en bs pl rows n bo arr tx log builder msg fence first/\account_key_phase true en tx key/\Ya en(strlit "addr")key.
 
Lemma Yfzj input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yi guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z/\
ga_rt(set_locals ls(dec_clock x))) ->YcF root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypi o x _ ev rec eq_refl Ix).
destruct(YeX _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yfzg input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
 
Lemma YNA {F}(x:state 64 F)site f args p ls rt:YN site f args ->QJ.entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter.
Qed.
 
Lemma Ysb {F}(a u e x z:state 64 F)mark body site f args p ls rt r lower:reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->reached(before_mark mark body)e site x ->YN site f args ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->lower<=clock z/\reached YA a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(YgQ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
assert(Rp:reached YA a p(set_locals ls(dec_clock x)))by exact(reached_child _ _ _ _ _ _ R'(YNA x site' f args p ls rt H' Enter)).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End Qsi.
Module QbNN.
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
Import QbMi Qwc Qqz QDN QbN0 QbNI QbEl QbEj Qar QT QU Qbc QdI Qvl Qr8 Qh2 QaD QQ Qa6 Qac QN SiteTracker Qaz Qbv QFs Qay.
Import QbNB Q5I Qs4 FirstDirectRows QBQ QbMh.
Import QbNJ Qjp QGo QbNC QbNK QbEk Qap Qce Qsi Qab Qamr Qad QJ Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem storage_read_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YeW c bs addr ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
(forall ev rec,YH ev ->Ya5 c ev rec ->Ya5 mid ev rec) /\
Ya mid(strlit "addr")addr/\YeW mid bs addr/\YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Mark))). }
pose proof(YeXw c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(Yfyq c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+intros key I.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qvl.YeZ0)as ->.
exact(eq_trans(YWB(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I)
(f_equal(fun gs=>FLOOKUP gs key)G1)).
+intros a High;exact(eq_trans(YfaV x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YfyX c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
exact(YfyY x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(Yio z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyo head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(Yfym head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QbNN.
Module QbNO.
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
Import QaB QbEl QT QU Qbc QaN Qaw Q2M QJ Qac Qbm QN Qfv Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit:= (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup:= (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup")
[panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss:= (Seq record_call Ycq).
Lemma Yfzk {F} root(start s t:state 64 F)tail val:reached root start(Seq hit tail)s ->evaluate(Seq hit tail,s)=(Some(panSem.Return val),t) ->Yl t=Yl s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.
Theorem Yfzl {F} root(start s t:state 64 F)addr val:reached root start YBs s ->code s=Yh ->Ya s(strlit "addr")addr ->evaluate(YBs,s)=(Some(panSem.Return val),t) ->Yl t=Yl s \/exists en fin before last rv,reached root start(Yi guestFn_record_pre_state_read)en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(Yi guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached root start Ycq before/\evaluate(Ycq,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yh(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yi guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ye1c st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(Yfzk root start after last(Seq lookup(Seq hit miss))val Post Tail)as[Same|(Visit0&More)].
{ left;exact(eq_trans Same Frame). }
destruct(YaD lookup _ _ _ _ eq_refl More)as(step&Call&Next).
assert(Visit1:reached root start(Seq hit miss)step)by(eapply reached_child;[exact Visit0|apply seq_right_run;exact Call]).
assert(C0:code after=Yh)by(change(code mid=Yh);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Data:Yl step=Yl s/\Ya step(strlit "addr")addr).
{ destruct(Yrh _ _ _ _ _ Call)as(vv&pc&ll&sh&v2&u&_&Lk&R& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C0 D Lk)as ->.
split;[exact(eq_trans(Ye1c(set_locals ll(dec_clock after))u v2 C0 R)Frame)|apply Yat;[discriminate|exact K]]. }
destruct Data as(Frame2&K2).
destruct(Yfzk root start step last miss val Visit1 Next)as[Same|(SeqVisit&Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Call);exact C0).
destruct(YaD record_call _ _ _ _ eq_refl Miss)as(before&Mark&End).
assert(Visit:reached root start Ycq before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Yc5 step before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call step(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yi guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K2|auto]]]]].
Qed.
End QbNO.
Module QbNP.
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
Import Qwc Qqz QDN QbNH QbEl QbNN QbNO Qar QT QU Qr8 QaD QQ Qa6 Qs4 Qab Q2M QfZ QJ Qac QN SiteTracker Qaz Qbv.
Import Q5I QbNJ Qjp QGo QbNC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem Yfzm {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YeW c bs addr ->
(forall before last,reached Yfz c Ycq before ->Ya before(strlit "addr")addr ->YbG before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycq,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->G last/\R last) ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->G t/\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&_&A&Km&Cm&Gm&Rm).
apply(Move last t Close).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfzl Yfz c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Move mid last Frame(conj Gm Rm)).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Yfyj head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Move done_ last Exit).
pose proof(Yfyp mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yio mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(Yfz,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End QbNP.
Module QbNQ.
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
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU.
Theorem Yfzn {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 32=Word aw ->Yh6 s aw addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoV s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 32=Word aw)by(change(Yj(Yl en)tx 32=Word aw);now rewrite Entry).
assert(I:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 32 20 24 8).
assert(InSpec:List.In spec tx_rows)by(right;right;right;left;reflexivity).
pose proof(YerF en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(Y0j en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(Yeof en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words).
split;[exact(YrG fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End QbNQ.
Module QbNR.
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
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU QbNQ Q2M Qx2 Qb7U Qb7S QfG Qb69.
Theorem Yfzo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer rv(wanted:word 64->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
let post:=fun u v=>(tables v/\YbA v msg) /\YmQ u v tx wanted in
mapped s ->tables s ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 32=Word outer ->Yh6 s outer addr ->
(forall a,wanted a ->exists b n,owns b n/\YB b n a) ->
(forall u v,reached(Yi guestFn_get_pre_tx_storage)s Ycq u ->Ya u(strlit "addr")addr ->tables u ->YbA u msg ->evaluate(Ycq,u)=(Some(panSem.Return rv),v) ->post u v) ->evaluate(Yi guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->post s t.
Proof.
intros owns tables post M I Sep A Slot Row Wc Suffix Run.
assert(Frame:forall u v,Yl v=Yl u ->tables u ->tables v).
{ intros u v E;apply YrG;exact E. }
destruct(Ye1d _ s s t addr rv(reached_root _ _) (proj1 M)A Run)as[E|(en&fin&before&last&v&Site&Entry&Key&Mark&Back&Local&Reach&Tail&Exit)].
- exact(conj(conj(Frame s t E I)(YnT s t msg E Sep))(YHf s t tx wanted E)).
- assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Entry).
pose proof(Frame s en Entry I)as Ie.
assert(Se:Yj en tx 32=Word outer)by(change(Yj(Yl en)tx 32=Word outer);now rewrite Entry).
assert(Re:Yh6 en outer addr)by(change(Yh6(Yl en)outer addr);now rewrite Entry).
pose proof(proj1(Yfzn en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer v Me Ie Key Se Re Mark))as Tf.
pose proof(Yf0X en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie(YnT s en msg Entry Sep)Key Mark)as Sf.
destruct(Yf0Z en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie Key Mark)as(Fields&Words).
assert(Obs:YmQ en fin tx wanted).
{ split;[exact Fields|intros a W;destruct(Wc a W)as(b&len&O&Cell);exact(Words b len a O Cell)]. }
destruct(Suffix before last Reach Local(Frame fin before Back Tf)(YnT fin before msg Back Sf)Tail)as((Tl&Sl) &Ol).
split;[exact(conj(Frame last t Exit Tl)(YnT last t msg Exit Sl))|].
eapply Yvr;[exact(YHf s en tx wanted Entry)|].
eapply Yvr;[exact Obs|].
eapply Yvr;[exact(YHf fin before tx wanted Back)|].
eapply Yvr;[exact Ol|exact(YHf last t tx wanted Exit)].
Qed.
End QbNR.
Module QbNS.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qa7 QWw Qay3 Qfj QvJ Qag Qkm QHb Qxz Q7c QG.
Local Abbreviation Yg0:=(YhH true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydm Yg0=true/\keeps_key(strlit "ts")YAa Yg0=true.
Proof. split;reflexivity. Qed.
Import QbF QaA QHb ProtectedGlobal Qab QZ QL8 Qb6A QeJ Qx2 QfG Qb6C QiG Qjs.
Import panLang.
Import Qb9F Qars Qaqh Q2M Qii QdD QaM Qcn QG QfC Qan QbE Qg9 Qao QbL Qav Qaj Qcz Qai QfX Qcs.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ye1e.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycq)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End QbNS.
Module QbNT.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qa7 QWw Qay3 Qfj QvJ Qag Qkm QHb Qxz Q7c QG.
Local Abbreviation Yg0:=(YhH true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydm Yg0=true/\keeps_key(strlit "ts")YAa Yg0=true.
Proof. split;reflexivity. Qed.
Import QbF QaA QHb ProtectedGlobal Qab QZ QL8 Qb6A QeJ Qx2 QfG Qb6C QiG Qjs.
Import panLang.
Import Qb9F Qars Q2M Qii QdD QaM Qcn QG QfC Qan QbE Qg9 Qao QbL Qav Qaj Qcz Qai QfX Qcs QbNR QbNS QDs QaV QbMT Qaxt Qb8 Qaqh Qaxp QcF.
Theorem YF7 input ctxt s0 k sys s hp ws item lower X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo s hp ->w2n hp<=w2n Yz ->Yba start ws ->YbX s hp ws item ->Yaw X item ->lower<=clock(snd(evaluate(Ycq,s))) ->YEI s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YeOX start s X lower M(Yae _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(Yfwj input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h&P&C).
exists ws,(Yx item);split;[pose proof(proj1 Work);change(w2n YG)with 2701132496 in*;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QbNT.
Module QbNU.
Import Qas Qcz QdD.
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
Import Qjp Qwc QbNG QbEl QbNP Qb9G Qar QT QU Qan Qr8 QaD QlU QQ Qa6 Qs4 Qab Qai Q2M QJ Qb8 Qaa QN QG Qaz QbNT Qbv QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yfzp input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YeW c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaw(YI9 pl)item ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(Yfzm head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yf5W input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib)_ _ Read End).
- destruct KeyOrd;lia.
- apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfyh before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbNU.
Module QbNV.
Import Qcz QdD Qas Qb9G.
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
Import QGo Qjp Qwc Qqz QbNE QbNF QDN QbNG QbNU QiA Qar QY QT Qan Qr8 Qap QaD QdE QQ Qa6 Qs4 Q5I Qab Qai Qao QJ Qb8 Qaa QN SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yfzq input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeW h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yaw(YI9 pl)cache ->G h ->R h ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfye head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(Yfyf h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(Yfyg x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(Yfzp input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End QbNV.
Module QbNW.
Import QaA QbF Qcm Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QiX Qei Qbe QbN4 Qwd QOZ QDN QbHn QbN1 QbHq QbHp QbBg QY QT Qa2 QAS Qr8 QZ QbD Qap QFy QaF Qh2 QaD QaU Qor QQ Qa6 QB2 Qfb Qab QdT QiF Qce QJ Qah QhC Qb53 Qaa QN QvT SiteTracker QG QEL Qaz Qbv Qae Qad.
Import QbN2 Qb8p Qb81 QbP QoF Qbs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yfzr {F}(s t:state 64 F)ev rec:YH ev ->Ya5 s ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Ya5 t ev rec.
Proof.
intros(Lo&Roof&_) (V&C&B&Stack)Gk Mem.
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybh in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.
Definition Yfzs bs pl rows n bo arr tx log builder fence first(kb:word 64)a:Prop:=
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
exists b len,YS bs pl rows n bo arr tx log builder fence first b len/\YB b len a.
Lemma Yfzt bs pl rows n bo arr tx log builder fence first kb a:w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n fence ->YB tx 72 a \/YB fence(w2n first-w2n fence)a ->Yfzs bs pl rows n bo arr tx log builder fence first kb a.
Proof.
intros Low B Hi Order Room W.
assert(Bound:w2n tx<=w2n a)by(unfold YB in W;lia).
split;[right;lia|split;[right;lia|split;[lia|]]].
destruct W as[T|F].
- exists tx,72;split;[left;right;split;reflexivity|exact T].
- exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|exact F].
Qed.
Example stack_storage_key:forallb(preserves_key(Yag true)7)Y28=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfzu {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r:let Q:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yi guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab) ->Ya5 h ev rec ->Q h ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->Q t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t/\(forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya5 t ev rec.
Proof.
intros Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_&
(hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
assert(Adr:YB tx 72(tx+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YB in Cell;change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya5 x ev rec).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(YfyF h x y bs pl rows n bo arr tx log builder msg fence first PairX(YfyE x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(Yh7 x y ev rec E Current)]. }
refine(Yyr x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t(conj Rows(conj(YfyG h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YfyF h x z bs pl rows n bo arr tx log builder msg fence first PairX(YfyE x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YBf f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7n x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(YfyF h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(Yf4N x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold Ybq;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*apply(Yfzr x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXn h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
pose proof(Yfzr x z ev rec Fr Current(YfiV x z args b ls rt o C En Body)
(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QvT.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXo)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YfyD start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfzt bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+exact(YfyF h x z bs pl rows n bo arr tx log builder msg fence first PairX(YfyF x en z bs pl rows n bo arr tx log builder msg fence first(YfyG x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QbNW.
Module QbNX.
Import Qcz QdD Qb9G Qas.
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
Import QiX Qei Qbe Qjp QbMi Qwd QKY QB3 QOZ QbN2 Qwc QbN3 QbN6 QbNV QbHr QbNE QDN QbNG QbHn QbNW QiA Qar QY QT Qa2 Qj2 Qan Qr8 Qap QaD QaU QdE QQ QbS Qa6 QB2 Qfb Qs4 Qab Qai QdT QJ Qb8 Qah Qb53 Qaa QN SiteTracker QG QEL Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yfzv input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeW h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaw(YI9 pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->YhG h ev rec ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->G t/\R t/\YdA h t ev rec/\YhI h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfie h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=fun y=>G y/\R y).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Gx&Rx).
assert(Op:Yln x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2 Post)(conj Bank Meter))). }
refine(Y06(Yi guestFn_op_sload)h Q Move YM9 _ M sload_checked r t(conj Gh Rh)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Gx&Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YM9 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbV 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj Gx Rx)).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_).
exact(conj Gz Rz).
- apply bool_decide_spec in Ch.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Yfzq input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)).
+assert(Allowed:YF4 f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Yfyd head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&_).
exact(conj Gz Rz).
Qed.
End QbNX.
Module QbNY.
Import Qb9G Qas QlU.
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
Import QbMV QGo Qjp QB3 Qwc QB0 Qqz QbMY QbMS QbNX QbNE QDN QbNG QbMR QbHy QbHz QbHx Qar QY QT Qag QUe Qfa QRq QayV QayU Qan Qr8 QaJ Qap Qwo QaD Qaww QdE QQ Qs4 Q5I Qab Qai Qce Qaf Qc2 QJ QaV Qb8 Qah Qaa Q8D QN SiteTracker QG Qaz Qbv QdX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
End QbNY.
Module QbNZ.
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
Import QY QT QU QaNI QaVD Qan QZ Qaj Qa7 Qbi Qbj QQ Qgb QJ QfC QaS QN QaW4 QaW5 QaW2 QaVl QaVm QaW6 QhQ QG Qam Qay Qau Qanm.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Lemma Yfzw {F}(s u:state 64 F)high:mapped s ->Y8 s ->YaJ high(globals s) ->reached YcQU s Yeo u ->exists ws,FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\high<=w2n ws.
Proof.
intros M A Floor Path;rewrite state_setup_shape in Path.
destruct(Ycmo(panLang.Call(Some(None,None))(strlit "state_init")YGK)YcR0 s Yeo u eq_refl(proj1 M)eq_refl Path eq_refl)as(z&Init&Rest).
pose proof(Ycmz z u(proj1(YQ _ _ _ _ Init M))Rest)as<-.
destruct(YbE _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yduk(set_locals ls(dec_clock s))mid val M A Call)as(hp&ws&bs&item&_&_&_&_&_&In&Cache).
destruct Floor as(ptr&H&Low&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ws))in In.
rewrite In in H;injection H as<-.
exists ws;exact(conj(proj1 Cache)Low).
Qed.
Theorem Yfzx input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yeo u ->exists pl ws,Ya u(strlit "pl")pl/\FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\w2n pl+136<=w2n ws.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd4 Yeo=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjv HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ycxt input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YcmI b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YsD v(w2n fin)Yc9 Yc8 out)by(unfold YsD;change(YsD b(w2n fin)Yc9 Yc8 out);unfold YsD;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmK v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycmw h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Ycmx db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Yfzw z u _ Mz Az Fz Rz)as(ws&Wstate&Wfloor).
destruct(Ycmy z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmz last u(proj1 Ml)Rest)as ->.
exists pl,ws;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[exact Wstate|lia].
Qed.
End QbNZ.
Module QbNa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qij QbNZ Qag QU Qan Qaj QafC QfB QaXX Qb1O Qb1S Qb1R QaX Qbw QQ Qab Qai QdS Qaf QaZ1 QJ QaZ0 QN Qb1Q QG Qfj Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import extra.
Definition Yfzy {F}(s:state 64 F)(pl:word 64):=exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ w2n pl+136<=w2n ws.
Lemma header_payload_world input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->Ya h(strlit "si")si ->memory h si=Word pl ->Yfzy h pl.
Proof.
intros D start Root S Obj;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeG _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&At&Path).
destruct(Yeje input ctxt s0 k st D At)as(i&payload&bs&Si&O&P&B&Fl&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data st h payload arr n(YP _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_&Mem&G&_&_&Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as<-;rewrite Mem,O in Obj;injection Obj as<-.
destruct(Yfzx input ctxt s0 k st D At)as(p&ws&Hp&W&End).
unfold Ya in P,Hp;rewrite P in Hp;injection Hp as<-.
exists ws;rewrite G;auto.
Qed.
Theorem returned_payload_world input ctxt s0 k h bindings rt fin ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start YxO h ->QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]Yf6 bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory fin si=Word pl/\Yfzy fin pl.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(At:reached QG.entry_call start Yf6 en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yejc input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values&Rows&Gap&Fit&PlOrder&Front&SiOrder&After).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs&Args&Lookup&_);rewrite A in Args;injection Args as<-.
assert(Param:Ya en(strlit "si")si)by(exact(ProofBatch0075.Qb1R.Yejg h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(Yejf input ctxt s0 k h si pl D To Si Obj)as(bs&Block&Bfloor&FitB&row&cnt&Arow&Lcnt&Small&_&Ext&_).
rewrite Arr in Arow;injection Arow as<-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yar _ _(proj1 Qfj.block_pointer_after_init)(Yf6,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(YcyO input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- destruct(header_payload_world input ctxt s0 k h si pl D To Si Obj)as(ws&W&End).
exists ws;rewrite(Yar _ _(proj1 ws_pointer_after_init)(Yf6,en)(proj1 Me)eq_refl _ _ Run).
exact(conj W End).
Qed.
Theorem hash_payload_world input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start Yp5 site ->exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory site si=Word pl/\Yfzy site pl.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeG _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h&To&q&b& [= <-] &Bind&q2&u& [= <-] &Sk&_& <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as<-.
destruct(Yma[seq_second]Y95 _ _ _ _ _ Yp5 h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)as(pc&ls&rt&rv&fin&Act&Run& ->).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
destruct Act as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(returned_payload_world input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si&pl&hdr&Block&Si&En&Front&Gap&Obj&World).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj World)))].
Qed.
End QbNa.
Module QbNb.
Import Qb9H.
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
Import Qjh QaA Qij QcI Qjp QB0 QbEm QbNY QbNG QgK Qar QY QT Qag QUe QayV QayU Qxq Qr8 QaJ QaF Qt6 QaD QgB Qaww QoT Qd6 Qyh QQ QmQ Qaf Qc2 QJ Qb8 Q8D Qbh QaI QN Qaq Qas QG QcF QbNa.
Open Scope N_scope.
Definition Yks(pl bs msg:word 64)item:=forall c k,YZ item c k -> (w2n pl+64<=w2n c/\ w2n c+k<=w2n bs) \/w2n msg+176<=w2n c.
Definition Yfzz {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item:=exists prior L r b len c k,Yrx s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\
Yf8 prior(Yx r) /\lo<=w2n(Yx r) /\
Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\
List.In r L/\YZ r b len/\YZ item c k/\
w2n msg+176<=w2n c/\lo<w2n c+k/\~YV b len c k.
Lemma Yg00 {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item:YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->Yks pl bs msg item ->
~Yfzz s bs pl rows n bo arr tx log buf address msg fence first lo item ->exists L,Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\
YgC bs pl bo tx log msg fence L item.
Proof.
intros Live PL BL LT LB BF Loc No.
destruct(Yfas s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Live)as(L&Rows&Registered).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_).
exists L;split;[exact Rows|].
intros b len c k Own Seg. pose proof(Loc c k Seg)as Where.
destruct Own as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]]]]];try solve[unfold YV;lia].
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))as((Base&Width&Wide&Rep) &Away).
pose proof(Ycw s hp _ _ _ _ Rep Base Wide b len S)as(Min&Positive&End).
assert(Early:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early S). unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Where as[EarlyCache|Late];[unfold YV;lia|].
destruct(Registered r I)as(Low&prior&Prev&Reg).
assert(H:w2n(Yx r)<=w2n b).
{ destruct Rep as(_&_&_&_&_&pos&next&live&slots& ((Rn&Ro&_) &Rk&_) &_).
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
destruct(classic(YV b len c k))as[Yes|Bad];[exact Yes|].
exfalso;apply No;exists prior,L,r,b,len,c,k.
refine(conj Prev(conj Reg(conj Low(conj Rows(conj I(conj S(conj Seg(conj Late(conj _ Bad))))))))).
unfold YV in Bad;lia.
Qed.
Lemma Yg01 {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:YbX s bs ws item ->sourceBase<=w2n ws ->Yba start ws ->
(forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall kb,FLOOKUP(globals s)Yef=Some(ValWord kb) ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys(hp&old&fresh&warm&Layout)kb At.
specialize(Keys kb At).
pose proof Layout as(H&A&Cap&BT&TF&FM&MF&FH&_&_&_&_&_&Gr&_).
assert(Span:forall b len,YnZ ws item b len ->w2n ws<=w2n b/\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> &_)|S];[lia|].
pose proof Cache as(_&_&_&Gap&Ready).
pose proof(YtY s bs item Ready b len S);lia.
- exact(proj2(proj2(Yk3 s bs ws item Low Cache b len Seg))). }
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(Yiz s s bs hp ws item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- split.
+intros b len S;destruct(Span b len S);pose proof(YlR bs ltac:(lia));left;lia.
+split.
*intros b len S;destruct(Span b len S);right;lia.
*exists hp,old,fresh,warm;split.
{ exact(YqZ s s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base&Width&Stride&Rep) &Away).
destruct(Ycw s hp _ _ _ _ Rep Base Stride c k T)as(B&Min&End).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.
Lemma Yg02 {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo ws item:YbX s bs ws item ->sourceBase<=w2n ws ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->Yks pl bs msg item/\~Yfzz s bs pl rows n bo arr tx log buf address msg fence first lo item.
Proof.
intros Cache Low PW BM.
assert(R:forall b len,YZ item b len ->w2n pl+64<=w2n b/\w2n b+len<=w2n bs).
{ intros b len Seg.
pose proof(Yk3 s bs ws item Low Cache b len(or_intror Seg))as(_&_&End).
pose proof Cache as(_&_&_&Gap&Ready).
pose proof(YtY s bs item Ready b len Seg);lia. }
split;[intros b len S;left;exact(R b len S)|].
intros(_&_&_&_&_&c&k&_&_&_&_&_&_&Seg&Late&_).
specialize(R c k Seg);lia.
Qed.
Local Opaque evaluate Yh guestAst.
End QbNb.
Module QbNc.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaWw QaWv QaWP QaWO QpC QaWN QaS Qae QZ.
Import QaWx QaP Qzl QaVK.
Open Scope N_scope.
 
Definition Yg03 {F}(s:state 64 F)ws bs lo hi bound kinds live child:=memory s(ws+n2w 24)%w=panSem.Word child/\
N.max(w2n ws+40)(w2n bound)<=w2n(bs:word 64) /\
Yn7 s bound lo hi kinds live/\
YNm 0(w2n ws+40)kinds live/\
YgI live child/\hi<=w2n ws.
Definition Yg04(ws:word 64)lo hi kinds live:footprint:=fun a=>a=(ws+n2w 24)%w \/cells(YlK kinds live)a \/cells(YLA lo hi kinds live)a.
Lemma Yg05 {F}(s t:state 64 F)ws bs lo hi bound kinds live child:Yg03 s ws bs lo hi bound kinds live child ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->YaJ(w2n bs)(globals t) ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->
(forall a,Yg04 ws lo hi kinds live a ->memory t a=memory s a) ->Ys4 t ws bs lo hi.
Proof.
intros(Root&Fit& (Blocks&Graph&Values) &Sep&In&End)B Alloc W Keep.
refine(Ycpi t ws bs bound kinds live child lo hi B Alloc W _ Fit _ Sep In End).
- rewrite Keep;[exact Root|now left].
- split;[exact Blocks|split].
+apply(holds_local _(memory s) (memory t));[intros a C;apply Keep;right;left;exact C|exact Graph].
+apply(holds_local _(memory s) (memory t));[intros a C;apply Keep;right;right;exact C|exact Values].
Qed.
Import QfD Qw0 Qoi.
Lemma Yg06 {F}(s:state 64 F)ws bs lo hi bound kinds live child a:Yg03 s ws bs lo hi bound kinds live child ->Yg04 ws lo hi kinds live a ->w2n a=w2n ws+24 \/ (w2n ws+40<=w2n a/\w2n a+8<=w2n bound).
Proof.
intros(_&Fit& ((Layout&_) &_) &Sep&_)Cell.
pose proof(w2n_lt bs)as Max.
assert(Lower:forall node,live node ->w2n ws+40<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[Ydr]in Bad;lia. }
destruct Cell as[->|Fields];[left;apply Yq;lia|right].
destruct Fields as[(node&In& [->|Edge])|(node&off&In&At&Either)].
- specialize(Layout node In);specialize(Lower node In);destruct(kinds node);cbn[Ydr]in Layout;lia.
- specialize(Layout node In);specialize(Lower node In).
destruct(kinds node);cbn[Ydr]in Layout;try contradiction.
+subst a;rewrite Yq by lia;lia.
+destruct Edge as(i&Small& ->);unfold slot_address;rewrite Yq by lia;lia.
- specialize(Layout node In);specialize(Lower node In).
assert(B:off+16<=Ydr(kinds node)).
{ destruct(kinds node);cbn[YS6]in At;try discriminate At;injection At as<-;cbn[Ydr];lia. }
destruct Either as[->| ->];rewrite Yq by lia;lia.
Qed.
End QbNc.
Module QbNd.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QfS QY QaH QaQ QaNK QbQ Qam QA3 Qag Qlk Qcd QaB.
Definition Yg07:record_table:={|record_offset:=32;record_key_size:=32;record_stride:=32;record_half:=32|}.
Definition Yg08:=Seq(Yls(strlit "bs")80)YBc.
Definition Yg09:=DecCall(strlit "t")One(strlit "htab_new")(YGU 32 32)
(Seq(YbnO(strlit "ws")Yg07)Yg08).
Example world_cache_initializer:YcQZ=Seq(Store(YQQ(strlit "ws")(n2w 24))(Var Local(strlit "root")))Yg09.
Proof. reflexivity. Qed.
Theorem Yg0A {F}(s t:state 64 F)ws tab ret:mapped s ->Yo s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->evaluate(Yg09,s)=(Some(panSem.Return ret),t) ->exists block final base,mapped block/\YAF block ws tab base Yg07/\
Yo block base/\aligned 3 base/\w2n base<=w2n Yz/\
evaluate(Yg08,block)=(Some(panSem.Return ret),final) /\Yl t=Yl final.
Proof.
intros M H Al Low Hi Ws Old Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&Args&Look&New&Body& ->).
cbn[YGU extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Y2j entry mid tab 32 32 32 v M H Low Hi Al ltac:(vm_compute;reflexivity)eq_refl eq_refl New)as(-> &base&Created).
lazymatch type of Body with evaluate(_,?en)=_=>set(st:=en)in*end.
destruct(YaD(YbnO(strlit "ws")Yg07)Yg08 st last ret eq_refl Body)as(block&Store&Rest).
assert(Name:FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws));rewrite(Yar _ _ world_state_unchanged_by_tables(Yi guestFn_htab_new,entry)(proj1 M)eq_refl _ _ New);exact Ws. }
destruct(YbnP st block ws(strlit "ws")tab base 40 Yg07 Name(YaS _ _ _)ltac:(reflexivity)Old Created Store)as(Layout&Gl&_).
exists block,last,base;split;[exact(YQ _ st _ _ Store(YQ _ entry _ _ New M))|];split;[exact Layout|split;[unfold Yo;rewrite Gl;exact(proj1 Created)|]].
split;[exact(proj1(proj2 Created))|split;[exact(proj2(proj1(proj2(proj2 Created))))|auto]].
Qed.
Import Qdl.
Theorem Yg0B {F}(s t:state 64 F)ws tab ret:mapped s ->Yo s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->evaluate(Yg09,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) /\YAF t ws tab bs Yg07.
Proof.
intros M H Al Low Hi W Old Run.
destruct(Yg0A s t ws tab ret M H Al Low Hi W Old Run)as(block&final&bs&Mb& ((D&Slot) &Gap&Empty) &Ptr&A&Cap&Rest&Exit).
destruct(YaD(Yls(strlit "bs")80)YBc block final ret eq_refl Rest)as(b&Alloc&Fields).
destruct(Ysx block b _ 80 bs(proj1 Mb)Ptr Cap eq_refl Alloc)as(_&_&_&G).
assert(OldWords:forall a,w2n a+8<=w2n bs ->memory t a=memory block a).
{ intros a Range;change(memory(Yl t)a=memory block a);rewrite Exit.
apply(YcQW(strlit "bs")80 YBc ltac:(discriminate)eq_refl YbnK block final a ret Mb);[exists bs;auto|exact Rest]. }
exists bs;split.
- change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs));rewrite Exit;change(FLOOKUP(globals final)(strlit "bs")=Some(ValWord bs)).
rewrite(Yar _ _ block_state_unchanged_by_tables(YBc,b)(proj1(YQ _ _ _ _ Alloc Mb))initialized_block_key_frame _ _ Fields);change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs));rewrite G,FLOOKUP_UPDATE;reflexivity.
- split;[rewrite(Yar _ _ world_state_unchanged_by_tables(Yg09,s)(proj1 M)eq_refl _ _ Run);exact W|].
assert(Dom:memaddrs t=memaddrs block).
{ change(memaddrs(Yl t)=memaddrs block);rewrite Exit;exact(proj1(evaluate_invariants _ _ _ _ Rest)). }
split;[split;[now rewrite Dom|unfold Yj in*;rewrite OldWords;[exact Slot|change(w2n(ws+n2w 32)%w+8<=w2n bs);rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
split;[exact Gap|apply(YNJ block t bs bs tab _ _ _ Empty(N.le_refl _)Dom)].
intros off Fit;unfold Yj;apply OldWords;rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
Qed.
End QbNd.
Module QXg.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QbH QaB QbNc QT Qag QU QaL QfS QQ QaVd QaNO QaS QaWO QDy Qne QaWR Qae Qau Qad QaWu QbNd QaWy QaWQ.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yg0C {F}(s:state 64 F)ws bs lo hi:=exists tab bound kinds live child,memory s(ws+n2w 32)%w=panSem.Word tab/\w2n tab+88<=w2n bs/\
w2n bound<=w2n tab/\Yg03 s ws bs lo hi bound kinds live child.
Theorem Yg0D {F}(s t:state 64 F)
(ws fp sp db hash descriptors:word 64)n lo hi ret:mapped s ->YaK s ws fp sp ->Ybz ws fp sp ->YwD s db descriptors n lo hi ->w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yg0C t ws bs lo hi.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(YcoK s t ws db hash descriptors n lo hi ret
M(proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)as(en&decoded&value&post&closed&_&DB&H&Owned&Decode&Map&Frame&Room&Ws&DbCell&LocalRoot&MapPost&Mem&G&Finish&FinalMem&FinalG).
set(base:=Yab ws(n2w 40))in*.
destruct(Frame fp sp Arena Order)as(Old&Ord).
destruct(Ycpf en decoded base fp sp db hash descriptors n lo hi value
Map Old Ord Owned ltac:(lia)ltac:(lia)DB H Decode)as(bound&kinds&live&root& -> &Alloc&Forest&Sep&In).
assert(W:YaJ(w2n ws+40)(globals post)).
{ rewrite G.
destruct(YcQj en decoded base fp sp _ Map Old Ord Decode)as(top&Ptr&Grow&Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:YaJ(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:Ya post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed&Check).
rewrite(Yar _ _ Closed(Yi guestFn_decode_witness_to_mpt,en)
(proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:Yn7 post bound lo hi kinds live)by(unfold Yn7;rewrite Mem;exact Forest).
destruct(YcoE post closed bound ws root(w2n base)lo hi kinds live ret
MapPost A W Where Post Room Graph Sep Finish)as(Stored&FinalForest&Keeps).
assert(Floor:YaJ(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h&Heap&WH&Limit);destruct A as(h' &OldHeap&Bound&_).
rewrite Heap in OldHeap;injection OldHeap as<-.
exists h;split;[exact Heap|lia]. }
destruct(Ycpl post closed _ ret MapPost Floor Finish)as(bs&Bs&Older&Backed).
destruct(Yv9 _ YcQy(Yi guestFn_decode_witness_to_mpt)eq_refl en decoded _ Map(ex_intro _ _(ex_intro _ fp(ex_intro _ sp(conj Old Ord))))Decode Logic.I)as(tab&f&p&AP&O).
destruct O as(TabLow&TabMax&_&_&_&Al&_).
destruct Floor as(front&HTab&Fit&_);rewrite G,(proj1 AP)in HTab;injection HTab as<-.
rewrite world_cache_initializer in Finish.
destruct(YaD(Store(YQQ(strlit "ws")(n2w 24))(Var Local(strlit "root")))Yg09 post closed ret eq_refl Finish)as(store&First&Rest).
destruct(Ybl _ _ _ _ First)as(_&Gl).
destruct(Yg0B store closed ws tab ret(YQ _ _ _ _ First MapPost)ltac:(unfold Yo;rewrite Gl,G;exact(proj1 AP))Al TabLow TabMax ltac:(rewrite Gl;exact Where)ltac:(lia)Rest)as(block&B&_& (_&Slot) &Gap&_).
rewrite Bs in B;injection B as<-.
exists bs;split;[rewrite FinalG;exact Bs|].
exists tab,bound,kinds,live,root.
split;[rewrite FinalMem;exact Slot|split;[exact Gap|split;[lia|]]].
split;[rewrite FinalMem;exact Stored|split;[exact Older|split]].
- unfold Yn7;rewrite FinalMem;exact FinalForest.
- split;[|exact(conj In Cap)].
intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
Qed.
End QXg.
Module QbNe.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXg QcX QRm QT QU QaZ QQ QaVd QfC QN Qae Qay Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Definition witness_root_body:=Yi guestFn_decode_witness_to_mpt.
Theorem Yg0E {F}(s t:state 64 F)
(hp db descriptors:word 64)n lo hi:mapped s ->Y8 s ->Yo s hp ->w2n hp<=w2n Yz ->hi<=w2n hp ->w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->YwD s db descriptors n lo hi ->evaluate(discard "state_init"YGK,s)=(None,t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yg0C t hp bs lo hi.
Proof.
intros M(base&fp&sp&Arena&Ord)Hp Top Hi Descs Db Owner Run.
assert(base=hp)by(pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(YbE _ _ _ _ _ Run Logic.I)as(args&pc&ls&rt&val&u&Args&Look&Call&_& ->).
pose proof Args as ActualArgs.
cbn[YGK extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval s(Ykh(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(Yg4 _ _ _ H)as(hash& ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(Yg0D entry u hp fp sp db hash descriptors n lo hi val
M Arena Ord Owner Descs Hi eq_refl eq_refl Call).
Qed.
End QbNe.
Module QbNf.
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
Import QXg QbNe QaWx QY QU QaNJ QaNI Qbc QZ Qbi QaZ QQ QaW9 Qgb QJ QfC QaW8 QN QaW5 QaW2 QaX0 QaNB Qae QaVM Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:YsD s low st pad out ->exists hp,Yo s hp/\sourceBase<=w2n hp<=w2n Yz/\low<=w2n hp/\w2n hp mod 8=0.
Proof.
intros((hp&fp&sp& (Hp&_) &Base&_&_&_&_&Al&_) & (q&Q&Floor&Top) &_).
rewrite Hp in Q;injection Q as<-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.
Theorem Yg0F {F}(s u:state 64 F)
(si descriptors st pad out:word 64)n m lo hi high p:mapped s ->YsD s high st pad out ->Ya s(strlit "si")si ->Yj s si 40=panSem.Word descriptors ->Yj s si 48=panSem.Word(n2w n) ->Yj s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->YF6 s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high ->
(0<n ->w2n si+96<=w2n descriptors) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(YcQG(strlit "nodedb"))s p u ->Yd4 p=true ->exists finish ws bs,reached YcR0 finish p u/\code finish=Yh/\
FLOOKUP(globals finish)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals finish)(strlit "ws")=Some(ValWord ws) /\Yg0C finish ws bs lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab&Tab&TabRange&High&Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG&PadG&OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Marker At)as(pc&ls&rt&val&t&Entry&Run&R1).
destruct(Ycn3 s t si descriptors tab st pad out 40 n lo hi pc ls rt val
M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> &Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in*end.
destruct(YcQT s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)as(Mb&Wb&Frame&Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Frame;[exact Code| |];rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase&Base&CodeRange&CodeHigh&CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB&PadB&OutB).
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Marker R1)as(pc2&ls2&rt2&codevalue&t2&Entry2&Run2&R2).
pose proof(Ycn4 b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2
codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap
ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in*end.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Run2 Mb).
pose proof(YcQS b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp&Hp&HpRange&HpHigh&_).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yat;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaS. }
rewrite state_setup_shape in R2.
destruct(Ycmo(discard "state_init"YGK)YcR0 z p u
eq_refl(proj1 Mz)eq_refl R2 Marker)as(finish&Init&Rest).
destruct(Yg0E z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(bs&Bs&Bound).
destruct(Ycpn z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en&last&hash&root&_&_&_&_&_&_&block&Forest&_).
destruct(Ycpj finish hp block lo hi Forest)as(_&_&_&_&Ws&_).
exists finish,hp,bs;exact(conj Rest(conj(proj1(YQ _ _ _ _ Init Mz))(conj Bs(conj Ws Bound)))).
Qed.
End QbNf.
Module QbNg.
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
Import QXg QbNf QY QaNI QaVD Qan QZ Qaj Qa7 Qbi Qbj QaVf QQ QJ QN QaW4 QaVl QaVm QaW6 Qano QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Theorem Yg0G input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yeo u ->exists ws bs lo hi,88<=lo/\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\Yg0C u ws bs lo hi.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd4 Yeo=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjv HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ydus input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YcmI b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YsD v(w2n fin)Yc9 Yc8 out)by(unfold YsD;change(YsD b(w2n fin)Yc9 Yc8 out);unfold YsD;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmK v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycmw h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycm6 b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(Yg0F db u si arr Yc9 Yc8 out
count m lo(w2n si) (w2n fin)Yeo
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder
As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(finish&ws&bs&Route&Code&Bs&Ws&Bound).
pose proof(Ycmz finish u Code Route)as Equal;subst finish.
exists ws,bs,lo,(w2n si);split;[|exact(conj Bs(conj Ws Bound))].
eapply N.le_trans;[|exact Lo];vm_compute;discriminate.
Qed.
End QbNg.
Module QhH.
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
Import QXg QbNc QbNg Qcf Qaj QfB Qd9 QaX QQ Qab QaZ1 QJ Qah QaWO QcD QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Definition Ycf {F}(s:state 64 F)ws bs:=exists lo hi,88<=lo/\Yg0C s ws bs lo hi.
Theorem Yg0H input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->forall ws bs,FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) ->Ycf h ws bs.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D). }
destruct header_scan_checked as(U&Check&Read).
destruct(YeG _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(Yf7 _(@Yhb _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
intros ws bs W B;rewrite Gl in W,B.
destruct(Yg0G input ctxt s0 k st D Origin)as(w&b&lo&hi&Low&Name&Ptr&Bound).
rewrite W in Ptr;injection Ptr as<-;rewrite B in Name;injection Name as<-.
exists lo,hi;split;[exact Low|].
unfold Yg0C,Yg03,QaWO.Yn7 in*;rewrite Mem;exact Bound.
Qed.
End QhH.
Module Qyq.
Import Qb9H.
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
Import Qjh QaA Qij QcI Qjp QB0 QbEm QbNY QbNG QgK Qar QY QT Qag QUe QayV QayU Qxq Qr8 QaJ QaF Qt6 QaD QgB Qaww QoT Qd6 Qyh QQ QmQ Qaf Qc2 QJ Qb8 Q8D Qbh QaI QN Qaq Qas QG QcF QbNa Qae QbNb QhH QbNc QaWx.
Open Scope N_scope.
 
Definition storage_layout {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:=exists ws item L,Yba start ws/\w2n pl+64<=w2n ws/\
Ycf s ws bs/\Yks pl bs msg item/\
YbG s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YgC bs pl bo tx log msg fence L item/\
Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L.
Definition Yg0I {F}(s:state 64 F)bs tx(pl:word 64) :=forall ev,YF s ev ->exists cm target,w2n pl<=w2n cm/\w2n cm+40<=scratchStart/\
Yj s ev 112=Word cm/\Yj s cm 32=Word target/\
(w2n target+20<=w2n bs \/Yd6 s bs tx target).
Lemma Yg0J {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ws item:YbX s bs ws item ->Yba start ws ->Ycf s ws bs ->w2n pl+64<=w2n ws ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+32<=w2n pl ->Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros C W Placed PW K Early Tables Live PL BL LT LB BF.
pose proof Tables as(hp&old&fresh&warm&_&_&_&BT&TF&FM&_).
assert(S:sourceBase<=w2n ws)by(eapply N.le_trans;[|exact(proj1 W)];vm_compute;discriminate).
destruct(Yg02 s bs pl rows n bo arr tx log buf address msg fence first lo ws item C S PW ltac:(lia))as(Loc&No).
destruct(Yg00 s bs pl rows n bo arr tx log buf address msg fence first lo item Live PL BL LT LB BF Loc No)as(L&Rows&Gap).
exists ws,item,L;refine(conj W(conj PW(conj Placed(conj Loc(conj _(conj Gap Rows)))))).
refine(Yg01 start s bs pl rows n bo arr tx log _ msg fence first ws item C S W _ Tables kb K).
intros q E;change(FLOOKUP(globals s)Yef=Some(ValWord q))in E;rewrite K in E;injection E as<-;lia.
Qed.
End Qyq.
Module Qty.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr8 Qea Qb83 Qyq Qar QgB QdC QaQ QlH.
Open Scope N_scope.
Definition Yf9 {F}(s:state 64 F)tx:Prop:=Yf1 s tx(Build_record_table 24 52 56 32) /\
Yf1 s tx(Build_record_table 56 20 24 8).
Lemma Y4d {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo L:Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L ->YdR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yb1 s tx ->Yf9 s tx ->Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(prior&
(rn&Count&_& (hp&outer&registry&_&_&_&Dir&_) &_&_&Hist&_) &_)
(Tables&Cache&Ix)Order(Storage&Created).
destruct Dir as(_& (_&Field) &_&_&Heap&_&Log&_& (Outer&_) &_).
split;[refine(conj Tables(conj Ix(conj Order _)))|exact Log].
destruct Cache as(hc&codeRow&Hc& (_&Code) &LinkedCode&_).
destruct(proj1 Ix)as(ha&readRow&Ha& (_&Read) &LinkedRead&_).
intros spec In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
1:exists ha,readRow;exact(conj Ha(conj Read LinkedRead)).
2:exact Storage.
2:exists hp,outer;exact(conj Heap(conj Field Outer)).
2:exists hc,codeRow;exact(conj Hc(conj Code LinkedCode)).
3:exact Created.
all:match goal with|-Yf1 _ _(Build_record_table ?off _ _ _)=>destruct(Hist hp rn Heap Count off ltac:(cbn;auto))as(row&Cell&Live&_);exists hp,row;exact(conj Heap(conj Cell Live))end.
Qed.
Lemma Y7y {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YdR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YrE msg tx s ->Yf9 s tx ->Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(ws&item&L&_&_&_&_&_&_&Rows)Ix(_&Order)Links.
exact(Y4d s bs pl rows n bo arr tx log buf address msg fence first lo L Rows Ix Order Links).
Qed.
End Qty.
Module QbNh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhN Qx7 QY QT QU Qap QaF QaN QQ QP7 Qbl QpY QN QeU QcY QhO QAs Qam Ql4.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yg0K(ev a:word 64):Prop:=a<>(ev+n2w 16)%w/\ (w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).
Lemma Yg0L {F}(s t:state 64 F)key f args ev cost:YrO f=Some cost ->mapped s ->YH ev ->YF s ev ->YxF s t key f args ->YF t ev/\forall a,Yg0K ev a ->memory t a=memory s a.
Proof.
intros Check M Fm Ev(vs&b&ls&sh&rv&z&Args&Look&Run& ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YrO in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as<-.
assert(Fn:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yj en ev 16)as[sp]eqn:S.
assert(R:eval en(Ygp 16)=Some(ValWord sp))by(apply(YeI en ev 16 sp Ev);[apply(Ycg en ev 16 M Fm);lia|exact S]).
destruct(YEH en z ev sp rv Ev R Run)as(G&_&Other).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a(Diff&_);exact(Other a Diff).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as<-|discriminate Check].
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwL(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G&Mem).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a(_&Out);apply Mem;lia.
Qed.
Fixpoint paid_chain(n:nat)(p:prog 64):option(prog 64):=match n,p with|O,_=>Some p|S k,DecCall _ _ name _ q=>match YrO name with|Some _=>paid_chain k q|None=>None end|_,_=>None end.
Lemma Yg0M {F} ev name tgt(u:state 64 F)n:forall p tail s bound,paid_chain n p=Some tail ->caller_path Yb0 tgt u p s ->mapped s ->YH ev ->YF s ev ->
(bound=true ->Ya s name(ev+n2w 240)%w) ->exists z,caller_path Yb0 tgt u tail z/\mapped z/\YF z ev/\
(forall a,Yg0K ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>destruct(YrO f)as[cost|]eqn:Price;[|discriminate Cut];destruct(Yb53 _ _ _ _ _ _ _ _ _ eq_refl Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);set(y:=set_var key val(set_locals(locals s)mid))in*;assert(Bind:YxF s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);destruct(Yg0L s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);pose proof(YdFk name s y ev bound key f args M Ev Bind Prev)as Track;destruct(IH q tail y(YdFj name bound key f)Cut Next(YQ _ _ _ _ Run M)Fr Ey Track)as(z&PathZ&Mz&Ez&KeepZ&KeyZ);exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]end.
Qed.
End QbNh.
Module Q7E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe Qd0 QDf QY QT QU Q2Q QOn QJc QEe QaC Qeq QJ Qac Qah QN Ql3.
Open Scope N_scope.
Definition YTF:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition to_target:exp 64:=Var Local(strlit "to").
Lemma Yg0N {F}(s:state 64 F)args vs p ls rt:
(List.nth_error args 3=Some YTF \/List.nth_error args 3=Some to_target) ->List.nth_error args 4=Some to_target ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yh(strlit "generic_call")vs=Some(p,(ls,rt)) ->exists sender recipient,FLOOKUP ls(strlit "caller")=Some(ValWord sender) /\
FLOOKUP ls(strlit "to")=Some(ValWord recipient) /\
Ya s(strlit "to")recipient/\
(sender=recipient \/forall msg,Ya s(strlit "msg")msg ->Yj s msg 32=panSem.Word sender).
Proof.
intros Third Fourth Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFW in Types.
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
inversion tail15;subst. injection L as<- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(Qd0.mmap_nth _ _ _ _ _ Eval Fourth)as(rv& [= <-] &To).
split;[exact To|].
destruct Third as[At|At];destruct(Qd0.mmap_nth _ _ _ _ _ Eval At)as(sv& [= <-] &From).
- right;intros msg M.
unfold YTF in From;cbn[eval]in From;rewrite(Ybe _ _ _ _ M)in From.
cbn[ValWord mem_load mem_load_f]in From.
destruct(classical_dec _)in From;destruct(is_wf_shape _ _)in From;try discriminate From.
injection From as H;exact H.
- left;rewrite To in From;now injection From.
Qed.
Lemma Yg0O {F} k sh f args q(s t:state 64 F):evaluate(DecCall k sh f args q,s)=(None,t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(None,last) /\t=YcQ s last k/\
(forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|split;[reflexivity|]]].
intros key N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yg0P {F} root(start s t:state 64 F)k sh a q:code s=Yh ->reached root start(DecCall k sh(strlit "sat_word")a q)s ->evaluate(DecCall k sh(strlit "sat_word")a q,s)=(None,t) ->exists en last,reached root start q en/\Yy en=Yy s/\code en=Yh/\evaluate(q,en)=(None,last) /\t=YcQ s last k/\
(forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
intros C R Run.
destruct(Yg0O _ _ _ _ _ _ _ Run)as(en&last&Child&Rq& -> &Slots).
assert(Rd:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
assert(MC:Yy en=Yy s/\code en=Yh).
{ inversion Child;subst;[split;[reflexivity|exact C]|].
destruct(YAc s u(strlit "sat_word")a body ls _ _ Rd C H7 H8)as(Mz&Gz).
split;[transitivity(Yy u);[reflexivity|unfold Yy;rewrite Mz,Gz;reflexivity]
|transitivity(code u);[reflexivity|rewrite(evaluate_code_invariant _ _ _ _ H8);exact C]]. }
exists en,last;split;[exact(reached_child _ _ _ _ _ _ R Child)|split;[exact(proj1 MC)|split;[exact(proj2 MC)|split;[exact Rq|exact(conj eq_refl Slots)]]]].
Qed.
Definition YEx {F}(u en:state 64 F):Prop:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\
Ya u(strlit "to")recipient/\
(sender=recipient \/forall msg,Ya u(strlit "msg")msg ->Yj u msg 32=panSem.Word sender).
Definition Yg0Q(pay:prog 64):Prop:=pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\
dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")(dc_a(dc_q pay))(dc_q(dc_q pay)) /\
dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\
dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\
dc_q(dc_q(dc_q(dc_q pay)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q pay))))).
Lemma Yg0R {F} pay root(start u m:state 64 F):
(pay=cc_pay \/pay=Yu1) ->code u=Yh ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yi guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEx u en.
Proof.
intros Pay C R Run.
assert(Sh:Yg0Q pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yg0P _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yg0P _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
rewrite E3 in R2,Run2;destruct(Yg0P _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& -> &Slots3).
rewrite E4 in R3,Run3;destruct(Yg0P _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& -> &Slots4).
rewrite E5 in R4,Run4.
destruct(Ydio _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply Yaoc in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy e4=Yy u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YTF \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yg0N _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
rewrite !YfZO by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
End Q7E.
Module QbNi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbNh Q7E Qx7 QY Q6h QT QU Qjn QZ Qap QaF Qf1 QaN QQ QjI Qbl QN QcY QhO QAs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition after_message op:=match Yoy op with Dec _ _ _ q=>q|p=>p end.
Definition after_target op:=match after_message op with Dec _ _ _ q=>q|p=>p end.
Lemma paid_scan op:(op=241 \/op=242) ->paid_chain 8(Yi(YaA op))=Some(Yoy op) /\
scanned_to(YgV op)8(Yi(YaA op))false=true/\
Yoy op=Dec(strlit "msg")One(Ygp 112)(after_message op) /\
spine_keeps(strlit "msg")Yb0(after_message op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.
Lemma Yg0S:spine_keeps(strlit "to")Yb0(after_message 241)=true/\
after_message 242=Dec(strlit "to")One YTF(after_target 242) /\
spine_keeps(strlit "to")Yb0(after_target 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yg0T ev:YH ev ->Yg0K ev(ev+n2w 112)%w.
Proof.
intros(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia.
- left;rewrite Yq by lia;lia.
Qed.
Definition Yg0U {F}(h u:state 64 F)ev:Prop:=exists pm to,Yj h ev 112=panSem.Word pm/\Ya u(strlit "msg")pm/\
Ya u(strlit "to")to/\
(to=(ev+n2w 240)%w \/(Yg0K ev(pm+n2w 32)%w ->Yj h pm 32=panSem.Word to)).
Theorem Yg0V {F}(h u:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->caller_path Yb0 tgt u(Yi(YaA op))h ->Yg0U h u ev.
Proof.
intros Op M Fr Ev Path.
destruct(paid_scan op Op)as(Cut&Scan&Sh&KeepMsg).
destruct(Yg0M ev(YgV op)tgt u 8 _ _ h false Cut Path M Fr Ev ltac:(discriminate))as(z&Here&Mz&Ez&Keep&Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(YUS _ _ _ _ _ _ _ _ Here eq_refl)as(v&Read&Rest).
destruct(Yj h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yj z ev 112=panSem.Word pm)by(unfold Yj;rewrite Keep by exact(Yg0T ev Fr);exact Ptr).
rewrite(YeI z ev 112 pm Ez(Ycg z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as<-.
assert(Msg:Ya u(strlit "msg")pm)by(unfold Ya;rewrite(YelY _ _ _ _ _ _ Rest KeepMsg);apply YfS5).
destruct Yg0S as(KeepCall&Code&KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _(or_introl eq_refl)))).
unfold Ya;rewrite(YelY _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(YUS _ _ _ _ _ _ _ _ Rest eq_refl)as(rv&ReadTo&Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in*.
assert(Key:Ya x(strlit "msg")pm)by apply YfS5.
unfold YTF in ReadTo;cbn[eval]in ReadTo;rewrite(Ybe _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as<-.
destruct(Yj z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _(or_intror _)))).
+unfold Ya;rewrite(YelY _ _ _ _ _ _ Tail KeepCode),YfS5.
change(Some(Val(Yj z pm 32))=Some(ValWord to));now rewrite At.
+intro Safe;unfold Yj in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End QbNi.
Module Qey.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEy Qts Qb7 QxR Qa7 Qbi QeL QaT Qc9 Qag QG Qaf QJ QQ QT QN Qaz Qbv QaD QeH Qav Qaj QaI Qad QdG QmZ QdC Qm5 QY QgK Qa6 QcE.
Open Scope N_scope.
Local Opaque evaluate.
Example prologue_requires_initialization:Yfc Yd4 ProofBatch0087.Qts.Y1D ProofBatch0087.Qts.Yfjn prologue=false.
Proof. vm_compute;reflexivity. Qed.
Import Qer.
End Qey.
Module QPB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEy Qey QgK QeH QY QT Qag Qc7 QU Qav QcR Qap Qbg QaT QaF Qaj Q95 Qa7 Qm5 QaD QxR Qb7 Qbi QQ QbS Qa6 Qn5 Qab Qai Qbl Qc9 QdT Qj8 QdG Q4w QzQ QAZ Qaf Qao Qts QJ Qaa QN QdC QG Qaz Qbv QQd.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydch en caller site args msg(proj1 M)At Here(YW1 en ev msg E(Ycg en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydcc en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqt caller _ _ from(Ybe _ _ _ _ Msg)A)
|exact(Ydqt caller _ _ to(Ybe _ _ _ _ Msg)B)].
Qed.
 
Definition Yg0W {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,Ybv en bs pl rows n bo arr tx log builder anchor fence first/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
Yj en msg 16=panSem.Word sender/\Yj en msg 32=panSem.Word recipient/\
YcL bs sender/\YcL bs recipient.
Theorem Yg0X input ctxt s0 k lower en r fin ev msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Yg0W en msg ->forall a,scratchStart<=w2n a ->Yd8(w2n a)(globals en) ->YwM en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&Live&Journal&From&To&SR&RR)a High Cursor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Qey.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:YST move m a).
{ intros u y rv Seen Exit;pose proof(Yn _ _ _ _ _ _ Move Seen)as Read.
exact(Yfvi input ctxt s0 k en u y rv a lower D U P(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Cursor Exit). }
exact(proj2(Yfvg input ctxt s0 k m t v lower a block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)High Witness)).
Qed.
End QPB.
Module QbNj.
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
Local Opaque Yh evaluate.
Import Qas Qxq Qt6 QtH Qbc QaH QkZ QY.
 
Definition Yg0Y {F}(s:state 64 F)log address p:Prop:=
(exists nodes next i width,Yan s address 40 nodes/\Yan s address 64 next/\
Yan s address 0 width/\0<w2n i<w2n next/\Yft s nodes i 24(width*n2w 8)%w/\Yft s nodes i 8 p) \/
(exists count i,FLOOKUP(globals s)journal_key=Some(ValWord count) /\w2n i<w2n count/\
(Yj s(Yg2 log i)0=Word p \/
(Yj s(Yg2 log i)0=Word address/\Yj s(Yg2 log i)16<>Word(n2w 0) /\
Yj s(Yg2 log i)24=Word p))).
Lemma Yg0Z(all:list table_instance)(P:word 64->Prop):exists selected,forall r,List.In r selected<->List.In r all/\P(Yx r).
Proof.
induction all as[|a rest(xs&Spec)].
- exists[];cbn;tauto.
- destruct(classic(P(Yx a)))as[A|A].
+exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] &J);tauto].
Qed.
Lemma Yg0a(rows:list table_instance)(P:word 64->Prop):exists small,(forall r,List.In r small ->List.In r rows) /\
forall p,Yf8 small p<->Yf8 rows p/\P p.
Proof.
destruct(Yg0Z rows P)as(xs&Spec).
exists xs;split;[intros r I;exact(proj1(proj1(Spec r)I))|].
intro p;split.
- intros(q&I&E&W);apply Spec in I as(J&K);split;[exists q;auto|now rewrite<-E].
- intros((q&I&E&W) &K);exists q;split;[apply Spec;split;[exact I|now rewrite E]|auto].
Qed.
Theorem Yg0b {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Yrx s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->exists small,Yrx s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small/\
forall p,Yf8 small p<->Yf8 prior p/\Yg0Y s log address p.
Proof.
intros(rn&L&N&Cap& (hp&outer&registry&Eq&Low&A&Tx&Ret&Keys&Inner) &Hist&Rt&O&Ext&Cv).
destruct(Yg0a registry(Yg0Y s log address))as(small&Sub&Spec).
assert(S:forall p,Yf8 small p<->Yf8 prior p/\Yg0Y s log address p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _(conj _(conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj(fun _=>iff_refl _) (conj Low(conj A(conj _(conj _(conj Keys _)))))).
+destruct Tx as(Ts&Slot&Base&Al&H&Max&J&C& (Tr&Bound&Good&Apart) &nodes&next&Ns&Nx&Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
*split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
*exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|left].
destruct Tr as((_&_&_&_&_&_&_&_&pos&nxt&live&slots& (_&_&_&_&_&Width&_) &_) &_).
rewrite<-A;exists nodes,next,i,(n2w(Yau outer));auto 9.
+intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p&P&Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|right]].
exists rn,i;split;[exact N|split;[exact I|right;rewrite<-A;auto]].
+intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t&k&v&T&K&V&Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|right;right].
apply S;split;[exact H|right;exists rn,i;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QbNj.
Module QbNk.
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
Local Opaque Yh evaluate.
Import Qas Qxq Qt6 QtH Qbc QaH QkZ QY QbNj Qb9.
 
Theorem Yg0c {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other:Yrx s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->Yrx s bs pl rows n bo arr tx floor log kbuf address builder msg fence first other ->exists small,Yrx s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small/\
forall p,Yf8 small p<->Yf8 prior p/\Yf8 other p.
Proof.
intros(rn&L&N&Cap& (hp&outer&registry&Eq&Low&A&Tx&Ret&Keys&Inner) &Hist&Rt&O&Ext&Cv).
intros(rn2&L2&N2&_& (hp2&outer2&registry2&Eq2&_&A2&Tx2&Ret2&_) &Hist2&_).
rewrite N in N2;injection N2 as<-.
destruct Tx2 as(_&_&_&_&_&_&_&_& (Tr2&_) &nodes2&next2&Ns2&Nx2&Term2).
pose proof Tx as(_&_&_&_&_&_&_&_& (Tr1&_) &_).
destruct(Ya8 s hp hp2 outer outer2(proj1 Tr1) (proj1 Tr2)ltac:(congruence)).
destruct(Yg0a registry(Yf8 other))as(small&Sub&Spec).
assert(S:forall p,Yf8 small p<->Yf8 prior p/\Yf8 other p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _(conj _(conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj(fun _=>iff_refl _) (conj Low(conj A(conj _(conj _(conj Keys _)))))).
+destruct Tx as(Ts&Slot&Base&Al&H&Max&J&C& (Tr&Bound&Good&Apart) &nodes&next&Ns&Nx&Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
*split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
*exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|].
destruct Ns as[_ Ns],Ns2 as[_ Ns2],Nx as[_ Nx],Nx2 as[_ Nx2].
rewrite Ns in Ns2;injection Ns2 as<-.
rewrite Nx in Nx2;injection Nx2 as<-.
apply(proj1(Eq2 p));exact(Term2 i p I Tag Val).
+intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p&P&Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|]].
destruct(Ret2 i I Target Nonzero)as(q&Q&Reg2).
rewrite P in Q;injection Q as<-;apply Eq2;exact Reg2.
+intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t&k&v&T&K&V&Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|].
destruct(Hist2 i I)as(q&k2&v2&T2&_&_&Known2).
rewrite T in T2;injection T2 as<-.
destruct Known2 as[J|[J|J]];[now left|right;now left|right;right;apply S;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QbNk.
Module QbNl.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QakJ QyS Qmf Qbo.
Import alignment.
Import QakN QnW Qfq QgB QaI QdZ Qk9 Qce Qbl.
Import QRG QakZ Q7a QcX Qmt Qakb Qakc QJ QaC Qdr QTn QQ4 Qd3 QbK QTD QakK Qaka Q8b QRV Qd6 QeA QaP Qas Qhy QbDY QbDZ Qb8L Qb81 QbP Q62 Qwc Qar QbF QmA QfJ Qea Qvv.
Definition Yg0d {F}(s:state 64 F)ev(fence:word 64):=Yj s ev 216=Word(n2w 0) \/w2n fence<=w2n(theWord(Yj s ev 144)).
Lemma Yg0e {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoJ,s)=(None,t) ->Yg0d s ev fence ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\
Yg0d t ev fence.
Proof.
intros M Fr(Stack&Ix)Valid Run Floor;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YAV s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_&_&FM&MF&FH&_).
assert(Sep:forall a,w2n a+8<=w2n fence ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply Yqj;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n hp<=scratchStart)in Hi;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep).
split;[intros a Bound;apply Keep,Sep;lia|rewrite Gl;split;[reflexivity|split;[auto|left;exact(Ydh4 s t ev(proj1 M)Ev Len Run)]]].
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YSQ s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(YdgB s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&Dst&_&_&Keep).
split;[intros a Bound;apply Keep;[left;lia|apply Sep;lia]|].
split;[now rewrite Keys,FLOOKUP_UPDATE|split;[intros[];now rewrite Keys,FLOOKUP_UPDATE|]].
right;rewrite Dst;change(w2n fence<=w2n hp);lia.
+destruct(Ydh2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2&old2&fresh2&warm2&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(Ptr2&_&Hi2&_).
unfold Yo in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as<-.
destruct(YaL YI YoJ s)as(k&W).
destruct(Ydg4 s t ev dst cap len k(proj1 M)Ev Len Cap(YSQ s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia)Run W)as(_&Keys&_&Keep).
assert(Lower:w2n fence<=w2n dst).
{ destruct Floor as[Zero|Ord];[rewrite Capacity in Zero;injection Zero as ->;change(w2n len<=0)in Within;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia|rewrite Dst in Ord;exact Ord]. }
split;[intros a B;apply Keep;[left;lia|apply(Sep a B);cbn;auto]|].
split;[apply Keys|split;[intro;apply Keys|]].
right;unfold Yj;rewrite Keep.
*unfold Yj in Dst;rewrite Dst;exact Lower.
*right;change(w2n hp<=scratchStart)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate.
Qed.
Import QaA Qaq.
Theorem Yg0f {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoJ,s)=(None,t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yg0d s ev fence ->G s ->G t/\Yg0d t ev fence.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor(Inv& (Warm&Fields) &Old).
destruct(Yg0e s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)as(Early&Accounts&Names&FT).
destruct(YfTT s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(_& (hp&old&fresh&warm&Lay&LK)).
destruct(YfTV s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(hs&top&Hs&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1 Lay)as(H&_&_&_&Tx&_&MF&_).
assert(hs=hp)by(unfold Yo in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split;[|exact FT].
split.
- exact(Yf2x s t bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv(proj1 Lay)Hst Al Span BG TG Accounts Names D B Early LK).
- pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
+split.
*apply(Yrv s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
*apply(YhK s t tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply Early;rewrite Yq by lia;lia.
+intros a E;rewrite<- (Old a E);apply Early.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[L _]];try rewrite Yq by lia;lia.
Qed.
Import QEL Qrq QxF Qbn QBr Qv3 QoF.
Theorem Yg0g {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yyj s ev bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yg0d s ev fence ->G s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow.
assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(Yg0f head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU&_).
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj(Yzh p)u t ev rec 1 r(Ydgo p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
apply(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t Mu D B);[| |exact Low|exact GU].
- intros k In;apply Keys;apply in_or_app;now right.
- exact(YbI(Yag true)_(Ybx _ 8)(Yzh p)ltac:(destruct Q as[->| ->];vm_compute;reflexivity)u t _(proj1 Mu)Push).
Qed.
End QbNl.
Module QbNm.
Import QaA.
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
Import QT QN QU Qak QpU QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE QeA Qbb QgA Qlk Qag Qa2 QeP QCW QaO QaZ QaL.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import QcS QaY Q9k Qom Qmk Qak QCW Qaw QcY QuW QZ Q8b Qfv Qad Qae QcJ QakJ QyS Qmf Qbo.
Import alignment.
Import QakN QnW Qfq QgB QaI QdZ Qk9 Qce Qbl.
Import QRG QakZ Q7a QcX Qmt Qakb Qakc QJ QaC Qdr QTn QQ4 Qd3 QbK QTD QakK Qaka Q8b QRV Qd6 QeA QaP Qas Qhy QbDY QbDZ Qb8L Qb81 QbP Q62 Qwc Qar QbF QmA QfJ Qea Qvv.
Import QoT QUG QbNl Qb8G Qrq QxF Qbn QhF Qb5 QU4 QBr Qv3 Qcp.
Theorem Yg0h {F}(head s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yyj u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yg0d u parent fence ->G u ->evaluate(YjF,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor(Inv&Ord)Run Flow.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YpG Yh0 _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(YpG YUW _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(YpG YpL _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydgq a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf7y a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YQ _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yg0d c parent fence).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YLS a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold Yg0d;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YeV u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u bound x Mem Dom Be Ra)(conj(YhF s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(Yf2b head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y
M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Ynw s u child msg Mem Links)Fc Roll)as(Ta&Oa&_).
pose proof(Yf2c head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
exact(Yg0g head c t Yz4 parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(or_introl eq_refl)Mc Fr Ic Vc Pl Bo FC GC End Flow).
Qed.
End QbNm.
Module QbNn.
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
Import QN QU Qap QQ QJ QZ QaF QaP QbX Qrq Qb5 QoT QnW QbK Qa2 Qv3 QQ3 QbU Qbt QbNm Qwc Qxb QoF QbP Qar.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem Yg0i {F}(head s u t:state 64 F)child parent previous rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->evaluate(YjF,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Run Flow.
pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(Yg0h head s u t child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Ch Fr Low Gap Parent M Name Active Buf(Ydh6 u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)View Pl Bo(or_introl(proj1 Su))Gu Run Flow).
Qed.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yso)(Yag true::YiF)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi6)(Yag true::YiF)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg0j(s t:state 64 F)hi:mapped s ->hi+32<dimword 64 ->Yw0 s scratchStart hi ->evaluate(Yso,s)=(None,t) ->G s ->G t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Ydfz s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply Yvb;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg0k(s t:state 64 F) (ev:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yi6,s)=(r,t) ->G s ->G t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
eapply Yvb;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply HK;lia|exact Gi].
Qed.
End Suffix.
Import Qpz QJv QmG QcJ QyS QxF Qy7 Qbn Qag Qcc Qpj QaF QbNl QBr QvL Q8W QY.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma Yg0l root(start s t:state 64 F)kind r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd5 s ->hi+32<dimword 64 ->
(forall p u o,(p=YjF \/p=Yld) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yw0 u scratchStart hi)) ->evaluate(Yi7,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi7 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\
(o=None ->Yw0 u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms YjF u o(or_introl eq_refl)Arm Pick OK)|apply(Arms Yld u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(Yg0j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t hi(YQ _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Ymv Yso ltac:(unfold Ymi;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem Yg0m root(start s t:state 64 F)kind ev r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd5 s ->YH ev ->YF s ev ->hi+32<dimword 64 ->
(forall p u o,(p=YjF \/p=Yld) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yw0 u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yd5,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Yg0l root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq Yi7 Yi6,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi7,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u ev).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yg0k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t ev _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
 
Theorem Yg0n root(start s u t:state 64 F)kind child parent previous rec r hi:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->YF u parent ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd5 u ->hi+32<dimword 64 ->
(forall p v,(p=YjF \/p=Yld) ->reached root start p u ->evaluate(p,u)=(None,v) ->Yw0 v scratchStart hi) ->
(forall c,reached root start Ydb u ->evaluate(Ydb,u)=(None,c) ->Good c/\Yee c parent previous bs pl rows n bo arr tx log builder msg fence first/\
parent_fields u c parent) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yd5,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Merge Flow Run.
apply(Yg0m root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- exact(Yg0i head s u v child parent previous rec o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Arm OK).
- unfold Yld in Arm,Site.
destruct(YpG Ydb Yue _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Arm OK)as(c&Succ&End).
destruct(Merge c(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Succ)as(Gc&Ic&Fields).
injection View as Mem Dom Be.
assert(Zero:Yj c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold YAi;cbn;tauto).
unfold Yj;rewrite Mem;exact(proj1 SO). }
exact(Yg0g head c v Yue parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(or_intror eq_refl) (YQ _ _ _ _ Succ M)Fr Ic(or_introl Zero)Pl Bo(or_introl Zero)Gc End OK).
Qed.
End Dispatch.
End QbNn.
Module QbNo.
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
Import QN QT QQ QaQ QU QZ QY QnW QaF Qd6 QaP Qap QRV Qb9j Qb9k QLT QmG Q8W Qb9t Q9m Qzg QPR Qa2 Qb8L QbP Qwc Qar QmA Qea Qvv QvL.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Definition Yg0o bs tx msg items parent(fence:word 64):footprint:=fun a=>Yf8Z bs tx msg items parent a \/w2n a+8<=w2n fence.
Local Example success_builder_keys:forallb(fun k=>call_global_check k(preserves_key k 12)Ydb)
[strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg0p {F}(head s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yee s parent previous bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->
(forall hp old fresh warm,YWC s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yg0o bs tx msg((old++fresh)++warm)parent fence in
YiY s parent P/\YuS s P) ->evaluate(Ydb,s)=(None,t) ->G t/\Yee t parent previous bs pl rows n bo arr tx log builder msg fence first/\parent_fields s t parent.
Proof.
intros builder G M Fr Gap Ch(Stack&Handles)Pl Bo(Inv& (Warm&Fields0) &Old)Sites E.
destruct(YAV s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf8Q s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf8S s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=Yg0o bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf8a s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YAZ parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf8w s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,Yf8R bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i YAi ->Yj t parent i=Yj s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf8M s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(LK:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
assert(KB:forall k,List.In k[strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbI _ _(Ybx _ 12)_((proj1(forallb_forall _ _))success_builder_keys _ I)s t _(proj1 M)E). }
assert(New:YWC t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ apply(YdgO s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P A Span);try assumption;apply Keys;cbn;auto. }
split.
- split.
+eapply(Yf2x s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top old fresh warm M Inv Layout P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|apply KB;now left|intro b;apply KB;destruct b;cbn;auto].
+pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
*split.
-- apply(Yrv s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
-- apply(YhK s t tx Fields0);intros spec I;pose proof(YCz spec I).
unfold Yj;apply Early;rewrite Yq by lia;lia.
*intros a D;rewrite<- (Old a D);apply Early.
destruct D as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
- split;[split;[|exact(proj2 New)]|exact Fields].
destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&stackTop&Facts).
split;[unfold YF;rewrite(Keys(strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys(strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys(strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,stackTop;rewrite(Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys(strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
Qed.
Import QbNn Qrq QJ QoT Qb5 QbK Qxb QaP Qpz QQ3 QxF Qbn.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem Yg0q root(start s u t:state 64 F)kind child parent previous rec r hi:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->YF u parent ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd5 u ->hi+32<dimword 64 ->
(forall p v,(p=YjF \/p=Yld) ->reached root start p u ->evaluate(p,u)=(None,v) ->Yw0 v scratchStart hi) ->w2n child+280<=w2n parent ->
(forall hp old fresh warm,YWC u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yg0o bs tx msg((old++fresh)++warm)parent fence in
YiY u parent P/\YuS u P) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yd5,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run.
exact(Yg0n head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
root start s u t kind child parent previous rec r hi Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View
Pl Bo Gu K NC At High Range(fun c _ Succ=>Yg0p head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Above Name Active Pl Bo Gu Sites Succ)Flow Run).
Qed.
End Dispatch.
End QbNo.
Module Q96.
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
Import QN QQ QU QZ QY QnW Qd6 Qap QRV Q8W Qzg QPR.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QbAC Q2k Qs5 Q3X QiJ QbA3 QbA0 Qb9w QVl Q87 QEM Q7A Qb9z Qd6 Qbf QbNo Qby Qab QeN Qkk QAT QXR QfQ.
Definition YuC {F}(u:state 64 F)parent(fence:word 64):=forall l data,Yj u parent 88=panSem.Word l ->Yj u l 0=panSem.Word data ->w2n fence<=w2n data.
Theorem Yg0r {F}(u:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycr u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycu u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->forall hp old fresh warm,YWC u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall Extra P:word 64 ->Prop,
(forall a,P a ->Yg0o bs tx msg((old++fresh)++warm)parent fence a \/Extra a) ->
(forall a,Extra a ->w2n a+8<=w2n hp) ->
(forall l data cap,Yj u parent 88=panSem.Word l ->Yj u l 0=panSem.Word data ->Yj u l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->forall a,Extra a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
(forall b len,Yev u parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a) ->YiY u parent P/\YuS u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L Extra P Sub BoundX LogX RelX.
pose proof(proj1 L)as(Ptr&_&Limit&_&_&FM&MF&FH&_).
assert(High:w2n hp<=scratchStart)by exact Limit.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
split.
- destruct(Logs u eq_refl hp old fresh warm L)as(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&Apart).
pose proof(Floor l data Slot(proj1 Vec))as Bound.
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a Pa B;destruct(Sub a Pa)as[[A|A]|X];[exact(Apart a A B)| |].
2:{ specialize(BoundX a X);destruct B as[(i&J& ->)|Span].
- rewrite Yq in BoundX by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- destruct(LogX l data cap Slot(proj1 Vec)(proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia)ltac:(lia)a X);lia. }
destruct B as[(i&J& ->)|Span];[rewrite Yq in A by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia)|];lia.
- pose proof(YfA9 u parent previous(YeM u parent previous Pk))as Own0.
destruct Pk as(tab&kk&nn&oo&cc&sz&st&Htab&_).
assert(Etab:Yaa(memory u)parent 136=tab)by(unfold Yaa;unfold Yj in Htab;now rewrite Htab).
set(Q:=fun a=>Yh8 bs tx msg((old++fresh)++warm)a \/(w2n a+8<=w2n fence \/Extra a)).
assert(Below:forall a,Q a ->w2n a+8<=w2n hp).
{ intros a[A|[A|A]];[exact(Ytc u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 L)a A)|lia|exact(BoundX a A)]. }
assert(Incl:forall a,P a ->Q a \/w2n parent<=w2n a).
{ intros a Pa;destruct(Sub a Pa)as[[[[Read|(i&J& ->)]| ->]|Early]|X];[left;now left| | |left;right;now left|left;right;now right];right.
- assert(i<=232)by(unfold YAi in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Arr:forall keys nodes ord cap size stride,YmV u tab keys nodes ord cap size stride ->forall ns,Yj u tab 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,Q a ->YNI u tab stride a).
{ intros keys nodes ord cap size stride Ready ns N40 Heap a[A|A].
- exact(YfId u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride Ready ns N40 Heap a A).
- refine(YfAv u tab keys nodes ord cap size stride a Ready _ ns N40 Heap).
intros k o c K O Cap Small KO.
assert(Seg:Yev u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact Htab|split;[exact K|split;[exact N40|split;[exact O|split;[exact Cap|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct A as[A|X];[|destruct(RelX _ _ Seg a X);[left|right];lia].
destruct C as(owns&Rt&Res);destruct(Res parent previous In _ _ Seg);left;lia. }
assert(D0:QbA3.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(YfA1 u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(YfA2 u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfSW u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A;exact(Arr keys nodes ord cap size stride R ns Ns Lo a(or_introl A)). }
intros en dst src At D S;right;left.
destruct(Yf9s u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Yaa(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Yaa;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf9n u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:YmV en tab keys nodes ord cap size stride).
{ refine(YUN u en tab keys nodes ord cap size stride R(YbD _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
assert(Fields:forall i,i<88 ->Yj en tab i=Yj u tab i).
{ destruct Order as(_&_&_&_&Top).
intros i Off;unfold Yj;rewrite Mem2;apply Keep;left;rewrite Yq by(pose proof(w2n_lt parent);lia);lia. }
apply(Yf98 en tab _ _ Incl).
refine(Yf9C en tab keys nodes ord cap size stride parent Q(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+intros a A;specialize(Below a A);lia.
+refine(Yf9R en tab keys nodes ord cap size stride Q(path_mapped _ _ _ _ Mu At)D Re _ _).
*intros a A;specialize(Below a A);exists stop;split;[exact Ptr'|lia].
*intros x Hit a A;specialize(Below a A).
refine(Yf9U en x tab keys nodes ord cap size stride a(path_mapped _ _ _ _ Mu At)D Re _ _ Hit).
-- exists stop;split;[exact Ptr'|lia].
-- apply(Yf9V en tab keys nodes ord cap size stride parent a Re Order);[lia|].
intros ns N LowNode ks nd os c K32 N40 O48 C80 SmallCap.
rewrite Fields in N,K32,N40,O48,C80 by lia.
exact(Arr keys nodes ord cap size stride R ns N LowNode a A ks nd os c K32 N40 O48 C80 SmallCap).
Qed.
Theorem Y6Y {F}(u:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycr u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycu u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->forall hp old fresh warm,YWC u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yg0o bs tx msg((old++fresh)++warm)parent fence in
YiY u parent P/\YuS u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L P.
refine(Yg0r u child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L(fun _=>False)P _ _ _ _).
- intros a A;now left.
- intros a[].
- intros l d c S D K Sm H a[].
- intros b len Seg a[].
Qed.
End Q96.
Module QHf.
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
Import QN QZ QY Qap Q8W.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QVl QeN QfQ Q96 QaR Qas Qb9 Qa9 Qf7 Q9m QaI.
Lemma Y1l {F}(s t:state 64 F)hp top base specs xs ys:memory t=memory s ->List.Forall2(YaR s base)specs xs ->List.Forall2(YaR t base)specs ys ->
(forall r,List.In r xs ->Ybd s hp r) ->(forall r,List.In r ys ->Ybd t top r) ->xs=ys.
Proof.
intros Mem X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
lazymatch goal with Other:YaR t base spec ?peer|-_=>assert(E:r=peer)by(assert(A:Yx r=Yx peer)by(destruct Bound as((_&A) &_);destruct Other as((_&B) &_);unfold Yj in A,B;rewrite Mem in B;congruence);rewrite<-(YqV s hp r(Rx r(or_introl eq_refl))),
<-(YqV t top peer(Ry peer(or_introl eq_refl))),A;unfold YBW,YN9,Yj;now rewrite Mem);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Definition YjO {F}(s:state 64 F)bs tx msg fence first parent:=forall l data cap,Yj s parent 88=panSem.Word l ->Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->w2n msg+176<=w2n data/\exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap).
Lemma Yg0s {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent previous:YH parent ->Ycu s parent previous ->w2n fence<=w2n msg ->w2n fence<=scratchStart ->YjO s bs tx msg fence first parent ->YIT s parent bs pl rows n bo arr tx log builder msg fence first/\YuC s parent fence.
Proof.
intros Fr(tab&keys&nodes&ord&max&size&stride&_&_&_&
(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_)FM FS Res.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Res l data cap Slot(proj1 Vec) (proj2(proj2 Vec))Small).
split.
2:{ intros l' data' S D;rewrite Slot in S;injection S as<-;rewrite(proj1 Vec)in D;injection D as<-.
destruct(N.lt_ge_cases(w2n data)scratchStart);[destruct(Res ltac:(lia))|];lia. }
intros u Mem hp old fresh warm Lay.
exists l,data,count,cap;split;[unfold Yj;rewrite Mem;exact Slot|split;[unfold Yfg,Yj;rewrite Mem;exact Vec|]].
refine(conj Low(conj Top(conj Pos(conj Fit(conj Gap _))))).
pose proof(proj1 Lay)as(Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd).
assert(Lim:w2n hp<=scratchStart)by exact Hi.
intros a A D.
pose proof(Yf8a u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent(proj1 Lay)Fr a A)as Band.
destruct D as[(i&J& ->)|Span].
- rewrite Yq in Band by(cbn in J;pose proof(w2n_lt parent);intuition lia).
cbn in J;intuition lia.
- assert(Ha:w2n a+8<=w2n hp)by lia.
destruct(Res ltac:(lia))as(Above&owns&Rt&O).
destruct(YfIc s bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybd u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y1l u s hp h bs _ _ _(eq_sym Mem)L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y1l u s hp h tx _ _ _(eq_sym Mem)L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y1l u s hp h msg _ _ _(eq_sym Mem)L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
pose proof Fr as(Pf&Roof&_).
destruct A as[[Read|(i&J& ->)]| ->].
+specialize(Apart a Read);lia.
+assert(i<=232)by(unfold YAi in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite Yq in Ha by(pose proof(w2n_lt parent);change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite Yq in Ha by(change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QHf.
Module QbNp.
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
Import Qae.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QkZ QaD Qxq Qd6 QaA QaI Qr8 Qbh QMj Qsq Qad.
Theorem Yg0t {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,Yh8 bs tx msg(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->memory t a=memory s a) ->YjM t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Lay Pt Al Span After Dom Byt Keys Keep.
pose proof Lay as(_&_&_&_&TxF&_).
assert(Layt:Ygq t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YqZ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span(Keys _ ltac:(do 4 right;now left))(Keys _ ltac:(do 3 right;now left))Dom Byt).
intros a A;apply Keep;left;destruct A as[A|[A|[A|(r&b&len&I&Sg&C)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|auto]. }
refine(Yf4J s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Live Lay Layt(proj1 Span)After Dom Byt Keys _ _ _).
- intros a[A B];apply Keep;right;lia.
- intros a[A B];apply Keep;right;lia.
- intro Ext;destruct(Ext hp old fresh warm Lay)as(Gr&Ne);split.
2:{ intros r I b len a Sg C;apply Keep;left;right;right;right;exists r,b,len;split;[|auto].
apply in_app_or in I;apply in_or_app;destruct I;[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Yc1 t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yc3 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybd t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybd t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yye t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yye t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yye t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End QbNp.
Module QbNq.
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
Import QN QT QQ QU QZ QaF Qd6 QaP Qap Qb9k QLT QmG Qb9t Qzg QPR Qa2.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qr8 QbNp Qm3 Qac Qae Qxq QaD QJ.
Definition merge_protected bs tx msg items(parent fence:word 64):footprint:=fun a=>(Yh8 bs tx msg items a \/w2n a+8<=w2n fence) \/a=(parent+n2w 88)%w.
Theorem Yg0u {F}(caller s t:state 64 F)child parent rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in
mapped caller ->Yl s=Yl caller ->reached Ydb caller(Yi guestFn_incorporate_child_on_success)s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->w2n log+YJ<=w2n tx ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YiY s parent R ->YuS caller R ->evaluate(Yi guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->YjM t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros R M Same Visit Fr Gap Ev Ch After Live Lay Own Union E.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof Lay as(Ptr&Al&Limit&Bs&Tx&FM&MF&FH&_).
pose proof Live as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
assert(Low:forall a,Yh8 bs tx msg(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->w2n a+8<=w2n hp).
{ intros a[[[A B]|[[A B]|[[A B]|(r&b&len&I&Sg&A&B)]]]|C];try lia.
pose proof(YP4 s hp r b len(proj1(proj1 Gr r I))Sg);lia. }
pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B| ->];[left;now apply Low|right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Away:forall a,R a ->YAZ parent a/\a<>(parent+n2w 96)%w).
{ intros a[B| ->].
2:{ split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
specialize(Low a B).
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
assert(Gl:globals s=globals caller)by exact(f_equal(@globals 64 F)Same).
assert(Evc:YF caller parent)by(unfold YF;now rewrite<-Gl).
assert(Pc:Yo caller hp)by(unfold Yo;now rewrite<-Gl).
pose proof(Yf8v caller s t parent child hp rv R M Visit Fr Gap Evc Ev Ch Pc Limit Band(or_intror eq_refl)Away Own Union E)as All.
destruct(Yf8P(Yi guestFn_incorporate_child_on_success)s t hp _
ltac:(vm_compute;reflexivity)Ms Ptr Al Limit E Logic.I)as(top&Pt&At&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byt&_).
refine(Yg0t s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp top old fresh warm L
Live Lay Pt At Span After Dom Byt _(fun a B=>All a(or_introl B))).
intros k I;exact(YbI k _(Ybx k 12)(Yi guestFn_incorporate_child_on_success)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 Ms)E).
Qed.
End QbNq.
Module Qn9.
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
Import QN QQ QU QY QnW Qd6 Qap QRV Qzg QPR.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qd6 QeN Qkk QfQ Q96 QHf Qr8 QbNq Qas Qaq Qm3 Qf7 Qac Qae.
 
Definition YcJ {F}(x:state 64 F)parent b len:=Yev x parent b len \/exists l cap,Yj x parent 88=panSem.Word l/\Yj x l 0=panSem.Word b/\
Yj x l 16=panSem.Word(n2w cap) /\cap<dimword 64/\w2n b<scratchStart/\len=8*cap.
Theorem Yg0v {F}(x s:state 64 F)child parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:mapped x ->Yl s=Yl x ->YH parent ->w2n child+280<=w2n parent ->Ya x(strlit "child")child ->Yee x parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycr x bs tx msg fence first[(parent,previous)] ->Ycu x parent previous ->YjO x bs tx msg fence first parent ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->Yaw(YcJ x parent)r) ->exists hp old fresh warm,Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in
YiY s parent R/\YuS x R.
Proof.
intros M Same Fr Gap Ch I C Full Logs(prior& (rn&_&_&_&_&_&_&Ext&_) &_)Apart.
destruct(YAV x _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
assert(High:w2n hp<=scratchStart)by exact Limit.
destruct(Yg0s x bs pl rows n bo arr tx log builder msg fence first parent previous Fr Full FM ltac:(lia)Logs)as(Own&Floor).
assert(Mem:memory s=memory x)by exact(f_equal(@memory 64 F)Same).
assert(Gl:globals s=globals x)by exact(f_equal(@globals 64 F)Same).
assert(New:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YqZ x s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm(proj1 Lay)_ Al(conj(N.le_refl _)Limit)_ _(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_).
- unfold Yo;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem. }
exists hp,old,fresh,warm;split;[exact New|].
set(Extra:=fun a=>exists r b len,List.In r L/\YZ r b len/\YB b len a).
assert(Clear:forall b len,YcJ x parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
{ intros b len Seg a(r&c&k&J&Sg&A&B);destruct(Apart r J b len c k Seg Sg);lia. }
set(R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence).
enough(Both:YiY x parent R/\YuS x R).
{ split;[unfold YiY,Yfg,Yj;rewrite Mem;exact(proj1 Both)|exact(proj2 Both)]. }
refine(Yg0r x child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]C(or_introl eq_refl)Full M Fr Gap Ch I Own Floor hp old fresh warm Lay Extra R _ _ _ _).
- intros a[[B|B]|B];[|left;now right|left;left;now right].
destruct B as[B|[B|[B|(r&b&len&J&Sg&A)]]].
+left;left;left;left;now left.
+left;left;left;left;right;now left.
+left;left;left;left;right;right;now left.
+apply in_app_or in J as[J|J];[right;exists r,b,len;auto|].
left;left;left;left;right;right;right;exists r,b,len;auto.
- intros a(r&b&len&J&Sg&A&B).
pose proof(proj1(Ext hp old fresh warm New))as Gr.
pose proof(YP4 s hp r b len(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Sg);lia.
- intros l d cap Slot D K Sm H;apply Clear;right;exists l,cap;auto 8.
- intros b len Seg;apply Clear;now left.
Qed.
End Qn9.
Module QbNr.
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
Import QY Qn9 QZ Qap QfQ Qbk Qs5 QeN QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst dispatcher.
Import ListNotations.
Import QaF.
Definition Yg0w {F}(s:state 64 F):Prop:=forall ev,YF s ev ->forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->Yj s l 16<>panSem.Word(n2w 1).
Lemma Yg0x {F}(a out:state 64 F)ev rec:YF a ev ->(forall e,YF out e ->e=ev) ->Yg0w a ->YH ev ->Ycu a ev rec ->
(forall x,Yed a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->Yg0w out.
Proof.
intros Active Unique Big(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros e E q b P D Z;rewrite(Unique e E)in P.
unfold Yj in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold Yj in Slot;rewrite Slot in P;injection P as<-.
assert(Header:forall i,List.In i[0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exact(Big ev Active v b Slot D Z).
Qed.
End QbNr.
Module QTK.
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
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp Qay.
 
Definition YyB {F}args(b en:state 64 F):=exists vs body ls rt,extra.OPT_MMAP(eval b)args=Some vs/\lookup_code(code b)(strlit "process_unchecked_system_transaction")vs=Some(body,(ls,rt)) /\en=set_locals ls(dec_clock b).
Lemma Yg0y {F}args(b e1 e2:state 64 F):YyB args b e1 ->YyB args b e2 ->e1=e2.
Proof. intros(v1&b1&l1&r1&A1&L1& ->)(v2&b2&l2&r2&A2&L2& ->);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as<- <- <-;reflexivity. Qed.
Theorem Yg0z {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en/\Yl en=Yl b/\YyB args b en/\(en=sys \/Y2L args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|left;exact(YcvN(set_locals ls(dec_clock t))sys(proj1 M)Body)]].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Run)]].
+split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|]].
right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]].
Qed.
Import Qdw QaM Qb2.
 
End QTK.
Module Qdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI.
Import QkF QAw QbK.
Open Scope N_scope.
 
Fixpoint parked_buffers(m:QMZ.YDB)(upper:word 64)(fs:list(word 64*word 64)):bool:=match fs with|(c,rc)::rest=>match rest with|(p,rp)::_=>let mark:=Yaa m rc 56 in(scratchStart<=?w2n(Yaa m p 24)) && (w2n(Yaa m p 32)<=?w2n(Yaa m p 40)) &&
(w2n(Yaa m p 24)+w2n(Yaa m p 40)<=?w2n mark) && (w2n mark<=?w2n upper) &&parked_buffers m mark rest|[]=>true
end|[]=>true
end.
Lemma Yg10 m u u' fs:parked_buffers m u fs=true ->w2n u<=w2n u' ->parked_buffers m u' fs=true.
Proof.
destruct fs as[|(c,rc)rest];[auto|];cbn[parked_buffers].
destruct rest as[|(p,rp)rest'];[auto|].
rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A&B) &C) &D) &E)Le;repeat split;try assumption;lia.
Qed.
 
Fixpoint parked_buffer_cells(fs:list(word 64*word 64))(a:word 64):Prop:=match fs with|(c,rc)::rest=>match rest with|(p,rp)::_=>a=(rc+n2w 56)%w \/a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells rest a|[]=>False
end|[]=>False
end.
Lemma Yg11(m m':QMZ.YDB)u fs:
(forall a,parked_buffer_cells fs a ->m' a=m a) ->parked_buffers m u fs=true ->parked_buffers m' u fs=true.
Proof.
revert u;induction fs as[|(c,rc)rest IH];intros u Keep;[auto|].
destruct rest as[|(p,rp)rest'];[auto|].
cbn[parked_buffers].
unfold Yaa in*;rewrite !Keep by(cbn;tauto).
rewrite !Bool.andb_true_iff;intros(H&Rest);split;[exact H|].
apply IH;[intros a A;apply Keep;cbn;tauto|exact Rest].
Qed.
 
Lemma Yg12 m u c rc p rp rest:parked_buffers m u((c,rc)::(p,rp)::rest)=true ->let mark:=Yaa m rc 56 in
scratchStart<=w2n(Yaa m p 24) /\w2n(Yaa m p 32)<=w2n(Yaa m p 40) /\
w2n(Yaa m p 24)+w2n(Yaa m p 40)<=w2n mark/\w2n mark<=w2n u/\parked_buffers m mark((p,rp)::rest)=true.
Proof.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A&B) &C) &D) &E);auto.
Qed.
 
Definition YbS {F}(start s:state 64 F):=exists ev rec tail root stack,Yaz s ev rec/\nested_frames root stack((ev,rec)::tail) /\
spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack/\parked_banks(memory s)tail=true/\
Yad s ev/\
exists fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory s)fp((ev,rec)::tail)=true.
Lemma Yg13 {F}(start s:state 64 F):YbS start s ->YTj start s.
Proof. intros(ev&rec&tail&root&stack&S&N&C&L&B&_);exists ev,rec,tail,root,stack;auto. Qed.
 
Lemma Yg14 {F}(s:state 64 F)fp c rc p rp rest:FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->Yad s p.
Proof.
intros Fp Chk;destruct(Yg12 _ _ _ _ _ _ _ Chk)as(A&B&C&D&_).
exists fp;split;[exact Fp|split;[exact A|split;[exact B|lia]]].
Qed.
 
Lemma Yg15 {F}(s t:state 64 F)fp c rc p rp rest:parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory s)rc 56)) ->
(forall a,a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells((p,rp)::rest)a ->memory t a=memory s a) ->Yad t p/\
exists fp',FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\parked_buffers(memory t)fp'((p,rp)::rest)=true.
Proof.
intros Chk Fp Keep;destruct(Yg12 _ _ _ _ _ _ _ Chk)as(A&B&C&D&E).
assert(L:forall i,i=24 \/i=32 \/i=40 ->Yaa(memory t)p i=Yaa(memory s)p i).
{ intros i I;unfold Yaa;rewrite Keep;[reflexivity|destruct I as[->|[->| ->]];tauto]. }
split.
- exists(Yaa(memory s)rc 56);split;[exact Fp|];rewrite !L by tauto;split;[exact A|split;[exact B|exact C]].
- exists(Yaa(memory s)rc 56);split;[exact Fp|].
apply(Yg11(memory s)(memory t));[intros a Ca;apply Keep;tauto|exact E].
Qed.
 
 
Import QcZ QYC Qk5 QQJ QFf Qgp QaC Q1I Qno QT5.
Import Q3f QaS QT QN QU QY Q0L Qaw QTt QQp Q2Z QaG QaL QnO Qak QQ Qa5 Qap QZ.
Import QOV Q3I Q2f QbD QbH QbY QYT QYE Qc7 ProtectedGlobal Qa2 Qac.
Import QJ2 QLs QyQ QZb QAT.
Import ffi.
Import QBW QbU QwF Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import Qto QcY QCo QCp QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 QbV QQ QGW QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac Qui QqB QaK Qb4 Qay QdM Qbf Qaf QG Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QaG QcZ QhO QbY QbD QbG Q2V QJ2 QLs Q3o QTt QnO Q36 Qau QaS QmI QZb Q3O QEM QAT QyQ Q0k Qby Q4l Q2k QYV QLN QT5 QDA Qzg QLO QaP Qf7 Qae Qs5 Q2l QiJ Qa5 Qnz QlM QdE QQR QSA Qce QmH QdV Qxb Qqn QVr QVA QSJ QVI QSC Qrk QAF QBe Qt2 Qi1 Qjo QbO QpS Qa8 Qd5 Qbl QBs Qkf Qba QoS Qh5 Qgq Qqy.
Lemma Yg16 fs a:parked_buffer_cells fs a ->
(exists c rc,List.In(c,rc)fs/\a=(rc+n2w 56)%w) \/(exists p r i,List.In(p,r)(List.tl fs) /\(i=24 \/i=32 \/i=40) /\a=(p+n2w i)%w).
Proof.
induction fs as[|(c,rc)rest IH];[intros[]|].
destruct rest as[|(p,r)rest'];[intros[]|].
intros[A|[A|[A|[A|More]]]].
- left;exists c,rc;split;[left;reflexivity|exact A].
- right;exists p,r,24;split;[left;reflexivity|split;[left;reflexivity|exact A]].
- right;exists p,r,32;split;[left;reflexivity|split;[right;left;reflexivity|exact A]].
- right;exists p,r,40;split;[left;reflexivity|split;[right;right;reflexivity|exact A]].
- destruct(IH More)as[(c' &rc' &I&E)|(p' &r' &i&I&Ii&E)];[left;exists c',rc';split;[right;exact I|exact E]|].
right;exists p',r',i;split;[|exact(conj Ii E)].
cbn[List.tl]in I|-*;destruct rest' as[|q rest''];[destruct I|right;exact I].
Qed.
 
Lemma Yg17 root stack ev rec tail a:nested_frames root stack((ev,rec)::tail) ->parked_buffer_cells((ev,rec)::tail)a ->YMU ev rec a.
Proof.
intros N C;destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Tail:forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r/\w2n r+104<=w2n p/\w2n p+280<=2965299200).
{ intros p r I;destruct(YlG _ _ _ _ _ N p r I)as(Hr&Fp).
pose proof Fp as(_&Rp&_);change scratchEnd with 2965299200 in Rp.
assert(G:w2n r+104<=w2n p).
{ clear -N I;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E I.
induction N as[ev0 root0 Frame0 Gap0|root0 stack0 parent prev tail0 child rec0 Old IH Frame0 Below Gap0];intros ev rec tail E I;injection E as E1 E2 E3;subst;[destruct I|].
destruct I as[Eq|In];[injection Eq as<- <-;destruct(YaN _ _ _ Old)as((_&Pg&_) &_);exact Pg|exact(IH parent prev tail0 eq_refl In)]. }
lia. }
assert(Off:forall b i,w2n b+i<dimword 64 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i B;apply Yq;exact B).
destruct(Yg16 _ _ C)as[(c&rc& [E|I] & ->)|(p&r&i&I&Ii& ->)].
- injection E as<- <-;split;[left;exists 56;split;[lia|reflexivity]|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail c rc I)as(H1&H2&H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail p r I)as(H1&H2&H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia.
Qed.
 
Lemma Yg18 {F}(s t:state 64 F)root stack ev rec tail u u':nested_frames root stack((ev,rec)::tail) ->Yd1 s t ev rec ->w2n u<=w2n u' ->parked_buffers(memory s)u((ev,rec)::tail)=true ->parked_buffers(memory t)u'((ev,rec)::tail)=true.
Proof.
intros N Obs Le Chk;apply(Yg10 _ u);[|exact Le].
apply(Yg11(memory s));[|exact Chk].
intros a A;exact(Obs a(Yg17 root stack ev rec tail a N A)).
Qed.
End Qdb.
Module Qox.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq Qdv QJE QVH QBF Q9t QUJ Qhr QcW Qv3 QdY QcJ Qe0 Qbn Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv.
Import QpL Qgk QaZ QhO QcY Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qa4 Qbf Qaw QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qaj Qgp QiW QnT QCz Qqi QtM QEK QDQ QCL Qae.
Import Qa2 QcZ Qo1 Qkl Qbh Qbg QwR QCT QDI QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QBt QGY Qgw QHk Qeg QmH QHc Qxy.
Import QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 QDl Qpi QRU Qak QGF Q14 Q2g Qad QVu QcM Qai Qao Qau Qcg QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QCq QNC QbK QVv Qrv QaM.
Import Qdb QVi Qbx.
Open Scope N_scope.
 
Definition Yg19 {F}(start x:state 64 F):=YbS start x/\YF3(dec_clock x).
 
Theorem Yg1A {F}(start head:state 64 F)cut:Yg19 start(Qcg.Yc0 head) ->
(forall x y,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->Yg19 start x ->Yg19 start y) ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<=clock x ->Yg19 start x.
Proof.
intros Seed Step x Past;induction Past as[|x y Past IH On Run];intros Active Time;[exact Seed|].
pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock x))with(clock x-1)in Cl.
exact(Step x y Past On Run Active Time(IH On ltac:(lia))).
Qed.
Lemma Yg1B {F}(start x:state 64 F):Yg19 start x ->YTj start x.
Proof. intros(B&_);exact(Yg13 start x B). Qed.
Import Qj2 QkF QFm Qh5.
 
Lemma Yg1C {F}(start s t:state 64 F)k:mapped s ->YbS start s ->Y8 s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
(forall ev,YF t ev ->Yad t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
(YfFt s t k ->YbS start t) ->YbS start t.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks&Buf&fp&Fp&Chk)Arena Run Work BufT Mono Rest.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfFu s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(Rest Other)|].
destruct(YVs start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfFy s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt.
pose proof Bt as(fp' &Fp' &_).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(Yg18 s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT QQ Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbR Qat QbM QJ Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq.
 
Lemma Yg1D {F}(start x:state 64 F):YbS start x ->Yg19 start x.
Proof.
intros H;split;[exact H|].
destruct H as(ev&rec&tail&root&stack&Live&Nest&_&_&_&Buf&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Live)|exact Buf]]].
Qed.
 
Lemma Yg1E {F}(start s:state 64 F):Yne s ->Ye1N start s ->
(forall ev,YF s ev ->Yad s ev) ->YbS start s.
Proof.
intros(p&r&E&R&Tag)(ev&rec&tail&root&stack&S&Nest&Ch&Launch)Buf.
destruct(proj1 S)as(Ev&Cur&_);unfold YF in Ev;rewrite E in Ev;injection Ev as<-;rewrite R in Cur;injection Cur as<-.
pose proof(YlC s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
pose proof(Buf p E)as Bp;pose proof Bp as(fp&Fp&_).
exists p,r,[],root,stack;split;[exact S|split;[exact Nest|split;[exact Ch|split;[exact Launch|split;[reflexivity|split;[exact Bp|]]]]]].
exists fp;split;[exact Fp|reflexivity].
Qed.
Import QdF Q0c QkD QkF QKv QmL Qw7 QbO Qct Qaj Qav Qgq QCq QbS QaM Qh4 QbDl QT8 QVv.
 
Definition Yg1F {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->YbS start y.
 
End Qox.
Module Q8N.
Import Qm3 Qb2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qai QaK QN QT QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qaj Qab QTK Qakj Qlg Qdw QaM Qox Qh4 QkF Qcg Qdb QbK Qjc.
Import panLang.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Lemma Yg1G input ctxt s0 k b sys fin lower rv head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->YyB YkW b sys ->reached QG.entry_call start body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys driver head ->exists n,Yzn 1 head=Some n/\ n<=30000002.
Proof.
intros D start Site Entry At U P Cut Run H.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YdhP input ctxt s0 k sys fin rv lower D At Run Cut U P)as(b' &first&frame&rec&fee&n&B&R&Order&_&_&Entries).
assert(b'=b)by exact(YfH start b' b(proj1 M)B Site);subst b'.
assert(first=sys).
{ destruct Order as[E|Before];[exact E|exfalso].
destruct beacon_call_shape as(S&A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")YkW)YoZ)b body first)by(rewrite<-A,<-S;exact R).
destruct(Yg0z YkW YoZ b first(path_mapped _ _ _ _ M Site)R')as(en&_&_&E&W).
assert(en=sys)by exact(Yg0y _ _ _ _ E Entry);subst en.
destruct W as[<-|(v&mid&t&Ev&_&Cl&_&Rs)];[lia|].
pose proof(YaE _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev);lia. }
subst first;destruct(Entries head H)as(_&_&Meter&Max&_);exists n;split;[exact Meter|lia].
Qed.
Lemma Yg1H {F}(start head:state 64 F):
(exists n,Yzn 1 head=Some n/\ n<=30000002) ->
(forall ev,YF head ev ->Yad head ev) ->YTj start(Yc0 head) ->YbS start(Yc0 head).
Proof.
intros(n&Pot&_)Buf B.
apply(Yg1E start(Yc0 head)(Yda2 head n Pot)(YfG1 _ _ B)).
exact Buf.
Qed.
Import QSf QfQ QaR QY QkD QXS Qzt QeN Qa8 QbBQ Qs5 Qac Qaa.
 
Definition YIA {F}(head:state 64 F):=forall ev rec,YF head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->exists l,Ycu head ev rec/\YCH head ev rec l/\Yj head ev 88=panSem.Word l/\
(forall a,Yed head ev a ->scratchStart<=w2n a) /\
Yj head l 16=panSem.Word(n2w 4) /\
(forall data,Yj head l 0=panSem.Word data ->scratchStart<=w2n data).
Theorem Yg1I input ctxt s0 k lower head bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=clock head ->
(exists n,Yzn 1 head=Some n/\ n<=30000002) ->Y4c head ->Y7 head bs tx msg fence first owns ->YIA head ->Yvp start(Yc0 head)bs tx msg fence first.
Proof.
intros D start U P At Time(n&Credit&_)Place Rt Fields.
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(Yda2 head n Credit)as Root.
pose proof(YfG2 start(Yc0 head)Root(Ye1O input ctxt s0 k lower head D Un Pn At ltac:(lia)Root Place))as B.
split.
- apply(YfT3 start(Yc0 head)Root B).
intros ev rec Ev Cur.
destruct B as(ev0&rec0&tail&root&stack&S&N&Ch&L&Pk).
pose proof S as((A0&C0&_) &_).
unfold YF in A0,Ev;rewrite Ev in A0;injection A0 as<-;rewrite Cur in C0;injection C0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Fields ev rec Ev Cur)as(l&Ph&Pl&L88&_).
assert(Mi:mapped(Yc0 head))by exact Mh.
destruct(YfIb head(Yc0 head)ev rec eq_refl Mh Mi Ph)as(Pi&_).
exists l;split;[exact S|split;[split;[exact Pi|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Pl|exact L88]]].
- intros ev rec tail(E' &R' &Ch).
pose proof Root as(p&r&E&R&Tag).
assert(E2:FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))by exact E'.
assert(R2:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec))by exact R'.
rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
pose proof(YlC(Yc0 head)p r _ Ch _(spill_root(Yc0 head)p r Tag))as Eq;injection Eq as ->.
assert(Ri:Y7(Yc0 head)bs tx msg fence first owns).
{ apply(Yi0 head(Yc0 head)bs tx msg fence first owns Rt eq_refl eq_refl);intros;reflexivity. }
apply(YfIf(Yc0 head)bs tx msg fence first owns p r Ri).
destruct(Fields p r E R)as(l&_&_&_&Scr&_);exact Scr.
Qed.
End Q8N.
Module QbNs.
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
Import QN QbNk QbEm Qxq Qr8 Qt6 Qas Qb9 QBg.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Theorem Yg1J {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R:let Rows:=Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
Rows L ->Rows R ->exists keep,Rows keep/\forall q,List.In q keep ->List.In q L/\List.In q R.
Proof.
intros Rows(prior& (rn&A) &Floor) (other& (rn' &B) &_).
destruct(Yg0c s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other(ex_intro _ rn(ex_intro _ L A)) (ex_intro _ rn'(ex_intro _ R B)))as(small&Meet&Spec).
destruct Meet as(m&all&Key&Cap&Dir&Hist&RM&OH&_).
destruct A as(_&_&_&_&_&_&Ext&Cv).
destruct B as(_&_&_&_&_&_&Ext' &Cv').
destruct(Yfar small L)as(keep&I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj1(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
*intros q Hit;exact(Each q(Sub q Hit)).
*intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
*intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+intros p Reg;destruct(Cv _(proj1(proj1(Spec p)Reg)))as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;apply I in Hit as(J&Reg);split;[exact J|].
destruct(Cv' _(proj2(proj1(Spec _)Reg)))as(r&K&Eq).
destruct RM as(hp&old&fresh&warm&Lay).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(proj1(proj1(Ext' hp old fresh warm Lay))r(in_or_app _ _ _(or_introl K))))as T.
now rewrite<-(Ya8 s hp hp r q T Q Eq).
Qed.
End QbNs.
Module QbNt.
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
Import QbAb Qwd QKY QY QT QU Qgq Qfa Qb0 Qes QZ QbAa Qap QfQ QbK Q54 QQ Qzg QN QbA2 Qd3 Qau Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Definition Yg1K(ev rec a:word 64):=
(exists off,off<64/\a=(rec+n2w off)%w) \/w2n ev<=w2n a.
Lemma Yg1L {F}(s:state 64 F)ev rec:YH ev ->scratchStart<=w2n rec ->Ycu s ev rec ->YiY s ev(Yg1K ev rec).
Proof.
intros Fe Rlo(tab&keys&nodes&ord&cap&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616 in*;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply Yq;cbn in I;change(dimword 64)with 18446744073709551616 in*;intuition lia).
assert(Small:c<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1&S2).
intros a X W;destruct W as[(i&Ii& ->)|(Dlo&Dhi)];destruct X as[(off&Off&E)|Hi].
- apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
- rewrite Lo in Hi by assumption;cbn in Ii;intuition lia.
- subst a;rewrite Ro in*by assumption.
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Low|High].
+destruct(S2 Low(c-1)ltac:(lia))as((hp&_&End&Limit) &_).
change(w2n Yz)with scratchStart in Limit;lia.
+specialize(S1 High);lia.
- lia.
Qed.
Import QSf.
Lemma Yg1M {F}(s t:state 64 F)ev rec l:YiY s ev(Yg1K ev rec) ->Yj s ev 88=panSem.Word l ->Yj t ev 88=panSem.Word l ->
(forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i) ->YiY t ev(Yg1K ev rec).
Proof.
intros(l0&data&count&cap&Old& (V0&V8&V16) &Rest)L T Keep.
rewrite L in Old;injection Old as<-.
exists l,data,count,cap;split;[exact T|split;[|exact Rest]].
split;[rewrite Keep by(cbn;auto);exact V0|split;rewrite Keep by(cbn;auto);assumption].
Qed.
Definition YMl {F}(s:state 64 F)ev rec l:=
(w2n rec+104<=w2n l/\YiY s ev(Yg1K ev rec)) /\
YCH s ev rec l/\Yj s ev 88=panSem.Word l.
Lemma Yg1N {F}(s:state 64 F)ev rec tail l:YH ev ->xinv ev rec tail l s ->YMl s ev rec l.
Proof.
intros Fe(S& (Act&_) &Pl&L).
split;[split;[|exact(Yg1L s ev rec Fe(YcE s ev rec S)Act)]|exact(conj Pl L)].
destruct Act as(tab&keys&nodes&ord&cap&size&stride&_&_& (O1&O2&O3&O4&_) &_&Rb&Lh&_).
specialize(Lh l L);lia.
Qed.
Definition Y3A {F}(en:state 64 F)ev rec l(s:state 64 F):=
(Yaz s ev rec/\YMl s ev rec l) /\Yad s ev/\Y8 s/\
Yd1 en s ev rec/\YhI en s ev rec.
Lemma Yg1O {F}(en s t:state 64 F)ev rec l entry rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Y3A en ev rec l s ->evaluate(Yi guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Y3A en ev rec l t.
Proof.
intros M Fe Gap E Log((Sx& (Lo&Own) &Plx&L88) &Bf&Ba&Obs&Gas)Run.
pose proof(YcE s ev rec Sx)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Ba as(cursor&fb&sb& (Hc&Fb&Sb) & (A1&Lim&A3&A4&A5&Ac&A7&A8)).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,Yg1K ev rec a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[(i&I& ->)|Hi];right;[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
change scratchStart with(w2n Yz)in Lim.
destruct(Yf9y s t ev entry cursor rv(Yg1K ev rec)M Fe Hc Lim Band
ltac:(right;rewrite Off by lia;lia)Own E Log Run)as(OwnT&Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;exact A).
assert(Kg:forall k,List.In k YfQv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(YfQw s t _ k(proj1 M)I Run)).
assert(St:Yaz t ev rec).
{ apply(YfQu s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;left;exists off;split;[exact O|reflexivity]. }
split.
- split;[exact St|split].
+exact(conj Lo OwnT).
+split.
*intros b0 c0 B0 C0;apply Plx;unfold Yj in*;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
*unfold Yj in*;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(YiV s t ev);[apply Kg;cbn;tauto|intros i I;unfold Yj;apply Kev;unfold YmO in I;rewrite Off by lia;lia|exact Bf]|].
split.
+destruct Own as(l0&data&count&c&L0&Words&Sl&Lp&Pos&Fit&Span&_).
assert(Fls:YGi s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(YfDm s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop& (d&n&c' &Hst&Hi&_) &_&Growth&Alg&_).
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
specialize(Alg Ac);repeat split;try lia;assumption.
+split.
*intros a A;rewrite Keep;[exact(Obs a A)|destruct A as([L|Hi] &_);[now left|right;lia]].
*refine(YpR en s t ev rec Gas St _);intros i I;apply Kev;rewrite Off by lia;lia.
Qed.
End QbNt.
Module QbNu.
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
Import QbI Qei QbNt Qwd QKY Qo3 QY QT Qfa Qh7 QZ Qap QbU Qye QCF Qyw QbCy QbD8 QQ QbO Qaw Qi2 Qab Qeq Qao QJ Qbu Qaa QN QG QkJ Qam Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Lemma Yg1P {F}(x t:state 64 F)ev rec l:YH ev ->YMl x ev rec l ->
(forall i,List.In i[8;88;232] ->Yj t ev i=Yj x ev i) ->
(forall a,w2n rec+104<=w2n a<w2n ev ->memory t a=memory x a) ->YMl t ev rec l.
Proof.
intros Fe((Low&Own) &Pl&L)K W.
assert(Lt:Yj t ev 88=panSem.Word l)by(rewrite K by(cbn;auto);exact L).
split;[split;[exact Low|]|split;[intros b c B C;apply Pl;rewrite<-K by(cbn;auto);assumption|exact Lt]].
refine(Yg1M x t ev rec l Own L Lt _).
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
intros i I;apply W;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yg1Q {F}(start en:state 64 F)ev rec l:mapped start ->reached QG.entry_call start(Yi guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YfRA f=true ->YN site f args ->YcF(Yi guestFn_op_log)en(Y3A en ev rec l)site f args.
Proof.
intros Ms Root M Fe Gap site f args B Here x p ls rt r t At((Sx&Logs) &Bf&Ba&Ox&Gx)Enter Body Fl.
pose proof(proj1 Ms)as Cs.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YfRs start en rec[]ev rec[]Cs Root M(single_frame ev rec Fe Gap)site f args B Here x p ls rt r t At(conj Sx(conj Bf(conj Ba Ox)))Enter Body Fl)as(St&Bt&At' &Ot).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcE x ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Finish:YMl t ev rec l ->YhI en t ev rec ->Y3A en ev rec l t)by(intros A G;exact(conj(conj St A)(conj Bt(conj At'(conj Ot G))))).
assert(Same:memory t=memory x ->Y3A en ev rec l t).
{ intro Mem;apply Finish.
- apply(Yg1P x t ev rec l Fe Logs);intros;unfold Yj;now rewrite Mem.
- refine(YpR en x t ev rec Gx St _);intros;unfold Yj;now rewrite Mem. }
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->Y3A en ev rec l t).
{ intros Name.
assert(Se:YcH f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct Logs as((Low&Own) &Pl&L).
destruct(Y3R _ en ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Pl L))Enter Body Fl)as(_&Pt&Lt).
apply Finish.
- split;[split;[exact Low|]|exact(conj Pt Lt)].
refine(Yg1M x t ev rec l Own L Lt _).
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
intros i I.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;pose proof(w2n_lt ev);cbn in I;intuition lia).
assert(K:YlY ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite A,Off in E by(cbn in J;intuition lia);cbn in I;intuition lia]. }
assert(Bank:Yua x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);cbn in I;intuition lia. }
exact(proj2(proj2(YCq _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- refine(Yfh9 _ en ev rec M Fe Gap site f args _ Here x p ls rt r t At Gx Enter Body Fl).
destruct Name as[->|[->| ->]];[left|right|left];reflexivity. }
apply Ymj in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;auto.
- exact(Same(proj1(YAc x t _ args p ls rt r YfQj(proj1 Mx)Enter Body))).
- apply Stack;auto.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfQR _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew Look)as(bytes& -> &Arg& ->).
destruct(YdU(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&_&_&_&_&Mem&G).
exact(Same Mem).
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
apply Finish.
+apply(Yg1P x t ev rec l Fe Logs).
*intros i I;unfold Yj;apply Hz;[rewrite Off by(cbn in I;intuition lia);lia|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in I;intuition lia);cbn in I;intuition lia.
*intros a Range;apply Hz;[lia|..];intro Eq;subst a;rewrite Off in Range by lia;lia.
+exact(YZU start en ev rec Ms Fe Gap u t amount rv Hit Mu Gx Sx Bf Ba Arg Small Body).
- exact(Same(proj1(YAc x t _ args p ls rt r YfQk(proj1 Mx)Enter Body))).
- apply Stack;auto.
Qed.
End QbNu.
Module QbNv.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qp7 Qgw Qmv Qap QjA QjW QaG QZ QY QaU QbD QaF QQ QG Qaf QJ Qao SiteTracker QdG Qac QbS QN QT Qaa QLN Qut QcZ.
Open Scope N_scope.
Import Qxv QR7 QnA QMi QgI Qag Qcc QbX Qci.
 
Theorem Yg1R input ctxt s0 k site x child args b ls rt outcome y off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->YF x child ->YH child -> (off=168 \/off=176) ->evaluate(b,set_locals ls(dec_clock x))=(outcome,y) ->Yaf outcome ->Yj y child off=Yj x child off.
Proof.
intros D At Call Entry Active Fr Off Run Flow.
assert(C:code(set_clock k s0)=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ At)as Code.
assert(Body:b=Yhh).
{ rewrite(Qci.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
assert(High:scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Low&Bound&_);change scratchEnd with 2965299200 in Bound.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YfHy input ctxt s0 k site x args ls rt child(child+n2w off)%w
outcome y D At Call Entry Active Fr High(or_intror(ex_intro _ off(conj(or_introl Off)eq_refl)))
(Y1O _ High)Run Flow).
Qed.
End QbNv.
Module QbNw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qn3 QqG Qao Qcc QbX QbY Qbl Qav Qe2 QZ QY Qdj Qb4 QaN Qaa QJ Qaf QG QQ QN QT Qab Qe9 QU Qaj Qai Qbf Qa2 Qah Qac QaK QaiL QNd Qi0 QXw QKd QaF3 Qno QjM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QyM QacO Q9h QgI Qbe QcD QbJx Q6f Qcl Qax QbLX QVw QtK QaR QzP Qae QhO QcY Qad QaF QaG.
Definition Yg1S(f:funname):=bool_decide(f=strlit "set_delegation").
Example delegation_body_origin:forallb(YqQ YfBr Yg1S)(functions guestAst)=true/\
forallb(YaG(YhY YfBr(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yg1T {F}(en entry:state 64 F):code en=Yh ->reached YaY en Yct entry ->Yy entry=Yy en.
Proof.
intros C At;destruct delegation_body_origin as(Decl&Parents).
destruct(Yf2 YfBr(fun _=>false)Yg1S Decl Parents
YaY en entry Yct C eq_refl eq_refl At eq_refl)as(site&caller&Prior&_& [No|(f&args&ls&rt&Tag&Here&Call& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exact(Yfpq en caller site args C Prior Here).
Qed.
Definition Yg1U {F}(en:state 64 F)msg:=exists key hp,Yo en hp/\w2n msg+176<=w2n hp/\sourceBase<=w2n key/\w2n key+27<=w2n hp/\Yj en msg 32=Word key.
Theorem Yg1V {F}(en entry:state 64 F)ev msg:mapped en ->YF en ev ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->reached YaY en Yct entry ->Yg1U en msg ->YfuF entry.
Proof.
intros M E Dom Cell At(key&hp&Ptr&Bound&Low&High&Slot).
pose proof(Yg1T en entry(proj1 M)At)as Data.
assert(Mem:memory entry=memory en)by exact(f_equal fst Data).
assert(Gl:globals entry=globals en)by exact(f_equal snd Data).
assert(R:eval entry Y6X=Some(ValWord msg)).
{ change(eval entry(Ygp 112)=Some(ValWord msg));apply(YeI entry ev 112 msg);
[rewrite Gl;exact E|rewrite(YbD _ _ _ _ At);exact Dom|unfold Yj;rewrite Mem;exact Cell]. }
exists msg,key,hp;split;[exact R|split;[unfold Yo;rewrite Gl;exact Ptr|split;[exact Bound|split;[exact Low|split;[exact High|unfold Yj;rewrite Mem;exact Slot]]]]].
Qed.
End QbNw.
Module QRQ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ.
Open Scope N_scope.
Lemma Yg1W {F} (s:state 64 F)parent:mapped s ->YH parent ->forall i,i+8<=280 ->i mod 8=0 ->memaddrs s(parent+n2w i)%w.
Proof.
intros[_ D] (Low&Hi&Al)i Fit Mod;rewrite D.
change(2952790016<=w2n parent)in Low;change(w2n parent+280<=2965299200)in Hi.
apply aligned_iff in Al;change(w2n parent mod 8=0)in Al.
pose proof(Yq parent i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n parent+i-sourceBase)/8);split.
- change((parent+n2w i)%w=(n2w sourceBase+n2w((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(parent+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.
End QRQ.
Module QbNx.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QZ QaG QaL Qa0 QaB Qru QU QaYG Qk2 Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import QPH Qud Qmr Qafz Qfw Qay QaP QQ.
Import extra.
Import alist.
Lemma Yg1X {F} f args(s t:state 64 F)r:evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->YYf r ->r=None.
Proof.
intros E Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[[| | | |v| |]|]u];try solve[injection E as<- <-;contradiction].
destruct(negb _);injection E as<- <-;[contradiction|reflexivity].
Qed.
Theorem Yg1Y {F}(s t:state 64 F)bs frame r:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 ->
(forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(Ys8,s)=(r,t) ->YYf r ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Bl Fit Cells Run Good Held;pose proof(Yg1X _ _ s t r Run Good)as ->.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yi guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct(YdU9 s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(O:Ya en(strlit "offset")(n2w 1))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
exact(proj2(YXs en z bs(n2w 1)a val Bl O Fit(Cells a Own)Body)).
Qed.
End QbNx.
Module QbNy.
Import finite_map.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qagu QaN QmO Qafq Qagv QPl QbNx Qmr Qfj Qag QRK Qet QiA Q7H Qah2.
Theorem Yg1Z input ctxt s0 k b s low bs frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YaV b ->YaJ low(globals b) ->(forall a,cells frame a ->w2n a+8<=low) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 ->
(forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->caller_path(Yu0(strlit "txroot"))tx_root_allocation s YaV b ->YlF YaV b(fun u=>holds frame(memory u))YdYK ->holds frame(memory b) ->holds frame(memory s).
Proof.
intros D start Sites At Floor Bound Bl Fit Apart Cut Other Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
apply(Ydtk YaV b frame YdY2(Yu0(strlit "txroot"))YdY4
tx_root_allocation s YaV b C);try assumption;try apply lr0;try exact contextual_prefix_checked.
- intros p H;apply Ydti;apply Bool.orb_true_iff in H as[Lit|Pure];[apply YdY1 in Lit;subst p|exact(YdXs _ _ _ _ Pure)].
intros u v r Site Run Good Own.
destruct(Yal _ _(proj1 Qfj.block_pointer_after_init)YaV b _ u C eq_refl Site)as(_&Same).
apply(Yg1Y u v bs frame r(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Site)));try assumption;rewrite Same;exact Bl.
- intros site caller f args body ls rt Trace Here Check Entry.
pose proof(Yac _ _ _ _ Trace)as Visit.
pose proof(YeU _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
apply Bool.orb_true_iff in Check as[W|Reader].
2:{ exact(Ydtj YaV b _(returning_memory_reader 8)site caller f args body ls rt C(YdXt YaV b frame 8 C)Trace Here Reader Entry). }
pose proof Entry as(vs&_&Lookup&_);rewrite(Yc2 _ _ _ _ C Trace)in Lookup.
apply Bool.orb_true_iff in W as[Paid|Fresh].
+destruct(bool_decide(f=strlit "decode_transaction"))eqn:Test.
*apply bool_decide_spec in Test;subst f.
assert(Fn:FLOOKUP Yh(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
assert(Eq:body=Yi guestFn_decode_transaction)by(eapply(Yaj b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(YdYJ input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
*apply(Other site caller f args body ls rt Trace Here);[unfold YdYK;rewrite Paid,Test;reflexivity|exact Entry].
+apply bool_decide_spec in Fresh;subst f.
assert(Fn:FLOOKUP Yh(strlit "state_fresh_tx")=Some([],(Yi guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
assert(Eq:body=Yi guestFn_state_fresh_tx)by(eapply(Yaj b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(YdXx input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
Qed.
End QbNy.
Module QbNz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qam Qafo Qafp QQx QY Qak QcX QdS QaP Qago Qagp Qagq QtI QaN QmO Qafq Qagr Qags Qagn QafJ QPl Qagx Qagy Qag Qfj Qew Qet QbNy Q7H Qaz Qd0.
Definition Yg1a {F}(start:state 64 F)
(obligation:state 64 F ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->Prop):=forall block b site caller args pl arr mark n(bo bs:word 64),reached QG.entry_call start YiU block ->lreach YiU block site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y1m 2 ->reached YiU block YaV b ->lreach YaV b site caller ->Ya b(strlit "pl")pl ->FLOOKUP(globals caller)YW3=Some(ValWord arr) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->YaJ(w2n bo+88)(globals b) ->w2n(pl+n2w 56)%w+8<=w2n bs ->w2n bs+80<=w2n arr ->w2n(YE bs)+64<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->holds(YdTj pl arr mark n)(memory b) ->obligation b bo bs pl arr mark n.
Definition Yg1b {F}(start:state 64 F):=Yg1a start(fun b bo bs pl arr mark n=>YlF YaV b(fun u=>holds(YdTj pl arr mark n)(memory u))YdYK).
Theorem Yg1c input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->Yg1b start ->YdY8 start.
Proof.
intros D start Sites Writers block b s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held.
destruct(YdY7 input ctxt s0 k block site caller args pl arr D Sites At Path Here Pl Ptr)as(bs&Block&Before&After&Key).
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yal _ _(proj1 Qfj.block_pointer_after_init)YiU block _ b(YP _ _ C _ _ At)eq_refl Reach)as(_&Same).
assert(Bs:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by(now rewrite Same).
apply(Yg1Z input ctxt s0 k b s(w2n bo+88)bs(YdTj pl arr mark n)D Sites(Yn _ _ _ _ _ _ At Reach)Floor).
- intros a Own;specialize(Below a Own);lia.
- exact Bs.
- pose proof(w2n_lt arr);lia.
- intros a[Eq|(j&J& [->| ->])].
+change(a=(pl+n2w 56)%w)in Eq;subst a;left;lia.
+right;rewrite(Yq arr(16*j))by(pose proof(w2n_lt mark);lia);lia.
+right;unfold YpY;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt mark);lia);lia.
- exact Cut.
- assert(Trace:lreach YaV b site caller)by(exact(YdTt _ _ _ _ _ _(YCJ _ _ _ _ _ Cut)Rest)).
assert(Pb:Ya b(strlit "pl")pl).
{ unfold Ya in*;rewrite(YiR(strlit "pl")YaV b site caller ltac:(vm_compute;reflexivity)Trace)in Pl;exact Pl. }
exact(Writers block b site caller args pl arr mark n bo bs At Path Here Which Reach Trace Pb Ptr Bo Bs Floor Before After Key Room Gap Held).
- exact Held.
Qed.
End QbNz.
Module QbO0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).
Import Qmw Qac QGR QTk QGG.
Import QZ QWi QiB.
 
Lemma Yg1d {F}(s:state 64 F)bo arr pl rows n bs ws:w2n pl+64<=w2n bo ->catalog s bo arr pl rows n bs ws ->forall c,c=ws \/c=(pl+n2w 48)%w \/c=(pl+n2w 56)%w ->catalog s bo arr pl rows n bs c.
Proof.
intros Order C.
pose proof C as((_&PlLow&Fit&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&Gap&_) &_).
assert(Word:forall off,16<=off<=56 ->catalog s bo arr pl rows n bs(pl+n2w off)%w).
{ intros off Bound;apply(Yeav s bo arr pl rows n bs ws _ C);rewrite Yq by(pose proof(w2n_lt bo);lia);lia. }
intros c[-> | [-> | ->]];[exact C|apply Word;lia|apply Word;lia].
Qed.
End QbO0.
Module QbO1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaag Qgr QDP QbA QT QU QQ QG Qae Qad Qdc Qas Qaq QaP QaQ.
Open Scope N_scope.
Import QarX Qara QaZP QaW QY QaH QZ Qarb QgU Qcq QaD.
Theorem Yg1e {F}(s t:state 64 F)w bo arr idx suffix stop hp next:withdrawal_tables s bo arr idx w ->Ye6X s w bo arr suffix stop ->Yo s hp ->Yo t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp(w_log w) ->Ye6X t w bo arr suffix stop.
Proof.
intros St(Order&Low&Room&Rows&h&a&d&e&Ph&Top&Group)Hp Next Grow D B Frame.
unfold Yo in Ph;rewrite Hp in Ph;injection Ph as<-.
destruct St as(old&aa&dd&ee&P&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_).
assert(End:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Order|split;[exact Low|split;[exact Room|split]]].
- apply(Ye6Y s t w suffix stop Rows End D);intros b n cell[(-> & ->)|(-> & ->)] [L H];apply Frame;lia.
- exists next,a,d,e;split;[exact Next|split;[lia|]].
eapply(YczK s t hp next _ _ Group Grow D B);intros x Bound Away;apply(Frame x Bound).
apply(Away(w_log w)YJ);left;unfold YXl,Yczo,journal_output_regions;auto 8.
Qed.
End QbO1.
Module QbO2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qarb QbO1 QAD Qaam Qay.
Theorem Yg1f {F}(s t:state 64 F)bo arr idx w dest key val ret suffix stop:mapped s ->withdrawal_tables s bo arr idx w ->Ye6X s w bo arr suffix stop ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ye6X t w bo arr suffix stop.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYF(Yi guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y2z s en).
{ intros k Mem;rewrite G;cbn[YwN List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4S s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yg1e s en w bo arr idx suffix stop hp next State Passive H Hn(proj1 Span)D B Write)as Entry.
pose proof(Ye6Z en fin bo arr idx w suffix stop dest key val rv(path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(Ye6X(Yl t)w bo arr suffix stop);rewrite Frame;exact Out.
Qed.
Lemma Yg1g {F}(s t:state 64 F)bo arr idx w f key v addr val suffix stop:mapped s ->withdrawal_tables s bo arr idx w ->Ye6X s w bo arr suffix stop ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YEf f key v,s)=(None,t) ->Ye6X t w bo arr suffix stop.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YEg f)=Some(ValWord(YJh w f)))by(destruct f;first[eapply YB7;[exact Bs|exact Bslot]|eapply YB7;[exact Ts|exact Rd]|eapply YB7;[exact Ts|exact Wr]]).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YEg f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4k bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YJh w f=w_bt w \/YJh w f=w_rd w \/YJh w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ye6X en w bo arr suffix stop)by(exact Pass).
change(Ye6X z w bo arr suffix stop);destruct f;first[exact(Ye6Z en z bo arr idx w suffix stop _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|exact(Yg1f en z bo arr idx w _ addr val rv suffix stop M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbO2.
Module QbO3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qar QDP Qgr Qcq QaD QgU Qb1 Qdc Qbq QcK Qbd QaW Qad Qae QZ Qbs Qcm Qaq QY QaH QRX.
Open Scope N_scope.
Import Qarb QA4 Qbe QHq Qatz QbP.
Inductive withdrawal_layout_kind:Type:=
|PassiveLayout(suffix stop:word 64)
|ActiveLayout(payload rows count:word 64)(builder:builder_region)
|IndexedLayout(payload rows count buf:word 64).
Definition Yg1h {F} layout(s:state 64 F)w bo arr:=match layout with|PassiveLayout suffix stop=>Ye6X s w bo arr suffix stop|ActiveLayout pl rows n builder=>Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder|IndexedLayout pl rows n buf=>Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
YEh s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf
end.
Lemma Yg1i {F}(s t:state 64 F)pl rows n bo arr w builder:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yg1h(ActiveLayout pl rows n builder)s w bo arr ->Yg1h(ActiveLayout pl rows n builder)t w bo arr.
Proof.
intros M G D B Gr;apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite M,G|exact D|exact B].
Qed.
Lemma Yg1j {F}(s t:state 64 F)pl rows n bo arr w buf:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yg1h(IndexedLayout pl rows n buf)s w bo arr ->Yg1h(IndexedLayout pl rows n buf)t w bo arr.
Proof.
intros M G D B(Group&Index);split;[exact(Yg1i s t pl rows n bo arr w(BuilderKeyBuffer buf)M G D B Group)|].
pose proof Group as(hp&old&fresh&H&A&Hi&_).
apply(YeDO s t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)hp hp buf Group H);try assumption;try lia;try now rewrite G;try solve[intros;now rewrite M].
all:try solve[unfold Yo;rewrite G;exact H].
all:try solve[split;lia].
intros x _ _;exact(f_equal(fun m:word 64 ->_=>m x)M).
Qed.
End QbO3.
Module QbO4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QDP Qgr Qcq QaD QgU Qb1 Qdc Qbq QcK Qbd QaW Qad Qae QZ Qbs Qcm Qaq QY QaH.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import QiS QQ QG QN QT QbQ QDP Qbq Qac QU Qas QaQ.
Theorem Yg1k {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(block:bool)spec dest key value ret:Ya1 s bs pl rows n bo arr tx log builder ->List.In spec(if block then block_rows++[YaF]else tx_rows) ->record_key_size spec=20 ->Yj s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya1 t bs pl rows n bo arr tx log builder.
Proof.
intros Group In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(proj1(Yd0S s t bs pl rows n bo arr tx log builder block spec dest key value ret Group In Field M Tab K V
ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Run)).
rewrite Width;exact(Yxw bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary Yg1l {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret:withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)log builder ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya1 t(w_bs w)pl rows n bo arr(w_ts w)log builder.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&
(_&Block) & (_&Read) & (_&Write) &Rest)Group Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yg1k s t _ _ _ _ _ _ _ _ _ true YaF _ key value ret Group
ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yg1k s t _ _ _ _ _ _ _ _ _ false(Build_record_table 8 20 24 32)_ key value ret Group
ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yg1k s t _ _ _ _ _ _ _ _ _ false(Build_record_table 16 20 24 32)_ key value ret Group
ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbO4.
Module QbO5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qarb QbO1 QAD Qaam Qay Qb1 Qauq QbO4.
Theorem Yg1m {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya1 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYF(Yi guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y2z s en).
{ intros k Mem;rewrite G;cbn[YwN List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4S s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeFg s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
pose proof(Yg1l en fin pl rows n bo arr idx w _ builder dest key val rv In Entry Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(Ya1(Yl t)(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder);rewrite Frame;exact Out.
Qed.
Lemma Yg1n {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YEf f key v,s)=(None,t) ->Ya1 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YEg f)=Some(ValWord(YJh w f)))by(destruct f;first[eapply YB7;[exact Bs|exact Bslot]|eapply YB7;[exact Ts|exact Rd]|eapply YB7;[exact Ts|exact Wr]]).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YEg f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4k bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YJh w f=w_bt w \/YJh w f=w_rd w \/YJh w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder)by(exact Pass).
change(Ya1 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder);destruct f;first[exact(Yg1l en z pl rows n bo arr idx w _ builder _ addr val rv S PassEn D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yg1m en z bo arr idx w _ addr val rv pl rows n builder M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbO5.
Module QbO6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QDP Qgr Qcq QaD QgU Qb1 Qdc Qbq QcK Qbd QaW Qad Qae QZ Qbs Qcm Qaq QY QaH.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import QiS QQ QG QN QT QbQ QDP Qbq Qac QU Qas QaQ Qau2 QHq.
Theorem Yg1o {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(block:bool)spec dest key value ret buf:Ya1 s bs pl rows n bo arr tx log builder ->YEh s bs pl rows n bo arr tx log builder buf ->List.In spec(if block then block_rows++[YaF]else tx_rows) ->record_key_size spec=20 ->Yj s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YEh t bs pl rows n bo arr tx log builder buf.
Proof.
intros Group Index In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(YeDS s t bs pl rows n bo arr tx log builder block spec dest key value ret buf Group In Field M Tab K V
ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Index Run).
rewrite Width;exact(Yxw bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary Yg1p {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret buf:withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)log builder ->YEh s(w_bs w)pl rows n bo arr(w_ts w)log builder buf ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YEh t(w_bs w)pl rows n bo arr(w_ts w)log builder buf.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&
(_&Block) & (_&Read) & (_&Write) &Rest)Group Index Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yg1o s t _ _ _ _ _ _ _ _ _ true YaF _ key value ret buf Group Index
ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yg1o s t _ _ _ _ _ _ _ _ _ false(Build_record_table 8 20 24 32)_ key value ret buf Group Index
ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yg1o s t _ _ _ _ _ _ _ _ _ false(Build_record_table 16 20 24 32)_ key value ret buf Group Index
ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbO6.
Module QbO7.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QDP Qgr Qcq QaD QgU Qb1 Qdc Qbq QcK Qbd QaW Qad Qae QZ Qbs Qcm Qaq QY QaH.
Open Scope N_scope.
Import QHq Qcj Qas QbA Qa9 Qa3 QbP QbQ.
Lemma Yg1q {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next buf:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in
Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->Y2z s t ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YEh s bs pl rows n bo arr tx log builder buf ->YEh t bs pl rows n bo arr tx log builder buf.
Proof.
intros bs tx log(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State H Ht Al Span Gl D B W Name Live;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YJ(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch).
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Gr':YdQ t next owns(old++fresh)).
{ apply(YczK s t hp next _ _ Gr(proj1 Span)D B);intros x Earlier Apart';apply(W x Earlier).
apply(Apart' log YJ);left;unfold Ybq;right;right;right;left;right;auto. }
assert(Bo:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
intros h xs ys P B' T' G;unfold Yo in P;rewrite Ht in P;injection P as<-.
destruct(Yp3 t next next bs tx _ _ old fresh xs ys _ _ Bo Tf Gr' B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(YfL s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros b len x Seg Cell;pose proof(Yde s hp r b len Ready Seg).
unfold YB in Cell;apply W;unfold log;lia.
Qed.
End QbO7.
Module QbO8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qarb QbO1 QAD Qaam Qay Qb1 Qauq QbO4 QbO6 QbO7 QbP QHq.
Theorem Yg1r {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder buf:mapped s ->withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YEh s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->YEh t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M State Passive Index Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYF(Yi guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y2z s en).
{ intros k Mem;rewrite G;cbn[YwN List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4S s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeFg s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg1q s en pl rows n bo arr idx w builder hp next buf Passive State H Hn Al Span Gl D B Write Name Index)as Indexed.
pose proof(Yg1p en fin pl rows n bo arr idx w _ builder dest key val rv buf In Entry Indexed Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(YEh(Yl t)(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf);rewrite Frame;exact Out.
Qed.
Lemma Yg1s {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder buf:mapped s ->withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YEh s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YEf f key v,s)=(None,t) ->YEh t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M W Pass Index Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YEg f)=Some(ValWord(YJh w f)))by(destruct f;first[eapply YB7;[exact Bs|exact Bslot]|eapply YB7;[exact Ts|exact Rd]|eapply YB7;[exact Ts|exact Wr]]).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YEg f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4k bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YJh w f=w_bt w \/YJh w f=w_rd w \/YJh w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder)by(exact Pass).
change(YEh z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf);destruct f;first[exact(Yg1p en z pl rows n bo arr idx w _ builder _ addr val rv buf S PassEn Index D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yg1r en z bo arr idx w _ addr val rv pl rows n builder buf M S PassEn Index D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbO8.
Module QZj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG Qarb QbO2 QbO1 QbO3 QbO5 Qauq Qb1 QbO8 Qar.
Section PassiveCommit.
Variable layout:withdrawal_layout_kind.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=withdrawal_tables s bo arr idx w/\Yg1h layout s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:Yl t=Yl s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof. intros E S;destruct layout;change(withdrawal_complete_tables_layout(Yl t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@Yd4j F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B(St&Pass);split;[exact(Yd4k bo arr idx w s t Mem G D B St)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf].
3:{ exact(Yg1j s t pl rows n bo arr w buf Mem G D B Pass). }
2:{ exact(Yg1i s t pl rows n bo arr w builder Mem G D B Pass). }
destruct St as(hp&a&d&e&H&Rest);assert(Ht:Yo t hp)by(unfold Yo;now rewrite G).
eapply(Yg1e s t w bo arr idx suffix stop hp hp);[exists hp,a,d,e;exact(conj H Rest)|exact Pass|exact H|exact Ht|lia|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YEf f key v,s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M(W&P)L H K V Run;split;[exact(Yd4n s t bo arr idx w f key v addr val M W L H K V Run)|destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg1g s t bo arr idx w f key v addr val suffix stop M W P L H K V Run)|exact(Yg1n s t bo arr idx w f key v addr val pl rows n builder M W P L H K V Run)|split;[exact(Yg1n s t bo arr idx w f key v addr val pl rows n(BuilderKeyBuffer buf)M W(proj1 P)L H K V Run)|exact(Yg1s s t bo arr idx w f key v addr val pl rows n(BuilderKeyBuffer buf)buf M W(proj1 P)(proj2 P)L H K V Run)]]].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yi guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaD(YEf TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(complete_tables_at_frame_layout u t _ _ _ _(YjL _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(Yzu(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd4p s t(strlit "set_account")e1 e2(Yi guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->evaluate(Yi guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(YPy s t ret M(Yd4i _ _ _ _ _(proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaD(Yzu(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd4o s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yi guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Clear);exact A).
destruct(YaD(Yzu(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(complete_tables_at_frame_layout z t _ _ _ _(YjL _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YQ _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yi guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaD(Yzu(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Write);exact A).
destruct(Ybb _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q b last ret eq_refl Tail)as(z&Test&End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(YjL _ _ _ _ End)).
destruct(Yqs _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd4o b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yi guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End PassiveCommit.
Definition Yg1t(suffix stop:word 64) {F:Type} := @withdrawal_complete_tables_layout(PassiveLayout suffix stop)F.
End QZj.
Module QbO9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qar QDP Qgr Qcq QaD QgU Qb1 Qdc Qbq QcK Qbd QaW Qad Qae QZ Qbs Qcm Qaq QY QaH.
Open Scope N_scope.
Import QHq Qcj Qas QbA Qa9 Qa3 QbP QbQ Qez Qb30 Qig Qfd Qd8 QTx Qdh Qhz QauC QQ.
Import Parameters.
Theorem Yg1u {F}(s t:state 64 F)pl rows n bo arr idx w hp next buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yo s hp ->Yo t next ->w2n hp<=w2n next<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->w2n log+YJ<=floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State(h0&parts&records&zones&Dir&Snap&Live&Floor&Bound&Regions)H Ht Span D B W Name Accounts Limit.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1 Dir)as Ph0;unfold Yo in Ph0;rewrite H in Ph0;injection Ph0 as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YJ(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch&Protected).
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log YJ).
{ left;unfold Ybq;right;right;right;left;right;auto. }
assert(Bo:YnI s t bs 80).
{ split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]. }
assert(Tf:YnI s t tx 72).
{ split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q&Frame).
pose proof(Yde s hp q base len Q Seg)as(_&LimitQ).
pose proof(Frame log YJ base len Journal Seg)as Out.
unfold YB in Cell;unfold YV in Out;apply W;lia. }
destruct(YeC2 s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D B Bo Tf Keep)as(Bt' &Tt' &After).
exists next,parts,records,zones;split.
- exact(YeoY s t hp next directory parts records zones floor log M Dir Floor Limit Ht(proj1 Span)D B Accounts W).
- split.
+exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs&ys&X&Y&Old&Separated).
destruct(Yp3 s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold Yo in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as<-.
destruct(Yp3 t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(YfL s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(Yde s hp r base len Ready Seg).
unfold YB in Cell;apply W;unfold log;lia.
Qed.
End QbO9.
Module QbOA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qar QDP Qgr Qcq QaD QgU Qb1 Qdc Qbq QcK Qbd QaW Qad Qae QZ Qbs Qcm Qaq QY QaH.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import QiS QQ QG QN QT QbQ QDP Qbq Qac QU Qas QaQ Qau2 QHq QDa Qez Qaz.
Theorem Yg1v {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)spec dest key value ret:let builder:=BuilderKeyBuffer buf in
Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In spec(if block then block_rows++[YaF]else tx_rows) ->record_key_size spec=20 ->Yj s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder Group Catalog Cell Buf Code In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(YeFw s t bs pl rows n bo arr tx log buf cell directory floor block spec dest key value ret Group Catalog Cell Buf Code
In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Run).
intros h xs ys B Y Gr a Q;rewrite Width in Q.
destruct(Yxw bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)a Q)as(b&len&R&C);exists b,len;auto.
Qed.
Corollary Yg1w {F}(s t:state 64 F)pl rows n bo arr idx w buf cell directory floor dest key value ret:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
withdrawal_tables s bo arr idx w ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&
(_&Block) & (_&Read) & (_&Write) &Rest)Group Catalog Cell Buf Code Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yg1v s t bs pl rows n bo arr tx log buf cell directory floor true YaF _ key value ret Group Catalog Cell Buf Code
ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yg1v s t bs pl rows n bo arr tx log buf cell directory floor false(Build_record_table 8 20 24 32)_ key value ret Group Catalog Cell Buf Code
ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yg1v s t bs pl rows n bo arr tx log buf cell directory floor false(Build_record_table 16 20 24 32)_ key value ret Group Catalog Cell Buf Code
ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbOA.
Module QbOB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qarb QbO1 QAD Qaam Qay Qb1 Qauq QbO4 QbO6 QbO7 QbP QHq Qez QbO9 QbOA Qaz Qar.
Theorem Yg1x {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->withdrawal_tables s bo arr idx w ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n log+YJ<=floor ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M State Group Catalog Cell Buf Code Floor Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYF(Yi guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y2z s en).
{ intros k Mem;rewrite G;cbn[YwN List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4S s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeFg s en pl rows n bo arr idx w builder hp next Group State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg1u s en pl rows n bo arr idx w hp next buf cell directory floor
M Group State Catalog H Hn Span D B Write Name Accounts Floor)as Current.
apply(withdrawal_scan_catalog_frame fin t bs pl rows n bo arr tx log buf cell directory floor Frame).
exact(Yg1w en fin pl rows n bo arr idx w buf cell directory floor dest key val rv
In Entry Current Cell Buf Code Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call).
Qed.
Lemma Yg1y {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->withdrawal_tables s bo arr idx w ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n log+YJ<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n bs ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YEf f key v,s)=(None,t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M W Pass Catalog Cell Buf Code Floor Lo End K V Run.
pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YEg f)=Some(ValWord(YJh w f)))by(destruct f;first[eapply YB7;[exact Bs|exact Bslot]|eapply YB7;[exact Ts|exact Rd]|eapply YB7;[exact Ts|exact Wr]]).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YEg f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4k bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YJh w f=w_bt w \/YJh w f=w_rd w \/YJh w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya1 en bs pl rows n bo arr tx log builder)by(exact Pass).
assert(Cat:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor).
{ exact(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor eq_refl Catalog). }
apply(withdrawal_scan_catalog_frame z(set_locals(locals s)z)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
destruct f;first[exact(Yg1w en z pl rows n bo arr idx w buf cell directory floor _ addr val rv
S PassEn Cat Cell Buf Code D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yg1x en z bo arr idx w _ addr val rv pl rows n buf cell directory floor
M S PassEn Cat Cell Buf Code Floor D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbOB.
Module Q0e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG Qarb QbO2 QbO1 QbO3 QbO5 Qauq Qb1 QbO8 QbOB QbO9 Qez QZj Qaz Qar.
Definition Yg1z {F}(s:state 64 F)bo arr idx w pl rows n buf cell directory floor:=withdrawal_complete_tables_layout(IndexedLayout pl rows n buf)s bo arr idx w/\
withdrawal_scan_catalog s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Section CatalogCommit.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YJ<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg1z s bo arr idx w pl rows n buf cell directory floor.
Lemma Y45 {F}(s t:state 64 F):Yl t=Yl s ->catalog_complete s ->catalog_complete t.
Proof.
intros Frame(Tables&Catalog);split.
- exact(complete_tables_at_frame_layout(IndexedLayout pl rows n buf)s t bo arr idx w Frame Tables).
- exact(withdrawal_scan_catalog_frame s t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor Frame Catalog).
Qed.
Lemma Yg20 {F}(s t:state 64 F):mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->catalog_complete s ->catalog_complete t.
Proof.
intros M Mem G D B(Tables&Catalog);split.
- exact(complete_tables_same_layout(IndexedLayout pl rows n buf)bo arr idx w s t Mem G D B Tables).
- pose proof(proj1 Tables)as(hp&a&d&e&H&_&High&_).
refine(Yg1u s t pl rows n bo arr idx w hp hp buf cell directory floor
M(proj1(proj2 Tables)) (proj1 Tables)Catalog H
ltac:(unfold Yo;rewrite G;exact H)ltac:(lia)D B _ ltac:(now rewrite G)ltac:(now rewrite G)JournalFloor).
unfold Yxo;intros x _ _;exact(f_equal(fun data=>data x)Mem).
Qed.
Lemma Yg21 {F}(s t:state 64 F)f key v addr val:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YEf f key v,s)=(None,t) ->catalog_complete t.
Proof.
intros M(Tables&Catalog)Lo Hi K V Run;split.
- exact(write_complete_return_layout(IndexedLayout pl rows n buf)s t bo arr idx w f key v addr val M Tables Lo Hi K V Run).
- exact(Yg1y s t bo arr idx w f key v addr val pl rows n buf cell directory floor
M(proj1 Tables)(proj1(proj2 Tables))Catalog CellFit BufFit CodeFit JournalFloor Lo Hi K V Run).
Qed.
Lemma Yg22 {F}(s t:state 64 F)addr val ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yi guestFn_set_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(YaD(YEf TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(Y45 u t(YjL _ _ _ _ End));exact(Yg21 s u TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma Yg23 {F}(s t:state 64 F)addr val e1 e2:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(Yzu(strlit "set_account")[e1;e2],s)=(None,t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(Yd4p s t(strlit "set_account")e1 e2(Yi guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(Y45 fin t Exit(Yg22 en fin addr val rv Me(Y45 s en Entry W)Lo Hi K Va E)).
Qed.
Lemma Yg24 {F}(s t:state 64 F)ret:mapped s ->catalog_complete s ->evaluate(Yi guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Run;pose proof(YPy s t ret M(Yd4i _ _ _ _ _(proj1(proj1 S)))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Yg20 s t M Mem Gl D B S).
Qed.
Lemma Yg25 {F}(s t:state 64 F)addr ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A Run.
destruct(YaD(Yzu(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd4o s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yi guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(Y45 fin u Exit(Yg24 en fin v Me(Y45 s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Clear);exact A).
destruct(YaD(Yzu(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(Y45 z t(YjL _ _ _ _ End));exact(Yg23 u z addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YQ _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem Yg26 {F}(s t:state 64 F)addr val ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yi guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A V Run;destruct(YaD(Yzu(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yg23 s u addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Write);exact A).
destruct(Ybb _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:catalog_complete b)by(exact(Yg20 u b Mu Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q b last ret eq_refl Tail)as(z&Test&End)end.
eapply(Y45 z);[exact(YjL _ _ _ _ End)|].
destruct(Yqs _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd4o b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yi guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(Y45 fin z Exit(Yg25 en fin addr v0 Me(Y45 b en Entry Up)Lo Hi Addr E)).
Qed.
End CatalogCommit.
End Q0e.
Module QbOC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qqq QAc Qaur QHq QbO7 QbP.
Example empty_keeps_index:forallb(Qag.entry_ok(Yag false)empty_account_family)(functions guestAst)=true/\keeps_key(Yag false)empty_account_family Ygj=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qauq Qb1.
Theorem Yg27 {F}(start s t:state 64 F)bo arr idx w pl rows n builder buf:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygj s ->withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YEh s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->evaluate(Ygj,s)=(None,t) ->YEh t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M Base Site St Group Index Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:Ygg s).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ygj,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Yc5 s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbVk(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg1q s t pl rows n bo arr idx w builder hp next buf Group St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yar _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(YcaX s t hp Ms Hp Hi Run);lia.
- exact(Yar _ _(proj1 empty_keeps_index) (Ygj,s)(proj1 Ms)(proj2 empty_keeps_index)_ _ Run).
Qed.
End QbOC.
Module QbOD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k YqG)(functions guestAst)&&keeps_key k YqG after_block_read)YwN=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yh.
Import Qarb.
Theorem Yg28 input ctxt s0 k en last bo arr idx w nib lower rv suffix stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->Ye6X en w bo arr suffix stop ->w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ye6X last w bo arr suffix stop.
Proof.
intros D start At St(Slo&BaseLow&Room&Rows&h&aa&dd&ee&P0&Top&Group)Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&Out&Bslot&Rd&Wr&Sto&Root&Sep&Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
unfold Yo in P0;rewrite Hp in P0;injection P0 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(FitTx:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Slo|split;[exact BaseLow|split;[exact Room|split]]].
- apply(Ye6Y en last w suffix stop Rows FitTx Dom);intros b n cell[(-> & ->)|(-> & ->)] [L Hx];apply Old;lia.
- exists next,aa,dd,ee;split;[exact H|split;[lia|]].
apply(Yxd en last hp next _ _ Group(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Yde en hp row b n(proj1(proj1 Group row In))Seg)as(L&R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yx Ymt]in L;lia.
Qed.
End QbOD.
Module QbOE.
Import QCn Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qkn QuU QbT Qaj.
Local Opaque guestAst Yh.
Import QZj QbOD QbO3 Qog.
Section Lift.
Variable layout:withdrawal_layout_kind.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaD(YEf BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply((complete_tables_at_frame_layout layout)u t _ _ _ _(YjL _ _ _ _ End));exact((write_complete_return_layout layout)s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout layout)en bo arr idx w ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout layout)last bo arr idx w) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaD(YdZ 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof((write_complete_return_layout layout)s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmT opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4s _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact((complete_tables_at_frame_layout layout)u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout layout)m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm((complete_tables_at_frame_layout layout)u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Ypq _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact((complete_tables_at_frame_layout layout)z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me((complete_tables_at_frame_layout layout)z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout layout)last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout layout)f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(Yn _ _ _ _ _ _ Site Here)as Visit.
destruct(YEv input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof(proj1 W)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
split;[exact(Yd4t input ctxt s0 k en last bo arr idx w nib lower v D(Yn _ _ _ _ _ _ Out Visit)(proj1 W)Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n YG<=w2n(w_bs w))by(destruct(proj1 W)as(h&aa&dd&ee&_&_&_&_&_&_&_&_&_&_&_&_&_&Floor&_);exact Floor).
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg28 input ctxt s0 k en last bo arr idx w nib lower v suffix stop D(Yn _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W)Order Nib Above U P End ltac:(lia))| |].
- apply(Yd7h input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder nib v D(Yn _ _ _ _ _ _ Out Visit)Nib Above U P(proj2 W));[exact Floor'|exact End|lia].
- split.
+apply(Yd7h input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D(Yn _ _ _ _ _ _ Out Visit)Nib Above U P(proj1(proj2 W)));[exact Floor'|exact End|lia].
+apply(YeF7 input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf D(Yn _ _ _ _ _ _ Out Visit)Nib Above U P(proj1(proj2 W))(proj2(proj2 W)));[exact Floor'|exact End|lia].
Qed.
End Lift.
End QbOE.
Module QbOF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qqq QAc Qarb QbO1.
Theorem Yg29 {F}(start s t:state 64 F)bo arr idx w suffix stop:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygj s ->withdrawal_tables s bo arr idx w ->Ye6X s w bo arr suffix stop ->evaluate(Ygj,s)=(None,t) ->Ye6X t w bo arr suffix stop.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:Ygg s).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ygj,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Yc5 s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbVk(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg1e s t w bo arr idx suffix stop hp next St Pass Hp Pt Size Dom Byte).
intros x Old _;apply(YcaX s t hp Ms Hp Hi Run);lia.
Qed.
End QbOF.
Module QbOG.
Import QbOC Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qkn QuU QbT Qaj.
Local Opaque guestAst Yh.
Import QbOE QD1 Qqq Qfc QbOF QZj QbO3 Qaur.
Section Complete.
Variable layout:withdrawal_layout_kind.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_account)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yv1 in Run,Site.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Here((complete_tables_at_frame_layout layout)s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Z)as B.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply((complete_tables_at_frame_layout layout)mid t _ _ _ _(eq_trans Exit(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yas out Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(Ye8I start b mid bo arr idx w M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)Call)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg29 start b mid bo arr idx w suffix stop M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call)|exact(YeFh start b mid bo arr idx w pl rows n builder M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call)|split;[exact(YeFh start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))Call)|exact(Yg27 start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)buf M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))(proj2(proj2 B))Call)]].
Qed.
End Complete.
End QbOG.
Module QbOH.
Import QbO7 Qar QbP.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ QbOG QZj QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Section Complete.
Variable layout:withdrawal_layout_kind.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:withdrawal_complete_tables_layout layout s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->Y2z s t ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp(w_log w) ->
(match layout with IndexedLayout _ _ _ _=>FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false)|_=>True end) ->withdrawal_complete_tables_layout layout t bo arr idx w.
Proof.
intros(St&Pass)H N A Span Gl D B W Name;split;[exact(Yd4S s t bo arr idx w hp next St H N A Span Gl D B W)|destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg1e s t w bo arr idx suffix stop hp next St Pass H N(proj1 Span)D B W)|exact(YeFg s t pl rows n bo arr idx w builder hp next Pass St H N A Span Gl D B W)|split;[exact(YeFg s t pl rows n bo arr idx w(BuilderKeyBuffer buf)hp next(proj1 Pass)St H N A Span Gl D B W)|exact(Yg1q s t pl rows n bo arr idx w(BuilderKeyBuffer buf)hp next buf(proj1 Pass)St H N A Span Gl D B W Name(proj2 Pass))]]].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd4b,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yas out Yd4b b)in Next.
assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye8c&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaD YY1 YV6 b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdVt b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YV6 u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeS _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSR _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwT st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YwT mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4d st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdVr b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YwN List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- destruct layout;try exact Logic.I;rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Yc5 b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YD7];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybl _ _ _ _ StoreRun))as Lmid.
destruct(YaD(Yzu(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd4p mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout layout)f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(YjL _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout layout)en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout layout)mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End QbOH.
Module QbOI.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Parameters.
Import QT QN Qg5 QZ QRF.
Open Scope N_scope.
Definition withdrawal_row_address rows j:=(Ygr rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input(rows bs:word 64)j count:sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,Ygr;rewrite Yq by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=Yzu(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Definition withdrawal_iteration:=match Yi guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
End QbOI.
Module Q0l.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ QbOG QZj QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import QbOH QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Variable layout:withdrawal_layout_kind.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Ygr rows(n2w j)44) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yh)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybe s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzu;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change((withdrawal_complete_tables_layout layout)z bo arr idx w);exact((output_withdrawal_credit_complete_layout layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout layout)s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w:
(withdrawal_complete_tables_layout layout)s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 S)as(hp&a&d&e&H&Al&Hi&_).
apply((complete_tables_across_journal_layout layout)s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yo;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[YwN List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
- destruct layout;try exact Logic.I;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yyq _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuA s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Yyq _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YOD)=_=>set(b:=YOD)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Ye8e _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya3 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Ygr rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yas out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya3 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout layout)last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout layout)after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc7s s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfT withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhO(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhO(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhO(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CompleteRows.
Definition Yg2A(suffix stop:word 64) := @withdrawal_loop_complete_layout(PassiveLayout suffix stop).
End Q0l.
Module Q0W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qkn QasC QuU QbT Qaj.
Local Opaque guestAst Yh.
Import QasD QD1 Qqq Qfc Qaah QMh QgA Qbc QaC QaB QdI Qi6 Qpm Qbm.
Import QaB QgA Qad QagP QgG Qfc Qac Qbe Qaai Qon QGG QasG Qaw QJ QaX Qd7.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import QasH QasI QasJ QaL Qda QasK Qg5 QaIm Qak QaN.
Import alist.
Import QasL QasM QiP Qa0 QdP QZ2 Qds Qii Qasb.
Theorem Yg2B input ctxt s0 k out bo arr idx w rows n lower cell nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->w2n nib+64<=w2n cell ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Before Journal Below.
exact(Ye9F input ctxt s0 k out bo arr idx w rows n lower cell nib D Out Order Lo Size Cap U P Front(or_introl(conj Before Journal))Below).
Qed.
End Q0W.
Module Q0F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaZP Qk2 Qcq QaD Qf0 Q3e QaQ QaW QdQ QbA Qd4 Q79 QaH QY Qa3 Qas Qfh QaI QarY Qad QaP Qan.
Open Scope N_scope.
Import QarZ QDP Qc2 QG QQ QN QJ Qai Q41 QaZO Qae QaM QjR Qbv.
Import Qarb Qara Qa7 QeH Qag Qgr ProtectedGlobal QU Qaf.
Theorem Yg2C {F}(start s t:state 64 F)lower bo arr idx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->YFw s bo arr idx ->exists w suffix stop,withdrawal_tables t bo arr idx w/\Ye6X t w bo arr suffix stop.
Proof.
intros M B At U P Cut Run S;destruct(Yczq start s t lower bo arr idx M B At U P Cut Run S)as(w&State).
destruct(Ye6U start s t lower bo arr idx M B At U P Cut Run S)as(stop&buf&log&bs&bt&ts&Sk0&J0&Bs&Bt&Ts&Hp&rd&wr&storage&a&d&e&Rd&Wr&St&Lr&Lw&Ls&End&suffix&Low&High&Rows&Group).
exists w,suffix,stop;split;[exact State|].
destruct State as(old&aa&dd&ee&H&Al&Fit&Sk&J&Cap&Bs' &Ts' &_&_&_&_&_&Floor&Gap&Gap2&_&_&_&_&_&Bt' &Rd' &Wr' &St' &_).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Skeep:FLOOKUP(globals t)sk_key=FLOOKUP(globals s)sk_key).
{ pose proof initialized_tail_checked as(_&_&_&_&_&Closed&_).
exact(Yar _ _ Closed(_,s)C(eq_refl:keeps_key sk_key Ydm Qc2.fresh_tx_call=true)_ _ Run). }
destruct journal_globals_fixed as[(_&Fixed)_].
pose proof(Yar _ _ Fixed(_,s)C(eq_refl:keeps_key(strlit "journal")Ydm Qc2.fresh_tx_call=true)_ _ Run)as Jkeep.
change(FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))in Jkeep.
rewrite Skeep,Sk0 in Sk;injection Sk as EQ;subst buf;rewrite Jkeep,J0 in J;injection J as EQ;subst log.
rewrite Bs' in Bs;injection Bs as EQ;subst bs;rewrite Ts' in Ts;injection Ts as EQ;subst ts.
destruct Bt as(_&BT);rewrite(proj2 Bt')in BT;injection BT as EQ;subst bt.
destruct Rd as(_&RD);rewrite(proj2 Rd')in RD;injection RD as EQ;subst rd.
destruct Wr as(_&WR);rewrite(proj2 Wr')in WR;injection WR as EQ;subst wr.
destruct St as(_&ST);rewrite(proj2 St')in ST;injection ST as EQ;subst storage.
change(w2n YG)with 2701132496 in Floor.
split;[lia|split;[lia|split;[lia|split;[exact Rows|exists stop,a,d,e;split;[exact Hp|split;[lia|exact Group]]]]]].
Qed.
End Q0F.
Module QbOJ.
Import QCn Qar Qb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qkn QuU QbT Qaj.
Local Opaque guestAst Yh.
Import QZj QbOD QbO3 Qog.
Import Q0e QsO QsG Qd8 QdW Qez Qdh Qar QXQ Qaz.
Section CatalogReads.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YJ<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg1z s bo arr idx w pl rows n buf cell directory floor.
Local Abbreviation AtFrame:= (Y45 bo arr idx w pl rows n buf cell directory floor).
Local Abbreviation Write:= (Yg21 bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor).
Lemma Yg2D {F}(s t:state 64 F)addr rv:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Run;destruct(YaD(YEf BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply(AtFrame u t(YjL _ _ _ _ End));exact(Write s u BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem Yg2E {F}(s t:state 64 F)addr rv:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_complete en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_complete last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaD(YdZ 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(Write s u TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmT opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4s _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(Write m z TransactionRead keyexp one addr(n2w 1)Mm(AtFrame u m Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Ypq _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(Yg2D en f addr r Me(AtFrame z en Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.
Theorem Yg2F input ctxt s0 k out s t addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site St Order CatalogFloor Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(Yg2E s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here(Tables&Catalog)End Ct;pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(bs&nib&B&Nib&Above).
pose proof(proj1 Tables)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
assert(Front:w2n YG<=w2n(w_bs w)).
{ destruct(proj1 Tables)as(h&aa&dd&ee&H0&A0&Max&K0&J0&Cap0&B0&T0&Low&KeyEnd&LogEnd&OutEnd&TxEnd&StartFloor&_);exact StartFloor. }
assert(Group:Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf))by(exact(proj1(proj2 Tables))).
assert(Ct':lower<=clock last)by(lia).
split.
- split.
+exact(Yd4t input ctxt s0 k en last bo arr idx w nib lower v D Visit(proj1 Tables)Order Nib Above U P End Ct').
+split.
*exact(Yd7h input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D Visit Nib Above U P Group Front End Ct').
*exact(YeF7 input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf D Visit Nib Above U P Group(proj2(proj2 Tables))Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,Yen en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yu2 en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeF6 input ctxt s0 k en last lower h0 directory parts records zones(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeF9 input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End CatalogReads.
End QbOJ.
Module QbOK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qqq QAc QD1 Qaur QHq QbO7 QbP.
Example empty_keeps_index:forallb(Qag.entry_ok(Yag false)empty_account_family)(functions guestAst)=true/\keeps_key(Yag false)empty_account_family Ygj=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qauq Qb1.
Import QbO9 Qez Qar QbOJ Q0e QbOC Qaz QbT Qaj Qfc.
Example empty_keeps_catalog:forallb(Qag.entry_ok(strlit "bal_accounts")empty_account_family)(functions guestAst)=true/\
keeps_key(strlit "bal_accounts")empty_account_family Ygj=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yg2G {F}(start s t:state 64 F)bo arr idx w pl rows n buf cell directory floor:let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygj s ->withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->withdrawal_scan_catalog s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n(w_log w)+YJ<=floor ->evaluate(Ygj,s)=(None,t) ->withdrawal_scan_catalog t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Proof.
intros builder M Base Site St Group Catalog FloorBound Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:Ygg s).
{ exists hp;split;[exact Hp|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ygj,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Yc5 s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbVk(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yg1u s t pl rows n bo arr idx w hp next buf cell directory floor
Ms Group St Catalog Hp Pt(conj Size Bound)Dom Byte _ _ _ FloorBound).
- intros x Old _;apply(YcaX s t hp Ms Hp Hi Run);lia.
- exact(Yar _ _(proj1 empty_keeps_index) (Ygj,s)(proj1 Ms)(proj2 empty_keeps_index)_ _ Run).
- exact(Yar _ _(proj1 empty_keeps_catalog) (Ygj,s)(proj1 Ms)(proj2 empty_keeps_catalog)_ _ Run).
Qed.
Theorem Yg2H input ctxt s0 k out s t bo arr idx w addr lower rv
pl rows n buf cell directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_account)s ->Yg1z s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(YE(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+YJ<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yg1z t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site W Order Floor CellFit BufFit CodeFit JournalFloor Lo Hi A U P Run Time.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C.
pose proof(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)as Dom.
assert(M:mapped start).
{ unfold mapped;split;[exact C|exact Dom]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yv1 in Run,Site.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Yg1z z bo arr idx w pl rows n buf cell directory floor).
{ apply(Yg2F bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor
input ctxt s0 k out en z addr lower v D Out Here(Y45 bo arr idx w pl rows n buf cell directory floor s en eq_refl W)Order Floor Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(Y45 bo arr idx w pl rows n buf cell directory floor z b eq_refl Z)as B.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(Y45 bo arr idx w pl rows n buf cell directory floor mid t(eq_trans Exit(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yas out Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as FromStart.
split.
- split;[exact(Ye8I start b mid bo arr idx w M(Yae _ _ _ D)FromStart(proj1(proj1 B))Call)|].
split.
+exact(YeFh start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)M(Yae _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))Call).
+exact(Yg27 start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)buf M(Yae _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2(proj2(proj1 B)))Call).
- exact(Yg2G start b mid bo arr idx w pl rows n buf cell directory floor M(Yae _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2 B)JournalFloor Call).
Qed.
End QbOK.
Module QbOL.
Import QbO7 Qar QbP.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ QbOG QZj QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Q0e QbOK QbO9 Qaz QaD QbOH.
Theorem Yg2I input ctxt s0 k out s t bo arr idx w addr lower rv pl rows n buf cell directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->Yg1z s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(YE(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+YJ<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yg1z t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site Input Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey Akey U P Run Cut.
set(Complete:=fun x:state 64 HostMemory.HostMemory=>Yg1z x bo arr idx w pl rows n buf cell directory floor)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd4b,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yas out Yd4b b)in Next.
lazymatch type of Look with evaluate(_,?st0)=_=>set(account_entry:=st0)in*end.
assert(Zs:Complete z).
{ apply(Yg2H input ctxt s0 k out account_entry z bo arr idx w addr lower ret pl rows n buf cell directory floor D Out Enter(Y45 bo arr idx w pl rows n buf cell directory floor s account_entry eq_refl Input)Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(Y45 bo arr idx w pl rows n buf cell directory floor z b eq_refl Zs)as State.
pose proof(proj1(proj1 State))as(hp&Ye8c&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaD YY1 YV6 b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdVt b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YV6 u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeS _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSR _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwT st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YwT mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4d st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdVr b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:Complete mid).
{ destruct Fm as(G&Old).
assert(Ptr:Yo mid(Yab hp(n2w 56)))by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Align:aligned 3(Yab hp(n2w 56)))by(unfold Yab;apply aligned_align).
assert(Span:w2n hp<=w2n(Yab hp(n2w 56))<=w2n Yz)by(lia).
assert(Gl:Y2z b mid).
{ intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YwN List.map List.In]in In;intuition discriminate|reflexivity]. }
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Framed:Yxo b mid hp(w_log w))by(intros x Before _;exact(Old x Before)).
assert(Key:FLOOKUP(globals mid)(Yag false)=FLOOKUP(globals b)(Yag false))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals b)(strlit "bal_accounts"))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
split.
- exact(complete_tables_across_journal_layout(IndexedLayout pl rows n buf)b mid bo arr idx w hp(Yab hp(n2w 56))
(proj1 State)H Ptr Align Span Gl Dom Byte Framed Key).
- exact(Yg1u b mid pl rows n bo arr idx w hp(Yab hp(n2w 56))buf cell directory floor Mb(proj1(proj2(proj1 State))) (proj1(proj1 State))(proj2 State)H Ptr Span Dom Byte Framed Key Accounts JournalFloor). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Yc5 b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YD7];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybl _ _ _ _ StoreRun))as Lmid.
destruct(YaD(Yzu(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(after_commit&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd4p mid after_commit(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
exact(Y45 bo arr idx w pl rows n buf cell directory floor f t(eq_trans End(eq_trans Finish(eq_trans(YjL _ _ _ _ R)Exit)))
(Yg26 bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor
en f addr hp v Me(Y45 bo arr idx w pl rows n buf cell directory floor mid en Entry Sm)Lo HiKey K Val Ev)).
Qed.
End QbOL.
Module Q0G.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ QbOG QZj QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import QbOH QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa QaD.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import Q0e QbOL QbO9 Qez Q0l Qaz Qar QbP.
Section CatalogCreditRows.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl input_rows Yg2J buf cell directory:word64)(floor:N).
Hypothesis BlockFloor:w2n(w_bs w)<=floor.
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YJ<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg1z s bo arr idx w pl input_rows Yg2J buf cell directory floor.
Local Abbreviation AtFrame:= (Y45 bo arr idx w pl input_rows Yg2J buf cell directory floor).
Theorem Yg2K input ctxt s0 k out s t rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Ygr rows(n2w j)44) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yh)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybe s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzu;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
apply(AtFrame z(set_locals(locals s)z)eq_refl).
exact(Yg2I input ctxt s0 k out en z bo arr idx w addr lower v pl input_rows Yg2J buf cell directory floor
D Out Path(AtFrame s en eq_refl State)Order BlockFloor CellFit BufFit CodeFit JournalFloor Begin End eq_refl U P Body Time).
Qed.
Lemma Yg2L {F}(s t:state 64 F):mapped s ->catalog_complete s ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->catalog_complete t.
Proof.
intros M(Tables&Catalog)Run;split.
- exact(withdraw_reset_complete_layout(IndexedLayout pl input_rows Yg2J buf)s t bo arr idx w Tables Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 Tables)as(hp&a&d&e&H&Al&Hi&_).
refine(Yg1u s(set_global(strlit "journal_n")(ValWord(n2w 0))s)pl input_rows Yg2J bo arr idx w hp hp buf cell directory floor
M(proj1(proj2 Tables))(proj1 Tables)Catalog H _ ltac:(lia)eq_refl eq_refl _ _ _ JournalFloor).
+unfold Yo;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
+intros x Old Outside;reflexivity.
+cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
+cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yg2M input ctxt s0 k out s t rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yyq _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuA s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Yyq _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YOD)=_=>set(b:=YOD)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Ye8e _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya3 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Ygr rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:catalog_complete en)by(exact(Yg20 bo arr idx w pl input_rows Yg2J buf cell directory floor CellFit BufFit CodeFit JournalFloor
b en Mb Mem G Dom Byte(AtFrame s b eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yas out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yg2K input ctxt s0 k out en mid rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya3 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(YQ _ _ _ _ Credit(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out At)))as Mm.
pose proof(Yg2L mid after Mm Mid Clear)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
eapply AtFrame;[exact Exit|exact(AtFrame after last F Cl)].
Qed.
Theorem Yg2N input ctxt s0 k out rows n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->catalog_complete s ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc7s s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfT withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(Yg2M input ctxt s0 k out(dec_clock s)mid rows j n lower D Out Here(AtFrame s(dec_clock s)eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhO(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhO(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhO(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CatalogCreditRows.
End Q0G.
Module Q0X.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY QaB Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qc2 QjR QKB QeH QHq Qq9 Qig QDP QRF Qds.
Import QZ2 QrH QTq Q0F.
Import QL7 QtE Q0r Qavf QZF Q0e Q0G QRq Qbi Qa7 QXn QeE.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
 
Example withdrawal_key_checks:Yfc Yd4 YcPt YM8 Yi1=false/\
keeps_key sk_key Ydm Yi1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
 
End Q0X.
Module Q1k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QDK QU3 QXK QMm QWo QG8 Qez Qep Qhz Qdh Qfd Qig Qar QaB.
Theorem Yg2O {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial(YNh off)s ->List.In off[24;8;40;16;48] ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNh off,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell.
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeII off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybn s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybn s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPd s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yx target))by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
destruct(YeIG initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
split;[change(Ya1(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycx parts records zones b n ->Ycx more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YRK in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
Lemma Yg2P {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder(cell:word 64)off:mapped initial ->reached QG.entry_call initial(YNh off)s ->List.In off[24;8;40;16;48] ->Ya1 s bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNh off,s)=(None,t) ->YpO s ->YpO t.
Proof.
intros M At In G Front Prior Run(ts&storage&Ts&Slot&Zero).
pose proof G as(h&os&fs&_&_&_&_&_&_&Tx&_).
assert(Eq:ts=tx).
{ change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Ts in Tx;now injection Tx. }
subst ts.
destruct(YeIJ initial s t bs pl rows n bo arr tx log builder cell storage off M
At In G Front Prior Slot Zero Run)as(Next&Ptr&Count&_).
pose proof Next as(h' &os' &fs' &_&_&_&_&_&_&Tnext&_).
exists tx,storage;exact(conj Tnext(conj Ptr Count)).
Qed.
Theorem Yg2Q {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial YhS s ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YhS,s)=(Some(panSem.Return rv),t) ->exists mid,reached YhS s YSA mid/\
evaluate(YSA,mid)=(Some(panSem.Return rv),t) /\
Ya1 mid bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\
(YpO s ->YpO mid).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached YhS s YhS s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:YpO s ->YpO s)by auto.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(YaD p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached YhS s(YNh off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(Yg2O initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K);assert(E:YpO s ->YpO mid)by(intro Begin;exact(Yg2P initial st mid bs pl rows n bo arr tx log builder cell off
M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));clear Word G C K At;rename W into Word,New into G,Layout into C
end
end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached YhS s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word Empty))))).
Qed.
End Q1k.
Module QPC.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbN QU Qck.
Import Parameters.
Import QG QQ Qaa Qae.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qav QY Qan Qac Qas QaW.
Import alignment.
Import Qbq Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import Qcz.
Import ffi.
Import QKB Qjw Qdh Qd8 Qcj Qb9 Qfd Qig QDP QeE QNl QWW QWK QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz.
Import Qez Q1k QXK QdR.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
 
Theorem Yg2R input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Ybm,en)=(None,fin) ->lower<=clock fin ->Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya1 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y4a en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YP _ _ C _ _ B)as Cb.
destruct(YeCh b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybn en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yx item))by(change(Yan(Yl b)tx 16(Yx item));rewrite B0;exact Slot).
assert(Peer:YTb en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)by(intros[];reflexivity).
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya1 y bs pl rows n bo arr tx log builder/\Ywl y tx pins/\
YTb y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YFD YbB b Q Ydk).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDJ b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(YLL Ydk x Q Cx(fun _=>false)account_scan_writer(YeCi _ x Q Cx _)ltac:(intros q X;discriminate X)Ydk ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current).
unfold Ywh in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Ypc h parts records zones more rs zs/\
YcM result top directory more rs zs/\YlB result top bs pl rows n bo arr tx log builder more rs zs/\
Ya1 result bs pl rows n bo arr tx log builder/\
YqP result bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YE7 tx cell pins a ->memory result a=memory u a) /\YLj u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yi guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNP input ctxt s0 k body _ u D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeDv u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeDW input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeDl u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yi guestFn_idx_start_account).
destruct(YeFE input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YQo map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ys0).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yi guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yi guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yi guestFn_add_code_change)|lookup_merge_table_body Lookup(Yi guestFn_bal_remove_change)];cbn[Ys0 List.In];tauto. }
refine(YeEw start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeFV start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBy x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye6a u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBl h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeFW h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YbkG YbB b Q outer_guard Ydk Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value&Sm).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:YpO mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya1 tail bs pl rows n bo arr tx log builder)by(change(Ya1(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(Yl mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:YpO tail)by(change(YpO(Yl tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yl tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(Yg2Q start tail z bs pl rows n bo arr tx log buf cell directory floor val
M(Yn _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2&_&Eval2&G2&S2&K2&EI).
pose proof(Ye6Q m2 z val(EI Et)Eval2)as Ez.
split;[|split].
- change(Ya1(Yl fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya1(Yl z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
- change(memory(Yl fin)cell=memory en cell);rewrite Last.
change(memory(Yl z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
Qed.
End QPC.
Module Q1v.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU QaS Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qc2 QjR QKB QeH QHq Qq9 Qig QDP QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Definition Yg2S k:=if bool_decide(k=strlit "bal_key_buf" \/k=strlit "bo")then Yhr else Ydm.
Example merge_catalog_key_checks:forallb(fun k=>forallb(Qag.entry_ok k(Yg2S k))(functions guestAst) &&keeps_key k(Yg2S k)withdrawal_merge)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg2T {F}(s t:state 64 F)bo arr idx:Yof s bo(w2n arr+128)[(56,arr);(64,idx)] ->FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") ->memaddrs t=memaddrs s ->(forall a,List.In a[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory t a=memory s a) ->YaJ(w2n arr+128)(globals t) ->Yof t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros(B&Gap&_&Fs)Gb D Mem Al;split;[rewrite Gb;exact B|split;[exact Gap|split;[exact Al|]]].
intros off x In;destruct(Fs off x In)as(Le&Sa&Ga);split;[exact Le|split;[rewrite D;exact Sa|]].
unfold Yj in*;rewrite Mem;[exact Ga|].
destruct In as[E|[E|[]]];injection E as<- <-;cbn[List.In];tauto.
Qed.
 
End Q1v.
Module Q1M.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import Qc2 QjR QKB QeH QHq Qq9 Qig QDP QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Example merge_bs_check:forallb(Qag.entry_ok(strlit "bs")Ydm)(functions guestAst)=true/\
keeps_key(strlit "bs")Ydm withdrawal_merge=true.
Proof. vm_compute;split;reflexivity. Qed.
 
End Q1M.
Module QbOM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Import alignment.
Import QgN Qdc.
Import Parameters.
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl QdA QfX Qao Qcs Qcn Qco Qau QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah QbN QE3 QHq Qau0 Qcj Qkt QbP QVh Qar QauU Qig QauW Qep Qauf QauC Qfd Qhz Qdh QkS Qaue QauI QauO QauT Q1f QatE QatF QJR QTx QaV Qgs Qai QfD Qha Qg3.
Import QaN QcG Qe6 Qfk Qc1 Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv.
Import Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4.
Import SourceSemantics.
Import Qaj QcU QeB QbQ Qd4 Qdn Qbj Qc6 QdQ QeK QcC Qem Qav Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qaz QfA Qff Qb7 QeS Qev Qf0 QaD Qdy QfV Qh3 Qb3 Qeb Qgr QiS Qkn Qgc Qgn Qcz Qcy Qj5 Qk2 Qbb QgJ Qoh Qq7 QauV Q0i QauW.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Lemma Yg2U {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0:YcM s hp directory segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones b0 len0 ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->Ywt s bs pl rows n bo arr tx log builder key 20 ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->YeAk s(Y6r(YB b0 len0)(memory s)).
Proof.
intros Dir Snapshot Prot Align Bound Addr AddrFit Key B Y Group.
pose proof Snapshot as(os&fs&O&Fs&Both&Sep).
destruct(Yp3 s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
refine(YeEd s hp directory key segments(YKK records zones)_ bs pl rows n bo arr tx log builder os fs(YeAp s hp directory segments records zones Dir)Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;exact(proj1(YeC9 segments records zones b0 len0 a Prot A)).
- intros a A;exact(proj2(YeC9 segments records zones b0 len0 a Prot A)).
Qed.
Theorem Yg2V {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv b0 len0:let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya1 u bs pl rows n bo arr tx log builder ->YcM u hp directory segments records zones ->YlB u hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones b0 len0 ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20) ->forall a,YB b0 len0 a ->memory z a=memory u a.
Proof.
intros builder M Base Root Names Look Bsite At Run Group Dir Snapshot Prot Operand.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YP _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye7V)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QE3.YQo)by(cbn[QE3.YQo map List.In]in*;tauto).
pose proof(Ye9M f vs cmd ls rt Full Vec Look)as Vbody.
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
assert(Bound:96<=w2n hp<=w2n Yz).
{ destruct Prot as((p&len&Seg&_) &_).
pose proof(proj1(proj2(proj2(proj2 Dir)))p len Seg)as(Lo&Wide&Top);lia. }
set(frame:=Y6r(YB b0 len0)(memory u)).
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeEq en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEr en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeEs en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEt en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
pose proof(Yg2U u hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0
Dir Snapshot Prot A Bound K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(Yi guestFn_bal_ensure_account)x ->YeAk x frame)by(intros x Here;exact(YeEF cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeE8 false)x ->YeAi x frame)by(intros x Here;apply YeAl;exact(YeEF cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
intros a In.
refine(YeEN start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run a In).
intros x Here;exact(YeEZ cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QbOM.
Module QbON.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2.
Import panLang.
Import QnK Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW QeK Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QHq Qatz Qau1 Qau3 QA4 Qq7 QkB Qdh Qhz QsL Qoh Qfc Qau5 Qau7 Qfd QauD Qig QauF QTx Qcm Qbs.
Import Qvj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yi guestFn_get_code).
 
Theorem Yg2W {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:let buf:=YE bs in mapped s ->YcM s hp tab segments records zones ->Ya1 s bs pl rows n bo arr tx log builder ->YqP s bs pl rows n bo arr tx log builder keybuf segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->YwU segments buf 52 ->YeBw records zones buf 52 ->w2n buf+52<=w2n bo ->w2n bo+72<=dimword 64 ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->exists top more,w2n hp<=w2n top/\Ypc hp segments records zones more records zones/\YcM t top tab more records zones/\
YlB t top bs pl rows n bo arr tx log builder more records zones/\Ya1 t bs pl rows n bo arr tx log builder/\
YqP t bs pl rows n bo arr tx log builder keybuf more records zones/\YLj s t bs pl rows n bo arr tx log builder/\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,YB bo 72 a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away BoAfter BoFit Run.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yo in H;rewrite P in H;injection H as<-.
refine(YeDY s t hp tab segments records zones buf rv(fun x stop more=>YlB x stop bs pl rows n bo arr tx log builder more records zones/\
Ya1 x bs pl rows n bo arr tx log builder/\
YqP x bs pl rows n bo arr tx log builder keybuf more records zones/\YLj s x bs pl rows n bo arr tx log builder/\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,YB bo 72 a ->memory x a=memory s a))M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap&Gr&Ix&Retained&Earlier&Out).
assert(Keep:YdH x y(w2n buf)52)by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(YeC6 x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)as(Tables&Retains).
split;[exact Tables|].
split.
+exact(Y4O x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+split.
*exact(YeDn x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
intros a I;rewrite(f_equal fst Data:memory y=memory x);exact(Out a I).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y4O s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(YeDn s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeC6 s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)as(TablesU&Retained).
destruct(YeDb u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+exact(proj1(Yd7r u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+split.
*exact(YeDt u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- destruct(Yd7r u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
split.
2:{ intros a I.
assert(OutReg:Ydo(Ybq bs pl rows n log bo arr builder tx)tx bo 72)by(left;unfold Ybq;right;right;right;left;left;right;left;auto).
rewrite(Words _ _ a OutReg I);apply W;right;unfold YB in I;lia. }
intros a L E.
assert(Prefix:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbON.
Module QbOO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QDK QU3 QXK QMm QWo QG8 Qez Qep Qhz Qdh Qfd Qig Qar QaB.
Import Q1k.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
 
Theorem Yg2X {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial(YNh off)s ->List.In off[24;8;40;16;48] ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNh off,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell/\
(forall a,YB bo 72 a ->memory t a=memory s a).
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeII off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybn s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybn s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPd s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yx target))by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
destruct(YeIG initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
split;[change(Ya1(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycx parts records zones b n ->Ycx more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YRK in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- split.
+change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
+intros a I;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;apply(Words bo 72);[|exact I].
left;unfold Ybq;right;right;right;left;left;right;left;auto.
Qed.
Theorem Yg2Y {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial YhS s ->Ya1 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YhS,s)=(Some(panSem.Return rv),t) ->exists mid,reached YhS s YSA mid/\
evaluate(YSA,mid)=(Some(panSem.Return rv),t) /\
Ya1 mid bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\
(YpO s ->YpO mid) /\
(forall a,YB bo 72 a ->memory mid a=memory s a).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached YhS s YhS s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:YpO s ->YpO s)by auto.
assert(OutW:forall a,YB bo 72 a ->memory s a=memory s a)by reflexivity.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(YaD p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached YhS s(YNh off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(Yg2X initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K&KO);assert(E:YpO s ->YpO mid)by(intro Begin;exact(Yg2P initial st mid bs pl rows n bo arr tx log builder cell off
M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));assert(WO:forall a,YB bo 72 a ->memory mid a=memory s a)by(intros a I;exact(eq_trans(KO a I)(OutW a I)));clear Word G C K KO At OutW;rename W into Word,New into G,Layout into C,WO into OutW
end
end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached YhS s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty OutW)))))).
Qed.
End QbOO.
Module QbOP.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbN QU Qck.
Import Parameters.
Import QG QQ Qaa Qae.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qav QY Qan Qac Qas QaW Qaq.
Import alignment.
Import Qbq Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import Qcz.
Import ffi.
Import QKB Qjw Qdh Qd8.
Import Qcj Qb9 Qfd Qig QkB QDP QeE QNl QJR QWW QWK QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Q0i Q1g QTx Q1h QOE QXQ Qhz QXK.
Import QbOM QbON QbOO Qep QdR.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
 
Definition Yg2Z {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=exists hp segments records zones,YcM s hp directory segments records zones/\
YlB s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones/\
YqP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones/\
Ywb directory records zones floor/\floor<=w2n hp/\
YRK segments records zones bs tx buf cell/\
Ycx segments records zones bo 88.
Lemma Yg2a {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yg2Z s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp&segments&records&zones&D&S&I&Fl&B&R&_);exists hp,segments,records,zones;exact(conj D(conj S(conj I(conj Fl(conj B R))))). Qed.
Lemma Yg2b {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yl t=Yl s ->Yg2Z s bs pl rows n bo arr tx log buf cell directory floor ->Yg2Z t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Prot).
exists hp,segments,records,zones;split;[exact(Yuc s t hp directory segments records zones Frame Dir)|].
split;[change(YlB(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones);rewrite Frame;exact Snap|].
split;[exact(YeDo s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix)|].
exact(conj Floor(conj Bound(conj Regions Prot))).
Qed.
 
End QbOP.
Module QbOQ.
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
Import extra.
Import option.
Import Qez.
Import asm.
Import list.
Import alist.
Import ffi.
Import QbOP QVJ QkS Qep.
Open Scope N_scope.
 
Lemma Yg2c parts records zones prefix len b bytes:Ycx parts records zones b bytes ->Ycx(Yeao parts prefix len)records zones b bytes.
Proof. intros((q&n&Known&Lo&Hi) &Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart]. Qed.
Lemma Yg2d parts records zones prefix len r:Yud parts records zones r ->Yud(Yeao parts prefix len)records zones r.
Proof. intros Sep b len0 Seg;exact(Yg2c parts records zones prefix len b len0(Sep b len0 Seg)). Qed.
Theorem Yg2e {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n bo ->w2n bo+88<=floor ->Yg2Z s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segs&recs&zones&Dir&Snap&Ix&Floor&Bound&Regions)Lo Hi.
destruct(Yeaq s hp directory segs recs zones floor bo 88 Dir Floor Lo ltac:(lia)Hi Bound)as(D&P).
set(prefix:=bo);set(len:=88)in*.
set(more:=Yeao segs prefix len)in*.
exists hp,more,recs,zones;split;[exact D|split].
- destruct Snap as(old&fresh&O&Fs&G&Sep);exists old,fresh;split;[exact O|split;[exact Fs|split;[exact G|]]].
intros item In;exact(Yg2d segs recs zones prefix len item(Sep item In)).
- split.
+intros h old fresh H O Fs G;destruct(Ix h old fresh H O Fs G)as(r&N&W&Ord&R&A1&A2&Sep).
exists r;exact(conj N(conj W(conj Ord(conj R(conj A1(conj A2(Yg2d segs recs zones prefix len r Sep))))))).
+split;[exact Floor|split;[exact Bound|split]].
*unfold YRK in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Yg2c _ _ _ prefix len _ _ A1)(conj(Yg2c _ _ _ prefix len _ _ A2)(conj(Yg2c _ _ _ prefix len _ _ A3)
(conj(Yg2c _ _ _ prefix len _ _ A4)(Yg2c _ _ _ prefix len _ _ A5))))).
*exact P.
Qed.
End QbOQ.
Module QbOR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QVh Qb3 Qgr QiS Qeb QDP QJR QsV QnK QNl QY1.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Theorem Yg2f {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywt s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya1 t bs pl rows n bo arr tx log builder/\
forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G Addr Fit Query Run.
pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Q:Ywt en bs pl rows n bo arr tx log builder addr 20)by(change(Ywt(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(YeBp en fin bs pl rows n bo arr tx log builder row(Yx item)addr(n2w 1)rv Me Ge Member Se T K V Fit Q Body)as(New&Words&_).
split;[change(Ya1(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros b len a Own C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a Own C).
Qed.
End QbOR.
Module QbOS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX Qb3 Qgr QiS Qeb QDP QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV.
Import QZq QbOR.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
 
Theorem Yg2g input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->Ya1 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywt s bs pl rows n bo arr tx log builder addr 20 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya1 t bs pl rows n bo arr tx log builder/\
forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->memory t a=memory s a.
Proof.
intros D start Root At Nib NibBs SpBs G Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cs.
destruct(Ypq block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- change(Ya1(Yl t)bs pl rows n bo arr tx log builder/\
forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->memory(Yl t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- destruct(Yg2f en fin bs pl rows n bo arr tx log builder addr val(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit)))ltac:(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G)Arg Fit
ltac:(change(Ywt(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query)Mark)as(New&Keep).
assert(Gb:Ya1 before bs pl rows n bo arr tx log builder)by(change(Ya1(Yl before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(Yn _ _ _ _ _ _ At Reach)as A;pose proof(Yn _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib))by(rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaO _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof Gb as(hp&xs&ys&H&Al&Max&BL&TL&_&_&_&_&_&_&Bounds).
split.
+change(Ya1(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit.
exact(Yd7h input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb NibBs U P Gb SpBs Read Time).
+intros b len a Own C NibA SpA.
destruct(Bounds b len Own)as(_&_&Top).
pose proof(YjW before last a rv(YP _ _(proj1 M)_ _ Full)
(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max ltac:(unfold YB in C;lia)Nb NibA SpA U P Read Time)Read)as W.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(Yl before)a=memory en a);rewrite Back;exact(Keep b len a Own C).
Qed.
End QbOS.
Module QbOT.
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
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import Parameters.
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl Qag QdA QfX Qao Qcs Qcn Qco Qau QG QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah Qasq Qxz QbP QLz Qasl QVh QyJ QaI Qarv Qaql.
Local Abbreviation Yg0:=(YhH false).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Qk4 QX8 QlG Qc1 Qasr Qast Qbh Ql7 Qbg Qbf Qaq Qag Qasu QHq Qb8O.
Theorem Yg2h {F}(s t:state 64 F)bs pl rows n bo arr tx log buf rv:mapped s ->Ya s(strlit "kb")buf ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YEh s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf ->w2n bo+72<=w2n arr ->w2n bo+72<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(Yg0,s)=(Some(panSem.Return rv),t) ->forall a,YB bo 72 a ->memory t a=memory s a.
Proof.
intros M KB Group Index BoArr BoBuf BufTx Run a Cell.
pose proof Group as(hp&old&fresh&H&Al&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
assert(Own:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)by(left;unfold Ybq;right;right;right;left;left;right;left;auto).
destruct(Bounds bo 72 Own)as(Low&_&End).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Rest).
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
refine(Ye9p false Yg0 s s t a buf hp rv M Fit _ H _ Max _(reached_root _ _)KB Run);try solve[unfold YB in Cell;lia].
intros vs cmd ls rt en fin val Look Site Do.
lookup_merge_table_body Look(Yi guestFn_htab_set).
destruct(Ye2Z false s en(proj1 M)Site)as(tab&key&value&Global&Tab&Key&Val).
destruct(Yph YbjK Yg0 s en setter(w2n hp)setter_floor_checked(proj1 M)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Heap&Grow&Limit).
destruct(YeA3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf M KB Fit Group(YeA4 _ _ _ _ _ _ _ _ _ _ _ Index)hp old fresh H B T Gr en tab h Site Global Heap)as(q&Address&Ready&Apart).
rewrite(proj2(Yal _ _(proj1 fill_preserves_builder_index)_ _ _ _(proj1 M)(proj2 fill_preserves_builder_index)Site)),Name in Global.
injection Global as<-.
assert(Tq:Ya en(strlit "t")(Yx q))by(rewrite Address;exact Tab).
assert(Early:w2n bo+72<=w2n(Yx q))by(rewrite Address;lia).
exact(Yf31 en fin h q key value val bo 72 a Ready Heap Limit(path_mapped _ _ _ _ M Site)Tq Key Val Do Low ltac:(lia)Early Cell).
Qed.
End QbOT.
Module QbOU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX Qb3 Qgr QiS Qeb QDP QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV QZq QbOR QRX Qav QX8 QY9 QeE Qxz QLz Qaug Qauh QHq Qasu Qasr Qar.
Import alignment.
Import Parameters.
Import Qaui Qauj Qaul Qig QXQ QkB Qdh Qfd Qhz Qep Qd8 QTx Q7c Qaql.
Import extra.
Import asm.
Import Qc5 QgA QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QaO Qou QdP QsX Qaqj Qak Qlk QsU QaP Qf7 Qbm Qaw Qbc Q4i Qfc Qam QaHm QbOS Qaum Q7c QaV QbOT.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
 
Theorem Yg2i input ctxt s0 k s t bs pl rows n bo arr tx log buf nib(cell:word 64)pins lower rv
hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start index_body s ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y10 pins ->Ya1 s bs pl rows n bo arr tx log builder ->Ywl s tx pins ->YqP s bs pl rows n bo arr tx log builder buf segments records zones ->YcM s hp directory segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeF3 s bs pl rows n bo arr tx log builder ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->forall a,YB bo 72 a ->memory t a=memory s a.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut
BsBo BoBuf BoArr.
set(I:=fun x:state 64 HostMemory.HostMemory=>forall a,YB bo 72 a ->memory x a=memory s a).
assert(OwnBo:Ydo(Ybq bs pl rows n log bo arr builder tx)tx bo 72)by(left;unfold Ybq;right;right;right;left;left;right;left;auto).
refine(proj1(YeFB input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor I D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut
ltac:(intros a _;reflexivity)_ _ _)).
- intros p x y Piece Mx Kx Gx Ev Ix a C.
destruct(YLJ x y buf p Piece(proj1 Mx)Kx ltac:(pose proof(w2n_lt tx);lia)Ev)as(_&Around).
change(memory y a=memory s a);rewrite(Around a ltac:(unfold YB in C;lia));exact(Ix a C).
- intros x y addr val At Gx Ax Fx Qx Ev Ix a C.
assert(Time:lower<=clock y)by(pose proof(YaO _ _ _ _ At)as E;rewrite Run,Ev in E;cbn[snd]in E;lia).
destruct(Yg2g input ctxt s0 k s x y bs pl rows n bo arr tx log builder addr nib lower val D Root At Nib
ltac:(lia)ltac:(lia)Gx Ax Fx Qx U P Ev Time)as(_&Keep).
change(memory y a=memory s a);rewrite(Keep bo 72 a OwnBo C ltac:(unfold YB in C;lia)ltac:(unfold YB in C;lia));exact(Ix a C).
- intros x y val At Kx Gx Ix Ev Ix0 a C.
change(memory y a=memory s a);assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
rewrite(Yg2h x y bs pl rows n bo arr tx log buf val(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)Kx Gx Ix BoArr BoBuf Hi Ev a C);exact(Ix0 a C).
Qed.
End QbOU.
Module QbOV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaq Qb1 QY QQ QG QJ Qaf Qaa QU QT QN Qag QDP QNl.
Import SourceSemantics.
Import QVh Qai Qan Qcz Qaj QaV QeE QWW QWK QXn Qjg Qii QbN Qck QgV QT7 Qar.
Import alignment.
Import Qig Qdh Qfd Qep Qd8.
Import Parameters.
Import extra.
Import asm.
Import QbOU.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
 
Theorem Yg2j input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Ybm,en)=(None,fin) ->lower<=clock fin ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya1 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl u(w_ts w)pins ->YqP u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcM u hp directory segments records zones ->YlB u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->w2n(w_bs w)<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->forall a,YB bo 72 a ->memory z a=memory u a.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ Cs _ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)YbC=Some(ValWord buf)).
{ rewrite(YeCr body u _ Ce Full),<-(YeCr body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaH Ys1 Ybm=true)Hit));exact Nib. }
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(Yg2i input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi(Ye6d pins Off)G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ BsBo BoBuf BoArr).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
exact(YeDN start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
-
pose proof(YaO _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End QbOV.
Module QbOW.
Import QdR Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbN QU Qck.
Import Parameters.
Import QG QQ Qaa Qae.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qav QY Qan Qac Qas QaW Qaq.
Import alignment.
Import Qbq Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import Qcz.
Import ffi.
Import QKB Qjw Qdh Qd8 Qep Qcj Qb9 Qfd Qig QDP QeE QNl QJR QWW QWK QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Q0i Q1g QTx Q1h QOE Qhz QXK QbOM QbON QbOO QbOP QbOV.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
 
Theorem Yg2k input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Ybm,en)=(None,fin) ->lower<=clock fin ->Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl en(w_ts w)pins ->Yg2Z en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya1 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell/\
(forall a,YB bo 72 a ->memory fin a=memory en a).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y4a en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YP _ _ C _ _ B)as Cb.
destruct(YeCh b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybn en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yx item))by(change(Yan(Yl b)tx 16(Yx item));rewrite B0;exact Slot).
assert(Peer:YTb en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)by(intros[];reflexivity).
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
assert(BoAfter:w2n(YE bs)+52<=w2n bo).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&BL0&LB0&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
assert(BoTx:w2n bo+88<=w2n tx).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BA0&AT0&_);lia. }
assert(BoFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(BsBo:w2n bs<=w2n bo)by lia.
assert(BoArr:w2n bo+72<=w2n arr).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BA1&_);lia. }
assert(BoBuf:w2n bo+72<=w2n buf)by lia.
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya1 y bs pl rows n bo arr tx log builder/\Ywl y tx pins/\
YTb y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
Yg2Z y bs pl rows n bo arr tx log buf cell directory floor/\(forall a,YB bo 72 a ->memory y a=memory en a)).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(Yg2b en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog)|intros;reflexivity]. }
assert(Step:YFD YbB b Q Ydk).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDJ b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(YLL Ydk x Q Cx(fun _=>false)account_scan_writer(YeCi _ x Q Cx _)ltac:(intros q X;discriminate X)Ydk ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current&OutU).
unfold Ywh in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(Yg2b(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions&ProtBo).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Ypc h parts records zones more rs zs/\
YcM result top directory more rs zs/\YlB result top bs pl rows n bo arr tx log builder more rs zs/\
Ya1 result bs pl rows n bo arr tx log builder/\
YqP result bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YE7 tx cell pins a ->memory result a=memory u a) /\YLj u result bs pl rows n bo arr tx log builder/\
(forall a,YB bo 72 a ->memory result a=memory u a)).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yi guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNP input ctxt s0 k body _ u D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(Yg2W u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)BoAfter BoFit Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write&_&OutG).
pose proof(YeDW input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeDl u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write OutG)))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yi guestFn_idx_start_account).
destruct(YeFE input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write(Yg2j input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr))))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YQo map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ys0).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yi guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yi guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yi guestFn_add_code_change)|lookup_merge_table_body Lookup(Yi guestFn_bal_remove_change)];cbn[Ys0 List.In];tauto. }
assert(Operand:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeFV start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBy x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct(YeEw start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Operand)as(top&more&rs&zs&V1&V2&V3&V4&V5&V6&V7&V8).
exists top,more,rs,zs;split;[exact V1|split;[exact V2|split;[exact V3|split;[exact V4|split;[exact V5|split;[exact V6|split;[exact V7|split;[exact V8|]]]]]]]].
intros a I;exact(Yg2V start en b u result bs pl rows n bo arr tx log buf h directory parts records zones f vs cmd ls rt v bo 88
M(Yae _ _ _ D)ToMerge Names Lookup B Under Run Gu Dir Snapshot ProtBo Operand a ltac:(unfold YB in*;lia)). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write&OutK).
split;[exact GroupResult|split;[exact(Ye6a u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
split.
2:{ intros a I;change(memory result a=memory en a);rewrite(OutK a I);exact(OutU a I). }
apply(Yg2b result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBl h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|split].
*exact(YeFW h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions).
*exact(YXC h parts records zones more rs zs bo 88 ProtBo ltac:(lia)Progress). }
pose proof(YbkG YbB b Q outer_guard Ydk Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value& (Sm0&OutM)).
pose proof(Yg2a(Yl mid)bs pl rows n bo arr tx log buf cell directory floor Sm0)as Sm.
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:YpO mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya1 tail bs pl rows n bo arr tx log builder)by(change(Ya1(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(Yl mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:YpO tail)by(change(YpO(Yl tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yl tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(Yg2Y start tail z bs pl rows n bo arr tx log buf cell directory floor val
M(Yn _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2&_&Eval2&G2&S2&K2&EI&KO).
pose proof(Ye6Q m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(Ya1(Yl fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya1(Yl z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
- change(memory(Yl fin)cell=memory en cell);rewrite Last.
change(memory(Yl z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- intros a I;change(memory(Yl fin)a=memory en a);rewrite Last.
change(memory(Yl z)a=memory en a);rewrite Ez;change(memory m2 a=memory en a);rewrite(KO a I).
change(memory(Yl tail)a=memory en a);rewrite EqTail;exact(OutM a I).
Qed.
End QbOW.
Module Q4m.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qac Qb7 Qaq.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import Qc2 QjR QKB QeH QHq Qq9 Qig QDP QRF QZj Qds Q0e Q0l QZ2 QrH QTq Q0W Q0F QXn QeE QL7 Q0G QNl QtE Q0r QZF QRq QWW QWK Q0X QZ3 QPC Q1v QfJ Q1M QbOQ QbOW.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
 
Theorem Yg2l input ctxt s0 k u v lower bo arr pl rows n bs cell nibu:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi1 u ->evaluate(Yi1,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaH=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->YbR u bo arr pl rows n bs(pl+n2w 48)%w ->YbR u bo arr pl rows n bs(pl+n2w 56)%w ->YbR u bo arr pl rows n bs cell ->YbR v bo arr pl rows n bs cell/\Yj v bo 64=Yj u bo 64/\memory v cell=memory u cell.
Proof.
intros D start U P AtCall Whole Cut Pl CSp CellBs Nu NibC Spl NibPl C48 C56 CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
destruct(YSy YeaN Yi1 start u lower withdrawal_after_block_record M Base U P AtCall ltac:(pose proof(evaluate_clock _ _ _ _ Whole);lia))as(b0&out&_&Out&_&CallSite).
pose proof Whole as Run0.
destruct(YbE _ _ _ _ _ Run0 Logic.I)as(vs&pc&ls&sh&rv&t&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
change(lower<=clock t)in Cut.
assert(Fn:FLOOKUP Yh(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(s:=st)in*end.
assert(AtBody:reached Yi1 u wb s).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=One);exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact(YkH _ _ _ _ Whole)]]]. }
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyU u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
destruct(YaD Qc2.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|apply seq_left_run]).
assert(Cut0:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yg2C start s mid lower bo arr idx M Base Fresh U P Cut0 New O)as(w&suffix&stop&W&Passive).
destruct(YtW start s mid lower M Base Fresh U P Cut0 New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhL _ _ _ _ New);exact Pls).
assert(At:reached wb s(match wb with Seq _ q=>q|_=>panLang.Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
 
assert(Key:w_buf w=YE bs).
{ assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct withdrawal_key_checks as(BadW&Kw).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q&st&K&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' &Bs' &Sk').
pose proof(YP _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
destruct sys_cut_checks as(_&Kt&Ball&_).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yal _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs')))by(rewrite(proj2(Yal _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(Yn _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yal _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfT(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAH mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
destruct(YaD withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8h input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(Yn _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaH=Some(ValWord nibu))by(rewrite(proj2(Yal _ _(proj1 nibble_key_checked)Yi1 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YeG1 start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0 New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yar _ _ Fixed(_,s)(YP _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc2.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YEh mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeDl mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg1z b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y45 bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(LoopCut:lower<=clock en)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Complete:Yg1z en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg2N bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
assert(MergeSite:reached wb s withdrawal_merge en)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(ReturnSite:reached wb s(panLang.Return(panLang.Const(n2w 0)))fin)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_right_run;exact Merge]).
pose proof(Yn _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
assert(TimeFin:lower<=clock fin)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Done);lia).
assert(We:Yg1t suffix stop en bo arr idx w).
{ apply(Yg2A suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye6b en w suffix stop Source)as(pins&Offsets&Pin).
assert(Nib0:FLOOKUP(globals en)YaH=Some(ValWord nibu))by(rewrite(proj2(Yal _ _(proj1 nibble_key_checked)Yi1 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof CSp as Front0;pose proof Before as Before0;pose proof NibC as Nlo.
pose proof Complete as((Wen& (Gen&_)) &Cen).
assert(MergeKey:FLOOKUP(globals en)YbC=Some(ValWord keybuf))by(rewrite(YeCr s en _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof Wen as(hpe&ae0&de0&ee0&He&Ale&Hie&SkE&JE&CapE&BsE&TsE&LoE&BLE&LBE&BAE&ATE&SpE&_&_&_&_&_&_&OutE&_&_&_&_&_&ApE&_).
assert(BoLo:88<=w2n bo)by lia.
assert(BoFl:w2n bo+88<=floor)by lia.
destruct(Yg2k input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nibu lower directory floor
D(Yn _ _ _ _ _ _ Out Site)MergeSite Wen MergeKey ArrB Align Fit Front0 Before0 Nib0 Nlo Offsets U P Merge TimeFin Gen Pin(Yg2e en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor Cen BoLo BoFl)ltac:(lia)ltac:(lia))as(Gf&Cf&CellM&OutM).
assert(OutFm':forall a0,List.In a0[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory fin a0=memory en a0).
{ intros a0[<-|[<-|[]]];apply OutM;unfold YB;rewrite Yq by(pose proof(w2n_lt arr);lia);lia. }
destruct(Y9a en bo arr idx w Wen(YNP input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))as(KeyId&KeyLow&KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
assert(Journal:YFw en bo arr idx).
{ rewrite KeyId in SkE,LoE,BLE,ApE.
destruct(YeHG en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf hpe Gen He SpE ApE)as(tab&Rd).
exists hpe,(YE(w_bs w)),(w_log w),(w_bs w),tab.
exact(conj He(conj SkE(conj JE(conj CapE(conj LoE(conj BLE(conj LBE(conj BAE(conj OutE Rd))))))))). }
assert(Keys:forall key,List.In key[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals fin)key=FLOOKUP(globals en)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks key ltac:(cbn[List.In]in*;tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yar _ _ Closed(withdrawal_merge,en)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(BoKey:FLOOKUP(globals fin)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks(strlit "bo")ltac:(cbn[List.In];tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yar _ _ Closed(withdrawal_merge,en)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(OutF:Yof fin bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Gf as(hpf&_&_&Hf&_&Limf&_&TxHf&_).
apply(Yg2T en fin bo arr idx OutE BoKey(proj1(evaluate_invariants _ _ _ _ Merge))OutFm').
exists hpf;split;[exact Hf|lia]. }
pose proof NibPl as NibU.
 
assert(CellKeep:forall c,YbR u bo arr pl rows n bs c ->w2n YG<=w2n c ->w2n c+8<=w2n bs ->w2n nibu+64<=w2n c ->memory fin c=memory en c).
{ intros c Cc Sc Bc Nc.
pose proof(YyU u s bo arr pl rows n bs c Mu eq_refl Cc)as Cs.
destruct Cs as(_&_&Ix' &hp' &dir' &parts' &recs' &zones' &kb' &fl' &Dir' &Views' &HF' &FR' &BN' &SkE' &BR' &CR' &KR' &SR').
destruct(YeG1 start s mid lower bs pl rows n bo arr hp' dir' parts' recs' zones' kb' c fl'
M Base Fresh U P Cut0 New Src Bs Ix' Dir' Views' HF' (proj2 FR')BN' Bc SkE' BR' CR' KR' SR')as(tx' &log' &_&J0' &Al' &AB' &Fit' &Gr' &Cat').
pose proof Gr' as(h' &old' &fresh' &_&_&_&_&_&_&Ts0' &_).
rewrite Tw in Ts0';injection Ts0' as<-.
assert(J1':FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log'))by(rewrite(Yar _ _ Fixed(_,s)(YP _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc2.fresh_tx_call=true)_ _ New);exact J0').
rewrite Jw in J1';injection J1' as<-.
rewrite Eq in Gr',Cat',SkE'.
assert(Bc':w2n c+8<=w2n(w_bs w))by(rewrite<-Eq;exact Bc).
assert(MI':YEh mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer kb')kb').
{ destruct Cat' as(top&more&rs&zs&_&_&I&_).
exact(YeDl mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer kb')kb' more rs zs I). }
assert(In':Yg1z b bo arr idx w pl rows n kb' c dir' fl').
{ apply(Y45 bo arr idx w pl rows n kb' c dir' fl' mid b eq_refl).
exact(conj(conj W(conj Gr' MI'))Cat'). }
assert(Co':Yg1z en bo arr idx w pl rows n kb' c dir' fl').
{ exact(Yg2N bo arr idx w pl rows n kb' c dir' fl'
ltac:(lia)Bc' Fit' ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here
In' Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof Co' as((Wen' & (Gen' &_)) &Cen').
assert(KB':FLOOKUP(globals en)YbC=Some(ValWord kb'))by(rewrite(YeCr s en _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BN').
destruct(Yg2R input ctxt s0 k s en fin w pl rows n bo arr idx kb' c pins nibu lower dir' fl'
D(Yn _ _ _ _ _ _ Out Site)MergeSite Wen' KB' AB' Al' Fit' Sc Bc' Nib0 Nc Offsets U P Merge TimeFin Gen' Pin Cen'
ltac:(lia)ltac:(lia))as(_&_&Mc).
exact Mc. }
assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply Yq;pose proof(w2n_lt bs);lia).
assert(Off56:w2n(pl+n2w 56)%w=w2n pl+56)by(apply Yq;pose proof(w2n_lt bs);lia).
assert(EarlyM:forall a,YgR pl bo a ->memory fin a=memory en a).
{ intros a0[<-|[<-|[<-|[<-|[]]]]].
- apply CellKeep;[exact C48|rewrite Off48;lia|rewrite Off48;lia|rewrite Off48;lia].
- apply CellKeep;[exact C56|rewrite Off56;lia|rewrite Off56;lia|rewrite Off56;lia].
- apply OutFm';cbn[List.In];tauto.
- apply OutFm';cbn[List.In];tauto. }
assert(LoopW:forall c,c<=56 ->memory en(pl+n2w c)%w=memory b(pl+n2w c)%w).
{ intros c Hc.
assert(Off:w2n(pl+n2w c)%w=w2n pl+c)by(apply Yq;pose proof(w2n_lt bs);lia).
refine(Yg2B input ctxt s0 k out bo arr idx w rows(w2n n)lower(pl+n2w c)%w nibu D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P
ltac:(rewrite Off;lia)ltac:(rewrite Off,<-Eq;lia)ltac:(rewrite Off;rewrite KeyId in BLE;rewrite Eq in Plend;lia)ltac:(rewrite Off;lia)b en 0 Here Wb Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut NibB). }
assert(BsKey:FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
{ destruct merge_bs_check as[Closed Good];exact(Yar _ _ Closed(withdrawal_merge,en)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(PayF:YeCQ fin pl rows n(w_bs w)).
{ rewrite<-Eq;split;[rewrite BsKey,BsE,Eq;reflexivity|].
split;[exact Low|split;[exact Plend|split;[exact Rlow|split;[exact Rend|split]]]].
- unfold Yj;rewrite EarlyM by(unfold YgR;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 48 ltac:(lia))Rslot).
- unfold Yj;rewrite EarlyM by(unfold YgR;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 56 ltac:(lia))Nslot). }
pose proof(Yep2 en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor idx idx
Geo Journal ltac:(rewrite SkE,KeyId;reflexivity)BsE JE Keys OutF PayF Gf Cf)as Pfin.
rewrite<-Eq in Pfin.
pose proof(YQ _ _ _ _ Merge(YQ _ _ _ _ Loop(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Here))))as Mfin.
pose proof(YyU fin x bo arr pl rows n bs cell Mfin(YjL _ _ _ _ Done)Pfin)as Px.
split;[apply(YyU x _ bo arr pl rows n bs cell(YQ _ _ _ _ Done Mfin));[reflexivity|exact Px]|].
split.
2:{ change(memory(Yl x)cell=memory u cell);rewrite(YjL _ _ _ _ Done).
change(memory fin cell=memory u cell);rewrite CellM.
assert(LoopCell:memory en cell=memory b cell).
{ apply(Yg2B input ctxt s0 k out bo arr idx w rows(w2n n)lower cell nibu D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P CSp ltac:(now rewrite<-Eq)ltac:(rewrite KeyId in BLE;lia)NibC
b en 0 Here Wb Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut NibB). }
rewrite LoopCell;change(memory mid cell=memory s cell);apply Older;[assert(88<=w2n YG)by(vm_compute;discriminate)|assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia)];lia. }
 
assert(GE:Yj en bo 64=Word idx).
{ destruct OutE as(_&_&_&Fs);exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(GU:Yj u bo 64=Word idx).
{ pose proof O as(_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&_&Fs) &_).
exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(C64:YB bo 72(bo+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
unfold Yj in GE,GU|-*.
change(memory(Yl x)(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(YjL _ _ _ _ Done);change(memory fin(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(OutM _ C64),GE,GU;reflexivity.
Qed.
End Q4m.
Module QbOX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf Qaa Qai Qq9 Qca QWi QbO0 Q4m Qan Qcz QaP QJ QU QQ QN QT Qaj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Yg2m input ctxt s0 k u v lower bo arr pl rows n bs pivot nib assertion:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi1 u ->evaluate(Yi1,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->w2n YG<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->YbR u bo arr pl rows n bs pivot ->
(forall cell,cells assertion cell ->w2n pl<=w2n cell) ->owned_below assertion bs ->holds assertion(memory u) ->holds assertion(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Floor Limit H.
pose proof Cat as((_&_&PlBs&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&Gap&_) &_).
pose proof(Yg1d u bo arr pl rows n bs pivot ltac:(lia)Cat)as Slots.
apply(holds_local assertion(memory u) (memory v));[|exact H].
intros cell C;specialize(Floor cell C);specialize(Limit cell C).
assert(Word:YbR u bo arr pl rows n bs cell).
{ apply(Yeav u bo arr pl rows n bs pivot cell Cat);
[assert(104<=w2n YG)by(vm_compute;discriminate);lia|lia]. }
exact(proj2(proj2(Yg2l input ctxt s0 k u v lower bo arr pl rows n bs cell nib
D U P At Run Cut Pl ltac:(lia)Limit Nib ltac:(lia)Sponge Before(Slots _(or_intror(or_introl eq_refl))) (Slots _(or_intror(or_intror eq_refl)))Word))).
Qed.
Import Qafo QSI QZ QfW.
Theorem Yg2n input ctxt s0 k u v lower bo arr pl rows n bs pivot nib descriptors mark count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi1 u ->evaluate(Yi1,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->w2n YG<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->YbR u bo arr pl rows n bs pivot ->
(forall cell,cells(Y7g descriptors mark count)cell ->memory v cell=memory u cell) ->holds(YdTj pl descriptors mark count)(memory u) ->holds(YdTj pl descriptors mark count)(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Rows(Apart&Count&Values).
split;[exact Apart|split].
- apply(Yg2m input ctxt s0 k u v lower bo arr pl rows n bs pivot nib _
D U P At Run Cut Pl Nib Sponge Before End Cat);[| |exact Count].
all:intros a Eq;change(a=(pl+n2w 56)%w)in Eq;subst a;pose proof Cat as((_&_&PlBs&_) &_);rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- exact(holds_local(Y7g descriptors mark count) (memory u) (memory v)Rows Values).
Qed.
End QbOX.
Module QbOY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qb7 Qa7 Qbi Qm2 QaT Qag QG Qaa QJ Qaf QN QT QdD Qj5 QlU Qcz Qii QQK Qu7 Qjg.
Theorem Yg2o input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)sys ->reached(Yi guestFn_process_withdrawals)sys p u ->exists nib,FLOOKUP(globals u)YaH=Some(ValWord nib) /\FLOOKUP(globals(YcC start))YaH=Some(ValWord nib).
Proof.
intros D start Root Later;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Safe&_).
assert(Bad:Yfc Yd4 YcPt YM8(Yi guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycx2 input ctxt s0 k st D Visit)as(bs&nib&B&P&Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
exists nib;split;[rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|].
exact(eq_trans(eq_sym(Y3n input ctxt s0 k st D Visit))P).
Qed.
End QbOY.
Module QbOZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QG Qav Qaa QJ Qaf SiteTracker QaP Qao Qb2 Qam QN Qai Qq9 Qhm Qci QzE QbOX Qafo QSI Qca QWi Qan Qcz Qab QQ QT Qd0 QtW QU QaM QBL QbOY QiA QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yg2p {F}(b s:state 64 F)site args:lreach YaV b site s ->YN site(strlit "process_withdrawals")args ->site=Yi1.
Proof.
intros Path Call.
assert(Sites:List.filter(YZH(strlit "process_withdrawals"))(subs YaV)=[Yi1])by(vm_compute;reflexivity).
assert(In:List.In site(List.filter(YZH(strlit "process_withdrawals"))(subs YaV))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|].
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
rewrite Sites in In;destruct In as[<-|[]];reflexivity.
Qed.
Lemma Yg2q {F}(s t:state 64 F)ret:evaluate(Yi guestFn_process_withdrawals,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
apply(YMo(fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun v=>v=ValWord(n2w 0))).
- intros e Check u v E;destruct e;try discriminate Check;apply bool_decide_spec in Check;subst;injection E;auto.
- vm_compute;reflexivity.
Qed.
Lemma Yg2r {F}(s t:state 64 F)args p ls rt rv:code s=Yh ->YN Yi1(strlit "process_withdrawals")args ->QJ.entry_call s(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->evaluate(Yi1,s)=(None,set_locals(locals s)t).
Proof.
intros C[_ Args] (vs&A&L&T)E.
change([Var Local(strlit "pl")]=args)in Args;subst args.
assert(Fn:FLOOKUP Yh(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yi guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof L as S;unfold lookup_code in S;rewrite C,Fn in S;destruct(_&&_)%bool in S;[injection S as<- _<-|discriminate S].
pose proof(Yg2q _ _ _ E)as ->.
unfold Yi1;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,E,bd_true by reflexivity;reflexivity.
Qed.
Theorem Yg2s input ctxt s0 k b site u args p ls rt ret v lower bo arr pl rows n bs pivot descriptors mark count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lreach YaV b site u ->YN site(strlit "process_withdrawals")args ->QJ.entry_call u(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->lower<=clock v ->Ya b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->YbR u bo arr pl rows n bs pivot ->
(forall a,cells(Y7g descriptors mark count)a ->memory v a=memory u a) ->holds(YdTj pl descriptors mark count)(memory u) ->holds(YdTj pl descriptors mark count)(memory v).
Proof.
intros D start U P At Path Here Entry Run Cut Pb Bs Bo Prior Writes Before.
assert(Pl:Ya u(strlit "pl")pl).
{ unfold Ya in*;rewrite(YiR(strlit "pl")YaV b site u ltac:(vm_compute;reflexivity)Path);exact Pb. }
pose proof(Yg2p b u site args Path Here)as ->.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Path))as Visit.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ Visit)as C.
assert(BTime:lower<=clock b).
{ pose proof(YaE _ _ _ _(Yac _ _ _ _ Path)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock v<=clock u-1)in Le;lia. }
destruct(Yqa input ctxt s0 k b lower D U P BTime At)as(pl0&bs0&bo0&count0&Bs0&Order&Floor&Pl0&_&_&_&Bo0&End&_).
unfold Ya in Pl0,Pb;rewrite Pb in Pl0;injection Pl0 as<-.
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Bo in Bo0;injection Bo0 as<-.
pose proof(YeU _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
pose proof Entry as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yi guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock u))in Inner.
destruct(Yg2o input ctxt s0 k en _ en D Inner(reached_root _ _))as(nib&Nu&Ns).
pose proof(Order nib Ns)as NibEnd.
exact(Yg2n input ctxt s0 k u(set_locals(locals u)v)lower bo arr pl rows n bs pivot nib descriptors mark count
D U P Visit(Yg2r u v args _ ls rt ret C Here Entry Run)Cut Pl Nu Floor NibEnd End Prior Writes Before).
Qed.
Import Qet.
Theorem Yg2t input ctxt s0 k b bo bs pl descriptors mark count allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
(forall u args p ls rt ret v,lreach YaV b Yi1 u ->YN Yi1(strlit "process_withdrawals")args ->QJ.entry_call u(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->exists arr rows n pivot,YbR u bo arr pl rows n bs pivot/\
(forall a,cells(Y7g descriptors mark count)a ->memory v a=memory u a)) ->let P:=fun u=>holds(YdTj pl descriptors mark count)(memory u)in
YlF YaV b P(fun f=>allow f&&negb(bool_decide(f=strlit "process_withdrawals"))) ->YlF YaV b P allow.
Proof.
intros D start U P At Pl Bs Bo Rows Inv Others site u f args p ls rt Path Here Allowed Entry v ret Run Held.
destruct(bool_decide(f=strlit "process_withdrawals"))eqn:Kind.
- apply bool_decide_spec in Kind;subst f.
pose proof(Yg2p b u site args Path Here)as ->.
destruct(Rows _ _ _ _ _ _ _ Path Here Entry Run)as(arr&rows&n&pivot&Prior&Words).
exact(Yg2s input ctxt s0 k b Yi1 u args p ls rt ret v 0 bo arr pl rows n bs pivot descriptors mark count
D U P At Path Here Entry Run(N.le_0_l _)Pl Bs Bo Prior Words Held).
- refine(Others site u f args p ls rt Path Here _ Entry v ret Run Held).
cbn beta. now rewrite Allowed,Kind.
Qed.
End QbOZ.
Module QbOa.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import extra.
Import Qao Qcl Qax QbW QaXF QcP Qc5 QaB QMC QaX QmO QaXI QafQ QafZ QafU QafS QG Qch QgD QeV QcE QaS Qan Qae Qaf QfB Qf8 Qaa Qaj Qav QdS QaRx QafP Qmw QafE.
Import SourceSemantics.
Import QafY Qaff Qafg Qafh Qafi Qafj Qafo Qagw Qag Qfj QaN Qaz QeH QaZ1 QaD QaX Qd9 Qbp Qcf Qah QbC QafD QafX Qda QcD QaT QaZ.
Lemma Yg2u input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->exists log hp,FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) /\Yo h hp/\
w2n log+YJ<=w2n hp<=w2n Yz.
Proof.
intros D start Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct header_scan_checked as(U&Check&Read).
destruct(YeG _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(YP _ _(proj1 M)_ _ Origin)as C.
destruct(YAU start st M(Yae _ _ _ D)Origin)as(buf&log&hp& (Sk&J&Cap&H) &_&Fit).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Check C Route))as(t&Run&Mg).
pose proof(Yf7 _(@Yhb _)_ Read _ _ _ C Run)as Same.
assert(G:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
exists log,hp;unfold Yo;rewrite G;auto.
Qed.
Theorem Yg2v input ctxt s0 k en fin ret rows descriptors:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->reached Yf6 en YLz rows ->FLOOKUP(globals rows)YW3=Some(ValWord descriptors) ->exists log,FLOOKUP(globals fin)(strlit "journal")=Some(ValWord log) /\w2n log+YJ<=w2n descriptors.
Proof.
intros D start At Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdSN start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq);subst en.
destruct(Yg2u input ctxt s0 k h D To)as(log&hp&J&H&Fit).
destruct(YdT0 true _ fin rows hp ret(path_mapped _ _ _ _ M At)H(proj2 Fit)Run Hit)as(dst&arr&R&W&Hd&Up&_);change(FLOOKUP(globals rows)YW3=Some(ValWord arr))in W.
rewrite Array in W;injection W as<-.
exists log;split;[|lia].
rewrite(Yar _ _(proj2(proj1 journal_globals_fixed))(Yf6,_) (YP _ _(proj1 M)_ _ At)eq_refl _ _ Run);exact J.
Qed.
Theorem Yg2w input ctxt s0 k block site caller descriptors:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YiU block ->lreach YiU block site caller ->FLOOKUP(globals caller)YW3=Some(ValWord descriptors) ->exists log,w2n log+YJ<=w2n descriptors/\
forall p s,reached YiU block p s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Sites At Path Published.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdTW start block M At)as(before&A&Edge).
destruct(YdTQ start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&_).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(reached_child _ _ _ _ _ _ To Edge)as Visit.
destruct(YdT4 input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&_).
pose proof(YdSq en rows caller h fin ret site(YP _ _(proj1 M)_ _ En)Hit Whole(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Path)))as Same.
rewrite Same,Addr in Published;injection Published as<-.
destruct(Yg2v input ctxt s0 k en fin ret rows arr D En Whole Hit Addr)as(log&Log&Bound).
exists log;split;[exact Bound|];intros p s Step.
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))constructor_tail resumed p s(YP _ _(proj1 M)_ _ Resume)eq_refl(Yn _ _ _ _ _ _ Visit Step))).
exact Log.
Qed.
End QbOa.
Module QbOb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp Qae QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv.
 
Definition Yg2x(row:table_instance)(a:word 64):Prop:=exists b n,YZ row b n/\YB b n a.
End QbOb.
Module QbOc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp Qae QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane.
Definition Yg2y(ws:word 64) (hi:N) (bs a:word 64):Prop:=a=ws \/ (hi<=w2n a/\w2n a+8<=w2n ws) \/a=(bs+n2w 32)%w \/a=(bs+n2w 72)%w.
Theorem Yg2z {F}(start s t:state 64 F)old next ws lo hi bs storage after index:Yo t next ->w2n old<=w2n next<=w2n Yz ->Y2Q start s old ws lo hi bs storage ->YduW s ->Yx after=Yx storage ->Ybd t next after ->Yau after=20 ->Yan s bs 72(Yx index) ->YaP t next index ->Yau index=20 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,Yg2y ws hi bs a ->memory t a=memory s a) ->YiX start t.
Proof.
intros Hp(Grow&Max)Layout Order Addr Ready Size IndexSlot Index Width D Byte W B Keep.
destruct Layout as(_&Floor&Room&Hi&Fit&Ws&Registry&Bs&BsFit&_&S&_&_&Low).
assert(Equal:forall off,off=32 \/off=72 ->memory t(bs+n2w off)%w=memory s(bs+n2w off)%w).
{ intros off[->| ->];apply Keep;unfold Yg2y;auto. }
assert(Field:forall off tab,off=32 \/off=72 ->Yan s bs off tab ->Yan t bs off tab).
{ intros off tab O(Dom&V);split;[now rewrite D|unfold Yj;now rewrite Equal]. }
split.
- exists next,ws,lo,hi,bs,after;split;[exact Hp|]. unfold Y2Q.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[apply(YL9 start s t ws lo hi Registry D Byte);[apply Keep;left;reflexivity|intros a L U;apply Keep;right;left;auto]|]].
split;[now rewrite B|split;[lia|split]].
+exists next,index;exact(conj Hp(conj(Field 72 _(or_intror eq_refl)IndexSlot)(conj Index Width))).
+split;[rewrite Addr;exact(Field 32 _(or_introl eq_refl)S)|split;[exact Ready|split;[exact Size|now rewrite Addr]]].
- apply(Ydua s t W B);[|exact Order].
intros base off tab K Off(Dom&V);rewrite Bs in K;injection K as<-.
split;[now rewrite<-D|unfold Yj in*;rewrite Equal in V by exact Off;exact V].
Qed.
Theorem Yg30 {F}(start s t:state 64 F)old next ws lo hi bs storage index:Yo t next ->w2n old<=w2n next<=w2n Yz ->Y2Q start s old ws lo hi bs storage ->YduW s ->Yan s bs 72(Yx index) ->YaP s old index ->Yau index=20 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,Yg2y ws hi bs a \/Yg2x storage a \/Yg2x index a ->memory t a=memory s a) ->YiX start t.
Proof.
intros Hp Range Layout Order Slot Index Width D Byte W B Keep.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&Ready&Size&_).
apply(Yg2z start s t old next ws lo hi bs storage storage index Hp Range Layout Order eq_refl);try assumption.
- destruct Ready as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(YlA s t old next _ _ _(table_lanes storage)_ Content(proj1 Range)Wd eq_refl D Byte).
intros b n a Seg Cell;apply Keep;right;left;exists b,n;auto.
- apply(YqF t old next index(proj1 Range));apply(Yeq s t old index Index D Byte).
intros b n a Seg Cell;apply Keep;right;right;exists b,n;auto.
- intros;apply Keep;auto.
Qed.
End QbOc.
Module QbOd.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Definition Yg31 {F}(s:state 64 F)hp bs:=exists x,Yan s bs 32(Yx x) /\Yau x=20/\Ybd s hp x.
Lemma Yg32 {F}(s:state 64 F)hp bs old:List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall x,List.In x old ->Ybd s hp x) ->Yg31 s hp bs.
Proof.
intros R Items.
assert(Pick:forall kinds xs,List.Forall2(YaR s bs)kinds xs ->List.In(Build_record_table 32 20 24 32)kinds ->exists x,List.In x xs/\Yan s bs 32(Yx x) /\Yau x=20).
{ intros kinds xs Rep;induction Rep as[|r x rs ys Rep Rest IH];[contradiction|].
intros[Eq|In];[subst r;exists x;split;[now left|exact(conj(proj1 Rep)(proj1(proj2 Rep)))]|].
destruct(IH In)as(z&Zin&Row);exists z;split;[now right|exact Row]. }
destruct(Pick _ _ R ltac:(cbn[block_rows List.app List.In];tauto))as(x&In&Slot&Width).
exists x;exact(conj Slot(conj Width(Items _ In))).
Qed.
Theorem Yg33 {F}(t:state 64 F)next bs pl rows n bo arr tx log builder:Yo t next ->Ya1 t bs pl rows n bo arr tx log builder ->Yg31 t next bs.
Proof.
intros Hp(hp&oldrows&fresh&Ptr&Al&Lim&BsRange&TxRange&Bs&Tx&Reps&_&_&Group&_).
unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
apply(Yg32 t next bs oldrows Reps);intros x H.
destruct(Y4k t next _ _ Group)as(Items&_);exact(proj1(Items x ltac:(apply in_or_app;now left))).
Qed.
Theorem Yg34 {F}(start s t:state 64 F)old next ws lo hi bs storage:Yo t next ->w2n old<=w2n next<=w2n Yz ->Y2Q start s old ws lo hi bs storage ->YduW s ->Yg31 t next bs ->YcG t bs ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,Yg2y ws hi bs a ->memory t a=memory s a) ->YiX start t.
Proof.
intros Hp Grow Layout Order(x&Slot&Width&Ready) (ht&index&Ht&Idx&Link&IdxSize)D Byte W B Keep.
unfold Yo in Hp,Ht;rewrite Hp in Ht;injection Ht as<-.
assert(Back:forall off tab,(off=32 \/off=72) ->Yan t bs off tab ->Yan s bs off tab).
{ intros off tab O(Dom&V);split;[now rewrite<-D|unfold Yj in*;rewrite Keep in V;[exact V|unfold Yg2y;destruct O as[->| ->];auto]]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&_& (_&Field) &_).
destruct(Back 32 _(or_introl eq_refl)Slot)as(_&New);rewrite Field in New;injection New as Eq.
exact(Yg2z start s t old next ws lo hi bs storage x index Hp Grow Layout Order(eq_sym Eq)Ready Width(Back 72 _(or_intror eq_refl)Idx)Link IdxSize D Byte W B Keep).
Qed.
End QbOd.
Module QbOe.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 QgJ Qaz Qbb Qk2.
Theorem Yg35 {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder(buf:word 64) (size:N):Ydo(Ybq bs pl rows n log bo arr builder tx)tx buf 64 ->size<=64 ->Ya1 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)size ->YiX start s ->YiX start t.
Proof.
intros Scratch Size(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Low Gl D Byte W((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaF]) ->Yan s bs(record_offset spec)(Yx peer) ->Ybd s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybn s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y4k s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya8 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaF index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Next:Yo t hp)by(unfold Yo;now rewrite Gl).
apply(Yg30 start s t hp hp ws lo hi bs storage index Next ltac:(lia)Layout Order Ix Link IdxSize D Byte);try now rewrite Gl.
intros addr[Control|Rows].
- apply W;left;destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Away:forall item,List.In item old ->Yg2x item addr ->memory t addr=memory s addr).
{ intros item In(b&len&Seg&C);assert(All:List.In item(old++fresh))by(apply in_or_app;auto).
pose proof(proj2(proj1 Group item All)buf 64 b len Scratch Seg)as Apart.
unfold YV in Apart;unfold YB in C;apply W;lia. }
destruct Rows as[StWord|IxWord];[exact(Away storage StIn StWord)|exact(Away index IxIn IxWord)].
Qed.
End QbOe.
Module QbOf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import QarV Q7c ProtectedGlobal Qdd Qasl QNl QaP.
Import QbOe Qjv.
Theorem Yg36 {F}(start s t:state 64 F)p buf bs pl rows n bo arr tx log:YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->evaluate(p,s)=(None,t) ->YiX start s ->YiX start t.
Proof.
intros Piece M K Low Hi Group Run.
destruct(YLJ s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Around).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yg35 start s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf 64);try assumption;try lia.
- left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
- apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity.
Qed.
End QbOf.
Module QbOg.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9.
Theorem Yg37 {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros owns(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Member Slot M T K V Fit Query Run((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaF]) ->Yan s bs(record_offset spec)(Yx peer) ->Ybd s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybn s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y4k s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya8 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaF index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
destruct(Ybn s tx _ _ row Tx Member)as(pre&item&post& -> & ((_&Field) &Size&_)).
rewrite Slot in Field;injection Field as Addr.
rewrite app_assoc in Group,Unique.
destruct(YczR s t hp owns(old++pre)item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite<-Addr;exact T)K V Run)as(stop&a&P&Align&Span&Kept&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yg30 start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize D Byte).
- exact(Yar _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yar _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
- intros addr[Control|Rows].
+apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold Ybq;right;right;right;right;right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct Rows as[(b&len&S&C)|(b&len&S&C)];apply(Keep b len addr);try exact C;right;
[exists storage|exists index];split;try exact S;apply in_or_app;left;apply in_or_app;now left.
Qed.
End QbOg.
Module QbOh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 Qeb QbOg.
Theorem Yg38 {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key:Ya1 s bs pl rows n bo arr tx log builder ->mapped s ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->YiX start s ->YiX start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp&old&fresh&Ptr&Al&Lim&Room&_&_&Ts&_&Tx&_).
set(spec:=Build_record_table 8 20 24 32).
assert(Member:List.In spec tx_rows)by(left;reflexivity).
destruct(Ybn s tx _ _ spec Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)key(proj1 M)Ts Slot Arg Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Se:Yj en tx(record_offset spec)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset spec)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Bound:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
apply(Ytv start fin t Exit).
exact(Yg37 start en fin bs pl rows n bo arr tx log builder spec(Yx item)key(n2w 1)ret Ge Member Se Me T K V ltac:(change(w2n key+20<=dimword 64);lia)
(Yxw bs pl rows n log bo arr builder tx key 20 Low High Bound)Body(Ytv start s en Entry Own)).
Qed.
End QbOh.
Module QbOi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QnQ QjS QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Theorem Yg39 {F}(start s t:state 64 F)bs hp item key value ret:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->aligned 3 hp ->w2n hp<=w2n Yz ->
(forall stop,Yo t stop ->Yg31 t stop bs) ->Yo s hp ->Yan s bs 72(Yx item) ->YaP s hp item ->Yau item=20 ->YJX(Yx item)(array_order(table_arrays_at item))(YcX(table_arrays_at item))key hp(Yau item) ->mapped s ->Ya s(strlit "t")(Yx item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros Bs Al Lim Storage H Slot R Size Rel M T K V Run((old&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit&_&St&_).
rewrite Bs in B;injection B as<-.
unfold Yo in H,Old;rewrite H in Old;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_&Above);specialize(Above _ Slot).
destruct(YoX s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow).
assert(After:exists target,Yx target=Yx item/\Yau target=Yau item/\YaP t stop target).
{ destruct(YdGH s t hp item key(Word value)ret R H Al Lim Rel M T K V Run)as[Same|(ns&ord&ht&Ht&_&Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(YqF t hp stop item(proj1 Grow)Same)]].
- unfold Yo in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
lazymatch type of Moved with YaP _ _ ?r=>exists r;exact(conj eq_refl(conj eq_refl Moved))end. }
destruct After as(target&Addr&Width&Done).
pose proof(proj1 R)as(_&_&_&_&_&_&_&End&pos&idx&live&slots&Lay&_).
destruct(YdGG s _ hp _ _ _ pos _ key _ _ Lay End Al Lim Rel)as(Sep&Fit).
pose proof(YdCv s t hp item key value ret R H Lim Sep Fit M T K V Run)as Cells.
assert(Control:forall a,Yg2y ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Cells(n2w 88)(w2n bs+80-88)a).
- right;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor;lia.
- destruct Lay as((NL&NE&_) &KL&KE&_);unfold YnJ,YV;change(w2n(n2w 88:word 64))with 88;repeat split;left;lia.
- unfold YB;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct A as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Linked:YcG t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom&S);split;[now rewrite D|unfold Yj;rewrite Control;[exact S|unfold Yg2y;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(Yg34 start s t hp stop ws lo hi bs storage Ptr Grow Layout Order(Storage stop Ptr)Linked D Byte);[| |exact Control].
- exact(Yar _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yar _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End QbOi.
Module QbOj.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QsV QnK QbOi Ql7 QtF.
Local Abbreviation mark:= (Yi guestFn_record_pre_state_read).
Theorem Yg3A {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:Ya1 s bs pl rows n bo arr tx log builder ->mapped s ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp&_&_&H&Al&Lim&_&_&Bs&_).
pose proof Own as((h&ws&lo&hi&base&storage&_&_&_&_&_&_&Ws&_&B&_& (top&item&Ptr&Slot&Row&Size) &St&_) &Order).
rewrite Bs in B;injection B as<-. unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(_&_&Before);specialize(Before _ Slot).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&k&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Arg;rewrite Arg in Input;injection Input as<-.
destruct(Yd5G s t bs pl rows n bo arr tx log builder key ret M Active Low High Arg Run)as(After&_).
apply(Ytv start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Se:Yan en bs 72(Yx item))by(change(Yan(Yl en)bs 72(Yx item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
apply(Yg39 start en fin bs hp item key(n2w 1)rv Bg Al Lim);try assumption.
- intros stop P;apply(Yg33 fin stop bs pl rows n bo arr tx log builder P).
change(Ya1(Yl fin)bs pl rows n bo arr tx log builder);rewrite<-Exit;exact After.
- exact(Yib s en hp item Entry Row).
- left;left;rewrite Size;lia.
- exact(Ytv start s en Entry Own).
Qed.
End QbOj.
Module QbOk.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC.
Import QoX Qbm Qeb QaB.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qof QYq QuP.
Local Abbreviation optional_tail:=(YmT(Yi guestFn_get_account_optional)).
Local Abbreviation pre:=(Yi guestFn_get_pre_state_account_optional).
Import QnK Qam.
Definition block_lookup_tail:=YmT pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qcy QaRG.
Local Abbreviation opttail:=(YmT(Yi guestFn_get_account_optional)).
End QbOk.
Module QbOl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 Qeb QbOg QaV QLW QsV QbOh QbOj QiQ QDk Qcy QbOk QaB Qaf QJ QaZ.
Local Abbreviation opt:= (Yi guestFn_get_account_optional).
Theorem Yg3B {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder addr rv:let group:=fun u=>Ya1 u bs pl rows n bo arr tx log builder in
mapped s ->group s ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall before last v,reached opt s after_block_read before ->Ya before(strlit "addr")addr ->group before ->YiX start before ->evaluate(after_block_read,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->YiX start last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YiX start s ->YiX start t.
Proof.
intros group M Active Lo Hi A Witness Run Own.
assert(GroupFrame:forall u z,Yl z=Yl u ->group u ->group z).
{ intros u z E G;change(group(Yl z));rewrite E;exact G. }
destruct(YaD(YdZ 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(proj1(Yd7b s u bs pl rows n bo arr tx log builder addr M Active Lo Hi A Mark))as U.
pose proof(Yg38 start s u bs pl rows n bo arr tx log builder addr Active M Lo Hi A Mark Own)as Ru.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmT opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4s _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(Ytv start u t Frame Ru).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(GroupFrame u m Frame U)as Gm.
pose proof(proj1(Yd7b m z bs pl rows n bo arr tx log builder addr Mm Gm Lo Hi Key Again))as Gz.
pose proof(Yg38 start m z bs pl rows n bo arr tx log builder addr Gm Mm Lo Hi Key Again(Ytv start u m Frame Ru))as Rz.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Ypq _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(Ytv start z t(eq_trans Final Same)Rz).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(GroupFrame z en Entry Gz)as Ge.
pose proof(proj1(Yd5G en f bs pl rows n bo arr tx log builder addr r Me Ge Lo Hi Ae Record))as Gf.
pose proof(Yg3A start en f bs pl rows n bo arr tx log builder addr r Ge Me Lo Hi Ae Record(Ytv start z en Entry Rz))as Rf.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(Ytv start last t(eq_trans Final Last)(Witness before last v Visit Ab(GroupFrame f before Exit Gf)(Ytv start f before Exit Rf)End Time)).
Qed.
End QbOl.
Module QbOm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import SourceSemantics.
Import Qcn QG QJ Qaf Qaa Qgn Qgc Qcy Qbh QanY Qc2 QdD Qcz Qaj Qai.
Lemma Yg3C {F}(s:state 64 F)hp row a:Ybd s hp row ->Yg2x row a ->w2n(Yx row)<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(Base&Width&Wide&Content)(b&len&Seg&Cell).
pose proof(Ycw s hp _ _ _ _ Content Base Wide b len Seg)as(_&_&Top).
destruct Content as(_&_&_&_&_&pos&idx&live&slots& ((NL&NE&_) &KL&KE&_) &_).
unfold YB in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yg3D input ctxt s0 k en last nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->YiX start en ->YiX start last.
Proof.
intros D start At Initial Nib Prior Saved Run((hp&ws&lo&hi&bs&storage&H&Layout) &Order).
pose proof Layout as(Lim&_&Floor&Hi&WsEnd&Ws&Registry&Bs&BsFit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&StLow&ILow);specialize(ILow _ Ix).
pose proof Registry as(_&_&_&Nibble&_);specialize(Nibble nib Initial).
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yh)by exact(YP _ _ Cs _ _ At).
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg30 start en last hp next ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yar _ _(proj1 decoder_keeps_ws) (after_block_read,en)C eq_refl _ _ Run).
- exact(Yar _ _(proj1 block_pointer_after_init) (after_block_read,en)C eq_refl _ _ Run).
- intros a Where;apply(YjW en last a rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a 0 rv D At H Lim);try assumption;try apply N.le_0_l;destruct Where as[[->|[(L&U)|[->| ->]]]|[Storage|Index]];try rewrite Yq by(pose proof(w2n_lt hp);lia);try pose proof(Yg3C en hp storage a Ready Storage);try pose proof(Yg3C en hp index a(proj1 Link)Index);lia.
Qed.
End QbOm.
Module QbOn.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 Qme QKc Qfp QJR Qdi Qfh.
Theorem Yg3E {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp row key:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->Yau row=20 ->Ywt s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->let a:=table_arrays_at row in YoU(Yx row)hp(array_keys a)(array_nodes a)(array_order a)(YcX a)(table_stride row)key 20.
Proof.
intros(top&old&fresh&Ptr&A&High&BF&TF&Bs&Ts&Bl&Tx&ND&Group&Bounds)H(_&Slot)R Width Query Fit a.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Ybn s bs _ _ YaF Bl ltac:(apply in_or_app;right;now left))as(pre&item&post&E& ((_&S) &_)).
change(Yj s bs 72=Word(Yx item))in S;rewrite Slot in S;injection S as Addr.
assert(I:List.In item old)by(rewrite E;apply in_elt).
destruct(Y4k s hp _ _ Group)as(IG&_).
assert(Eq:row=item)by(apply(Ya8 s hp hp row item(proj1 R)(proj1(IG item ltac:(apply in_or_app;now left))));congruence).
subst item.
specialize(Query hp old fresh Bl Tx Group).
assert(Away:forall q,List.In q fresh ->Yaw(YZ q)row).
{ intros q J;apply(proj2 Group);try(apply in_or_app;auto).
rewrite E,<-app_assoc,map_app in ND;cbn[map]in ND;intros Same.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx row)ND).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;now right. }
pose proof(proj1 R)as(_&_&_&_&_&_&_&_&pos&nxt&live&slots&Lay&_).
pose proof Lay as(_&_&_&_&Size&_);rewrite Width in Size.
apply Yblj;[lia|exact Size|exact Fit| |].
- intros x X;destruct(Query x X)as(q&b&len&J&Seg&Cell).
pose proof(Yde s hp q b len(proj1(proj1 Group q ltac:(apply in_or_app;now right)))Seg);unfold YB in Cell;lia.
- intros x X;destruct(Query x X)as(q&b&len&J&Seg&Cell).
destruct(proj1(Yfk _ _)(Away q J)b len Seg)as(Hd&Ks&Ns&Os).
unfold Yblh;pose proof(contained_outside _ _ _ _ _ Cell Hd);pose proof(contained_outside _ _ _ _ _ Cell Ks);pose proof(contained_outside _ _ _ _ _ Cell Ns);pose proof(contained_outside _ _ _ _ _ Cell Os);tauto.
Qed.
End QbOn.
Module QbOo.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QnQ QjS QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QFF QbOn QJR Qcm Qbs.
Theorem Yg3F {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp item key value ret:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->Yan s bs 72(Yx item) ->YaP s hp item ->Yau item=20 ->Ywt s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "t")(Yx item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros Active H Slot R Size Query Fit M T K V Run((old&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Active as(front&_&_&Ptr0&Al&Lim&_&_&Bs&_).
unfold Yo in Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit&_&St&_).
rewrite Bs in B;injection B as<-.
unfold Yo in H,Old;rewrite H in Old;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_&Above);specialize(Above _ Slot).
destruct(YoX s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow).
pose proof(Yg3E s bs pl rows n bo arr tx log builder hp item key Active H Slot R Size Query Fit)as Q.
destruct(YeBp s t bs pl rows n bo arr tx log builder YaF(Yx item)key value ret M Active
ltac:(apply in_or_app;right;now left) (proj2 Slot)T K V Fit Query Run)as(New&Words&Counts).
assert(After:exists target,Yx target=Yx item/\Yau target=Yau item/\YaP t stop target).
{ destruct(YeKl s t hp item key value ret R H Al Lim ltac:(rewrite Size;exact Q)M T K V Run)as[Same|(ns&ord&ht&Ht&_&Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(YqF t hp stop item(proj1 Grow)Same)]].
- unfold Yo in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
lazymatch type of Moved with YaP _ _ ?r=>exists r;exact(conj eq_refl(conj eq_refl Moved))end. }
destruct After as(target&Addr&Width&Done).
assert(Control:forall a,Yg2y ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Words(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybq;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct A as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Linked:YcG t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom&S);split;[now rewrite D|unfold Yj;rewrite Control;[exact S|unfold Yg2y;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(Yg34 start s t hp stop ws lo hi bs storage Ptr Grow Layout Order(Yg33 t stop bs pl rows n bo arr tx log builder Ptr New)Linked D Byte);[| |exact Control].
- exact(Yar _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yar _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End QbOo.
Module QbOp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QsV QnK QbOi Ql7 QtF.
Local Abbreviation mark:= (Yi guestFn_record_pre_state_read).
Import QJR QbOo.
Theorem Yg3G {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:Ya1 s bs pl rows n bo arr tx log builder ->mapped s ->Ywt s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->Ya s(strlit "addr")key ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros Active M Query Fit Arg Run Own;pose proof Active as(hp&_&_&H&Al&Lim&_&_&Bs&_).
pose proof Own as((h&ws&lo&hi&base&storage&_&_&_&_&_&_&Ws&_&B&_& (top&item&Ptr&Slot&Row&Size) &St&_) &Order).
rewrite Bs in B;injection B as<-. unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(_&_&Before);specialize(Before _ Slot).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&k&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Arg;rewrite Arg in Input;injection Input as<-.
apply(Ytv start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Se:Yan en bs 72(Yx item))by(change(Yan(Yl en)bs 72(Yx item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Q:Ywt en bs pl rows n bo arr tx log builder key 20)by(change(Ywt(Yl en)bs pl rows n bo arr tx log builder key 20);rewrite Entry;exact Query).
exact(Yg3F start en fin bs pl rows n bo arr tx log builder hp item key(n2w 1)rv Ge Pe Se(Yib s en hp item Entry Row)Size Q Fit Me T K V Body(Ytv start s en Entry Own)).
Qed.
End QbOp.
Module QbOq.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 Qeb QbOg QaV QLW QsV QbOh QbOj QiQ QDk Qcy QbOk QaB Qaf QJ QaZ.
Local Abbreviation opt:= (Yi guestFn_get_account_optional).
Import SourceSemantics.
Import Qaa Qaj Qab Qav QbOl QbOY QbOm QG Qai.
Local Abbreviation withdraw:= (Yi guestFn_process_withdrawals).
Import QJR QbOp.
Theorem Yg3H input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start withdraw entry ->reached withdraw entry block_lookup_tail s ->Ya1 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywt s bs pl rows n bo arr tx log builder addr 20 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->YiX start s ->YiX start t.
Proof.
intros D start Root At G Addr Fit Query U P Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Lookup.
destruct(Ypq block_lookup_tail s s t addr rv(reached_root _ _) (YP _ _(proj1 M)_ _ Lookup)Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- exact(Ytv start s t Fr Own).
- assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Ywt en bs pl rows n bo arr tx log builder addr 20)by(change(Ywt(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
pose proof(Yg3G start en fin bs pl rows n bo arr tx log builder addr val Ge(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Lookup Visit))Q Fit Arg Mark(Ytv start s en Eq Own))as R.
destruct(Yg2o input ctxt s0 k entry _ before D Root(Yn _ _ _ _ _ _ At Reach))as(nib&Now&Initial).
exact(Ytv start last t Exit(Yg3D input ctxt s0 k before last nib rv D(Yn _ _ _ _ _ _ Lookup Reach)Initial Now U P Read(Ytv start fin before Back R))).
Qed.
End QbOq.
Module QbOr.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9.
Section Protect.
Context {F:Type}(s:state 64 F)(hp ws:word 64)(hi:N)(bs:word 64)(storage index:table_instance).
Lemma Yg3I old fresh owns(covered:word 64->N->Prop):List.Forall2(YaR s bs)(block_rows++[YaF])old ->YdQ s hp owns(old++fresh) ->Yan s bs 32(Yx storage) ->Ybd s hp storage ->Yan s bs 72(Yx index) ->Ybd s hp index ->w2n YG<=hi ->hi<=w2n ws ->w2n ws+8<=w2n bs ->w2n bs+80<=w2n hp ->covered(n2w 88)(w2n bs+80-88) ->
(forall r b len,List.In r old ->YZ r b len ->covered b len) ->forall a,Yg2y ws hi bs a \/Yg2x storage a \/Yg2x index a ->exists b len,covered b len/\YB b len a.
Proof.
intros Block Group St Ready Ix Link Floor Hi Early BsFit Prefix Segments.
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaF]) ->Yan s bs(record_offset spec)(Yx peer) ->Ybd s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybn s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y4k s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya8 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaF index);[apply in_or_app;right;now left|exact Ix|exact Link]).
intros addr[Control|Rows].
- exists(n2w 88),(w2n bs+80-88);split;[exact Prefix|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Rows as[(b&len&Seg&Cell)|(b&len&Seg&Cell)];exists b,len;split;try exact Cell;
[exact(Segments storage b len StIn Seg)|exact(Segments index b len IxIn Seg)].
Qed.
End Protect.
End QbOr.
Module QbOs.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 QbOr.
Theorem Yg3J {F}(start s t:state 64 F)hp stop bs old fresh owns(protected:word 64->N->Prop):Yo s hp ->Yo t stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->YdQ s hp owns(old++fresh) ->protected(n2w 88)(w2n bs+80-88) ->
(forall r b len,List.In r old ->YZ r b len ->protected b len) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall b len a,protected b len ->YB b len a ->memory t a=memory s a) ->YiX start s ->YiX start t.
Proof.
intros H P Span Bs Block Group Prefix Sep Dom Byte Ws1 Bs1 Keep((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
apply(Yg30 start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte Ws1 Bs1).
intros a Cell;destruct(Yg3I s hp ws hi bs storage index old fresh owns protected Block Group St Ready Ix(proj1 Link)ltac:(lia)Hi Early BsFit Prefix Sep a Cell)as(b&len&R&In).
exact(Keep b len a R In).
Qed.
End QbOs.
Module QbOt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import Parameters.
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl Qag QdA QfX Qao Qcs Qcn Qco Qau QG QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah Qasq Qxz QbP QLz Qasl QVh QyJ QaI Qarv Qaql.
Local Abbreviation Yg0:=(YhH false).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Qk4 QX8 QlG Qc1 Qasr Qast Qbh Ql7 Qbg Qbf Qaq Qag Qasu Qau8 Qau9 QauA Qev Qi3 QMQ Qiw QauB QHq Qau0 Qjs QdW Qdh Qoh QBD Qhz Qq7 QauC Qfd QkS QZE Qcj QbOs Qjv QgT Qne Qfj.
Example alloc_preserves_replay_globals:keeps_key(strlit "ws")Ynm Yg0=true/\ keeps_key(strlit "bs")Ydm Yg0=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yg3K {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yg0 s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Ya1 s bs pl rows n bo arr tx log region ->YEh s bs pl rows n bo arr tx log region buf ->evaluate(Yg0,s)=(Some(panSem.Return rv),t) ->YiX initial s ->YiX initial t.
Proof.
intros region M Base Root Low Before Hi Align KB(hp&old&fresh&H&A&Max&BL&TL&Bs&Ts&B&T&Unique&Gr&Bounds)Index Run.
destruct(Index hp old fresh H B T Gr)as(r&Global&Width&Order&Ready&Apart&Scratch).
set(owns:=YMr bs tx(old++fresh)).
assert(Sep:Yaw(Yuu owns buf)r).
{ intros b k c len[O|O]Seg;[exact(Apart b k c len O Seg)|exact(Scratch b k c len O Seg)]. }
assert(Range:forall b k,Yuu owns buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L&W&Wide&Content);exact(Yhi s hp _ _ _ _ Content L Wide b k Seg).
- unfold sourceBase in Low;lia. }
destruct(YeDi initial s t hp r buf rv owns M Base Root H A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)as(top&arrays&Ptr&Al&Span&New&Away&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yg3J initial s t hp top bs old fresh _ owns H Ptr Span Bs B Gr(or_introl(conj eq_refl eq_refl))_ D Byte _ _ _).
- intros q b k In Seg;right;right;exists q;split;[apply in_or_app;auto|exact Seg].
- exact(Yar _ _(proj1 decoder_keeps_ws)(Yg0,s)(YP _ _(proj1 M)_ _ Root)(proj1 alloc_preserves_replay_globals)_ _ Run).
- exact(Yar _ _(proj1 block_pointer_after_init)(Yg0,s)(YP _ _(proj1 M)_ _ Root)(proj2 alloc_preserves_replay_globals)_ _ Run).
- intros b k x O Cell;apply(Words b k x O Cell);unfold YB in Cell.
destruct O as[(-> & ->)|[(-> & ->)|(q&In&Seg)]].
+change(w2n(n2w 88:word 64))with 88 in Cell;unfold sourceBase in Low;lia.
+lia.
+assert(Buf:Ydo(Ybq bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold Ybq,region;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YV in*;lia.
Qed.
End QbOt.
Module QbOu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qav QX8 QZq QY9 QeE Qxz QLz Qcy Qaug Qauh QHq Qasu Qasr Qas Qar.
Import alignment.
Import Parameters.
Import Qaui Qauj Qaul Qig QXQ QkB Qdh Qfd Qhz Qep Qd8 QTx Q7c Qaql Qaum QbOf QbOq QbOt Qjv Qank.
Theorem Yg3L input ctxt s0 k entry s t bs pl rows n bo arr tx log buf nib(cell:word 64)pins rv
hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start(Yi guestFn_process_withdrawals)entry ->reached(Yi guestFn_process_withdrawals)entry index_body s ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y10 pins ->Ya1 s bs pl rows n bo arr tx log builder ->Ywl s tx pins ->YqP s bs pl rows n bo arr tx log builder buf segments records zones ->YcM s hp directory segments records zones ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeF3 s bs pl rows n bo arr tx log builder ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->YiX start s ->YiX start t.
Proof.
intros D start builder Root At KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Own.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YeFB input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins 0 rv hp directory segments records zones floor(YiX start)D Full KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run(N.le_0_l _) (Ytv start s(Yl s)eq_refl Own))as Transfer.
apply(Ytv start(Yl t)t eq_refl).
refine(proj1(Transfer _ _ _)).
- intros p x y Piece Mx Key Active Do O;apply(Ytv start y(Yl y)eq_refl).
exact(Yg36 start x y p buf bs pl rows n bo arr tx log Piece Mx Key Low Hi Active Do(Ytv start(Yl x)x eq_refl O)).
- intros x y addr val Visit Active Arg Fit Q Read O;apply(Ytv start y(Yl y)eq_refl).
exact(Yg3H input ctxt s0 k entry x y bs pl rows n bo arr tx log builder addr val D Root(Yn _ _ _ _ _ _ At Visit)Active Arg Fit Q U P Read(Ytv start(Yl x)x eq_refl O)).
- intros x y val Visit Key Active Ix Alloc O;apply(Ytv start y(Yl y)eq_refl).
refine(Yg3K start x y bs pl rows n bo arr tx log buf val M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full Visit)_ Low Hi Align Key Active Ix Alloc(Ytv start(Yl x)x eq_refl O)).
change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia.
Qed.
End QbOu.
Module QbOv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qav QZq QY9 Qxz QLz Qcy QX8 Q0T QTq QWW QWK QXn Qjg Qii QeE QdR QbN Qck Qjw QDP Qai Qag QvJ Qah Qa7 QgV Qaui QT7 QHq Qar.
Import alignment.
Import Qaum Qig Qdh Qfd Qep Qd8 Qhz QTx QbOu Qjv.
Theorem Yg3M input ctxt s0 k body en w pl rows n bo arr idx buf(cell:word 64)pins nib b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya1 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl u(w_ts w)pins ->YqP u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcM u hp directory segments records zones ->YlB u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YiX start u ->YiX start z.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor Own.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ Cs _ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)YbC=Some(ValWord buf)).
{ rewrite(YeCr body u _ Ce Full),<-(YeCr body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaH Ys1 Ybm=true)Hit));exact Nib. }
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(Yg3L input ctxt s0 k body u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins val
hp directory segments records zones floor D Root Full Key Ni NL Floor Before ltac:(lia)Align Hi(Ye6d pins Off)G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run Own).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
exact(YeDN start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
Qed.
End QbOv.
Module QbOw.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 QgJ Qaz Qbb Qk2 QbOe.
Theorem Yg3N {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:let buf:=YE bs in Ya1 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->YiX start s ->YiX start t.
Proof.
intro buf;apply(Yg35 start s t bs pl rows n bo arr tx log builder buf 52).
- exact(active_key_region bs pl rows n bo arr tx log builder).
- lia.
Qed.
End QbOw.
Module QbOx.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgJ Qaz.
Import alignment.
Import QbOg Qank Qjv.
Theorem Yg3O {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->YiX start s ->YiX start t.
Proof.
intros M G addr FitKey Addr Run Own;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Ycz addr(record_key_size row)a ->exists b len,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len/\YB b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(YnA addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(Ytv start fin t Exit).
exact(Yg37 start en fin bs pl rows n bo arr tx log builder row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body(Ytv start s en Entry Own)).
Qed.
End QbOx.
Module QbOy.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 QbOw QbOx Qank Qjv QanX.
Lemma Yg3P {F}(start s t:state 64 F):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YiX start s ->YiX start t.
Proof.
intros Same D B(Live&O);injection Same as Mem G;split.
- apply(Ydty start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(Ydua s t);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-D|unfold Yj in*;now rewrite Mem in V].
+exact O.
Qed.
Import Qem Qaq Qbs.
Theorem Yg3Q {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros buf M G Buf Lo Floor Run Own.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(Yg3P start s t Data Dom Byte Own).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(Yg3P start s en Before De Be Own)as Oe.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y4O entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;pose proof(Yg3N start entry z bs pl rows n bo arr tx log builder Ge0 Lo Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around(Ytv start en entry eq_refl Oe))as Oz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(Yg3O start u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write(Ytv start z u eq_refl Oz))as Om.
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(Yg3P start mid t All);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Om].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End QbOy.
