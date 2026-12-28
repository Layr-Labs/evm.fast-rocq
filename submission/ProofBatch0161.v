From Candidate Require Import ProofBatch0103 ProofBatch0053 ProofBatch0000 ProofBatch0069 ProofBatch0042 ProofBatch0014 ProofBatch0125 ProofBatch0015 ProofBatch0061 ProofBatch0070 ProofBatch0054 ProofBatch0046 ProofBatch0018 ProofBatch0001 ProofBatch0023 ProofBatch0005 ProofBatch0035 ProofBatch0047 ProofBatch0009 ProofBatch0065 ProofBatch0056 ProofBatch0055 ProofBatch0012 ProofBatch0022 ProofBatch0026 ProofBatch0049 ProofBatch0004 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0043 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0051 ProofBatch0044 ProofBatch0038 ProofBatch0027 ProofBatch0030 ProofBatch0073 ProofBatch0062 ProofBatch0058 ProofBatch0057 ProofBatch0063 ProofBatch0025 ProofBatch0003 ProofBatch0007 ProofBatch0020 ProofBatch0074 ProofBatch0059 ProofBatch0064 ProofBatch0071 ProofBatch0006 ProofBatch0066 ProofBatch0019 ProofBatch0008 ProofBatch0011 ProofBatch0041 ProofBatch0028 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0075 ProofBatch0084 ProofBatch0093 ProofBatch0089 ProofBatch0120 ProofBatch0067 ProofBatch0078 ProofBatch0090 ProofBatch0124 ProofBatch0077 ProofBatch0118 ProofBatch0129 ProofBatch0068 ProofBatch0114 ProofBatch0104 ProofBatch0105 ProofBatch0094 ProofBatch0130 ProofBatch0127 ProofBatch0128 ProofBatch0126 ProofBatch0034 ProofBatch0080 ProofBatch0123 ProofBatch0076 ProofBatch0087 ProofBatch0131 ProofBatch0091 ProofBatch0099 ProofBatch0045 ProofBatch0081 ProofBatch0083 ProofBatch0082 ProofBatch0072 ProofBatch0088 ProofBatch0021 ProofBatch0092 ProofBatch0060 ProofBatch0100 ProofBatch0101 ProofBatch0097 ProofBatch0106 ProofBatch0122 ProofBatch0121 ProofBatch0086 ProofBatch0085 ProofBatch0098 ProofBatch0138 ProofBatch0119 ProofBatch0116 ProofBatch0117 ProofBatch0132 ProofBatch0137 ProofBatch0135 ProofBatch0133 ProofBatch0095 ProofBatch0111 ProofBatch0079 ProofBatch0112 ProofBatch0136 ProofBatch0141 ProofBatch0150 ProofBatch0151 ProofBatch0140 ProofBatch0152 ProofBatch0155 ProofBatch0154 ProofBatch0149 ProofBatch0156 ProofBatch0157 ProofBatch0158 ProofBatch0160 ProofBatch0159 ProofBatch0146 ProofBatch0147 ProofBatch0142 ProofBatch0144 ProofBatch0148 ProofBatch0134 ProofBatch0139 ProofBatch0096 ProofBatch0102 ProofBatch0110 ProofBatch0109.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations SourceAllocation Parameters.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.semantics Require ast.

Module QbKz.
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
Import QIJ Qb0 QT QbX Qai QJ Qew Qaa QN QG Qkm.
Import words.
Import Q08 QG Q5f Qnv Qou Qbb Qah QQ Qaf QJ QN QT QU.
Import Qkm QakR QaaY QqI.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH Qbc Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp.
Import QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qay Qgs Qgp Qgq Qfr QaA Qej.
Import Qgt Qgj Qc0 Qf0 QcW.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC.
Import Qgy Qb3.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import QeG.
Import QbX Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import Qq4 QqR Qsq Qb7.
Import QZA QZu QfF Qtb.
Import QZ6 QL6 QGP QKn QLA QvX QcZ.
Import Qk0 QFG Q9U Q2M Qso QmM QuQ.
Import QaaX Q07 QeO Qet Qpb QIE.
Import Qsd QZp QAf Qh7 Qd2 QGO Qfa Qbz.
Import QQn.
Import Qaau QiQ QtW Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW QaK.
Import Q68.
Import Qajo Qaj8 QgD Qcq.
Import Q8j Qaa9 Qab3 QdP QO2 Qd7.
Import QajJ.
Import QaiP.
Import Qaav.
Import Qalk.
Import QHh Qct.
Import QajK Qnc.
Import Qaj9.
Import Qaq QRZ.
Import Qaez.

Import QFa Q3k.

Import Qmn Qajd QSI Qcn Qjr Q2K QfA QVs.
Import QakO.
Import QsR Qajt Qld QbM QbS.
Import QakV QCs.
Import QakW Qkp.
Import Qaei.
Import option.
Import QaF QaN QgH QmY Qcy.
Import QaG QbK Qbo.
Import Q8k Qco Qbn Q42 QSA QbX QdK Qas Qh5 Qey QpB.
Import QoF.
Import Q0N Q7m Qac9.
Import Qaes Qxr Qcg.
Import Qaej.
Import Qa7 QaI QgT QhJ Q9l QaC.
Import asm.
Import list.
Import alist.
Import Qdo Qc8 QdM Qvp Qjt Qee Qlt QfD Qs2 Qff Qsf QVi.
Import QaaZ Qeh.
Import Qb2 Qd4 Qh6 Qhw Qtk Q15.
Import Q6R Qaek Q1w.

Import Q5W.
Import Qahc.
Import Qr0 Qrw.
Import Qakq.
Import Q1C.
Import QbY QeV.
Import Qcl.
Import QgN QeW.
Import QkT.
Import QaM QbD Qa8 Qfi QgQ Qls Qm5 Qa9 Qnf.
Import Qlc Qdk Qh0 Qdf.
Import QcD Qk7 Qja QeY.
Import Qn9.
Import Qeg.
Import QajY.
Import Qajl Qoi Qga.
Import QOg.

Import Qos Qdg QeP.
Import Q7K.

Import QaB QbQ QaU QfP Qci QgX.
Import QnO.
Import Qkr Qio.
Import Qgg QTh.
Import QTp Qce.
Import Qeo Qeu.
Import QwP Qcu.
Import QadF.
Import Qvi QVj Qwo QSN Qjl QyM Qex.
Import Qhe.
Import QbE Qi7 QdR.
Import Qako.
Import Qfv.
Import Qbs Qp4.
Import Q1S Q9j.

Import QvM.
Import Q6S.
Import Qqp.
Import Qfn QHz.
Import QPV QdD Qgw.
Import QoU.
Import Qve Qnv.
Import Qahy QajX QsL.
Import Qalf QajG QOO QO3.
Import QNf QX6.
Import Qpo.
Import Qc5 Q8h.

Import Qafr.
Import QAM QUV.
Import QER Qaef.
Import QhW.
Import QaiL Qou.
Import QakX QJr Qajn Qall Qalm Qaln QFS.
Import QsX QhR.
Import Qsi QrM Qnl QkX.
Import QJx Qcc QhX Qhc.
Import QKm.
Import QXQ.
Import Q78.
Import Qafb.
Import QEB QaZ Qnk.
Import QIX QahR Qahx.
Import Qf3 QGH QfH.
Import Qot.
Import ffi.
Import QiO.
Import QAr Qaeq.
Import QajI.
Import Q9S QcB QKs Qaa7.
Import Qe8.
Import Qacu.
Import QabI.
Import QadW.
Import Qtn QqC.
Import QahS Q4s.
Import Qajb Qaey QIT.
Import Qw8 QaaI QlB Qagy.
Import Qid QjE.
Import Qajm.
Import QakN QWl.
Import Qale.
Import QXL.
Import QeU Qk5 QgW QbP QdT QbW.

Import Qho QjL Qiw Qip.
Import Qkx Qhm Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE.
Import Qg8 QeC.
Import Qkh.
Import Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 QdV Qll QjI Qji.
Import Ql6 QlZ.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QjY Qmj.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qij QbT Qis Qkt.
Import Qjh Qjs.
Import QhN QcC Qcv.
Import Qe6 QgY.
Import Qm8 Ql0 QnN.
Import QrF QhO Qf2 QuY Qn8.
Import QmT.
Import QqV QrX.

Import Qj6 Qc2 Qes.
Import QEQ Qzq QiV QpG.
Import QGj QDj Qv5.
Import QFV QFp Qko.
Import QGa.

Import QiX.
Import Qwa.
Import QXZ.
Import QfS Qdj.
Import Qjd.

Import QjF Qj7 Qj8 QhE Qe9 QcF QcV.
Import QjG Qg9 Qie.
Import Qft.
Import Qg5 QeQ.
Import Qj9 Qg4.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei.
Import QcT Qdt.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb.


Import Qnm.
Import QAe.
Import QE6.
Import Qiq Qe4 Qfk Qic.
Import QajZ QakL.
Import QakM.

Import QaO QLB QFD.
Import Qaw QkM QmB QhU Qas QY QHG QGP QbX QbH Qax Qbg QaE QI5 QCx Qc9 Qkf QanT Qew QanH QL6 Qam Qar QkW Qaz QKn QLA Qbk QbV Qxr Qdo.
Import Qcx.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7.
Import QfF Qtb.
Import QvX QcZ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import Qbp QU.
Import Qa0.

Import Qbq.
Import QiX Qaz.
Import QcZ.
Import Qhp QcB.
Import QbN Qcb QaY Qwa QqR.
Import Qb7.
Import QfF.
Import QoA.
Import Qbx.
Import QlX.
Import Qys Qhy.
Import QaO QLB QanU QakE.
Import Qaba Q1I QalJ QaoD.
Import Qaw QkF QkM QhU QxF QY QiQ Qsd Qbg QAE QaD QQ QaR Qd2 Qet Qk0 Qab Qbz Qh7 Qfa QJ Qac Qag QW2 Q4B Qco QeO Qaa QN Qad Qbk Qdo.
Import Base.
Import Qav Q4B QarW QhK.
Import QkM Qb6 QxF Qas Qjr QY QiQ Qap Qbg QAE QaL Qvi Qa6 QRZ Qet Qk0 Qaf Qc9 QeO Qar Qaz Qbs Qae.
Import QU QaC Qaj QaI QaN QaF QgK QtW Qca Qbz QaY QW2 Qbk QgN Qd2 Qsd Qh7 QgT QSI QasC Qasi Qasj Qatf.
Import Qaw QkF QhU QT QZ QbM QaK Qak Qmn QbS QVs QQ QaR QuC Qab Qai QasA QfA QXO QJ Qac QapS Qco Qapx Qcn Qaa QN QG Qjt Qad Qdo.
Import HostMemory.
Import pan_commonProps.
Import QkF QhU QEf Qas2 Qco.
Import Qbx Qey Qas1 QasD.
Import QbY.
Import QU9 Qaua QO9.
Import QXQ QLB.
Import Q1C.
Import Qcw Qby Qil QiB.
Import QdE QjS QIJ QJm Qev Qkm QcR QahX Qdc QIK.
Import Ql2 QKp QJ7 Qdq Qbj.
Import QIW Qpi QhT.


Import Qaij.
Import Qaik.
Import QGF Qra.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import QbL.
Import Q9v.
Import Q1N.
Import Qgo.
Import QQh Qov QhY QbV QFT.
Import QYA.
Import Q9w.
Import Q9c QahJ Q8S Q8b.
Import Qgk.
Import Qr9.
Import QnH QaeZ.
Import Qah3 QLs.
Import QahK.
Import QagZ.
Import Q5o QaP.
Import Qahq.
Import Q48.
Import Qahp.
Import Q47 Qaho.
Import Q28.
Import QacW Qah4 Q4c.
Import Qum.
Import Qub.
Import QvV.
Import Qqz.
Import Q1o Qd0.
Import QoX.
Import QlR.
Import Qaw Qc1 Qim Q2B QbG Qas Qd5 QbX Qkf Qew QMl QYK QadP QMA QtJ QmD QGf Qhu Qqa Qrz Qqt Qdw Qdx QeO QjX QbB Qdp.
Import Q0l QrJ QYp QQd QLb Qbn QdJ.
Import QBa QaH.
Import QpP.
Import QRP.
Import QafC QrA Qii.
Import Qae1 Qafj Qagt Qae0.
Import Qde Qr1 QkC QcT.
Import QadD Qag0.
Import Qv8.

Import Q4l.
Import QHy.
Import Q9x QYU Qqi.
Import QabQ Q35 Qam.
Import Qaam.
Import Qah5 Qabn.
Import QaeN.
Import Qae2.
Import Qag1.
Import QHl QadC QMf QMO.
Import QacX Qdo.
Import Q4k.
Import Qlg Qj1 QafD.
Import QNh QLl QoC QHQ QCj Qah6.
Import Qaea.
Import QpF Qcx.
Import Qavl QTe Qmf QTP Qad9 QDn QRi QabR.
Import QZc QOm QalN Q4A QC0 QG7 QuZ QrR.

Import Qvu.

Import QHh QqG QGK QwM Qvi QgK QgT QK3.
Import QpW QEU.
Import Qbl QmC.
Import Q5m.
Import QnD QF7 Qp0.
Import QGd.
Import QgN.

Import QJw.
Import Q3M.
Import Q4z QZq QhK QSX.
Import Qrc QAy.

Import QIB Qyj Q1x Q3C Qq1 QaE Qa6 Q0B Qha Qaz Qbv QVx.
Import Qp3 Q3L QNq QPT Qb7.
Import QLi QXm.




Import QRC QKf.
Import QeM Q7p Q3X Q6w Qox QeT Q6g Qcn Qow.

Import Qor Qa7.
Import QVv QS8 Qr4.
Import QsB Qcj.
Import QeR QO0.
Import Qqj Q16.
Import Q7s.
Import QEZ.
Import Q1l Qjv QiS Qud Qrk QUJ Q1c Q3Y Q3Z Q30 Q3K Q4M Qsm QqN Qlw Qhk Qc8 QaG Qa4 Qkq SiteEm.
Import QKY QFJ Q6i Q6A Q6V Q7f Q7r.
Import Qxd.
Import QGk QGE QK6 QKM QoT Qos Qpr.
Import QF6.
Import QYx Qmn QJZ.

Import Qyo.
Import QU7.
Import QVb.
Import QOx.

Import QcP.
Import Q9p QPK.


Import QCm.
Import Qoz QsR.
Import Qr5 QfD Qlt QwQ.
Import QDa.
Import QIi Qwk.
Import Qrb Qjt QFX.

Import QDb QJ0.
Import QXM Qkd QFv QY5 QOj Q3h QPP Qvd QRR QhV QPW.
Import Q7V QjJ Qsc Qks.
Import QTL Q2t Q7W Q7q Q7L QMi Q7M Q7X.

Import Q0P.

Import Qaaz QIo.
Import QWU.
Import QMD.
Import Q34 Q1f Q8a.

Import QCi QzC QnS QxL QwE Qjy QVn Qabf Qaa0 Qaa1 QAA Qp7 QaaA Qly Qn5 Qoc Qoq Qyw QgO Qdg.
Import Qabg.
Import Qjg QCD QxH.

Import QRG Qet QQp QSK QQa QdM QhA Qex Qk9 Qfa QC9 QvJ Qqf Qoj Qpq QQr Q3o QCf Quc QCe QI4 QnJ Qua QBJ QmU QGu QGI.
Import Q2u QAR Qfc.
Import Qj2.

Import Qmb QeP QtP Qec QY2 QdF Qzh QqK.
Import Qzo.
Import QoS Qu2.
Import QFP QvY Qtr Qkn QnF.
Import QEV.
Import Qk2 Qnj QBN Qy9 QmS Qmo Qgz.
Import QEA Qlj Qhv QtF QqU Qrv Qu3.
Import QvI QrC QrV.



Import QmE.


Import QgQ.


Import Ql8 Qcm.
Import Qw0 QjD QbK Qno.
Import QcX.
Import QIO QJu QdP QtC QjA QaK QeH.
Import QE1 QOQ QvO Q3I QND Qmz QjH Qfm.
Import Qrh QgU Qea QdZ QbC Qmg QyL.
Import QLM.
Import QOw Qt9 QsO QnI Q4u Ql5.
Import QJf Qnz QZW.
Import Q6v QLN Q5Z QQP QMr Qwu QNO Q6e Qvx Qux.
Import QgD QSv.
Import Qp9 QQk Q6f Qgc Q0i.

Import QEY.
Import Qnc.
Import Qqs Qg1.
Import QhI Qrm QuR.
Import Qko Qhj.
Import Qo5 Qrr QmY QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs Qcz Qeo QlS.
Import Qte.
Import Qu5 QvR Qv1 Qfv Qhe Qjl QbM Qqg QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qca.
Import Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.

Import QzW QmN Qjf.
Import QuH Qp6 QmK Qbu QpV.
Import QxK Qb5 Qrd Qxs Qbt.
Import QwA QEK.
Import QJt QG2.
Import QIF Qig.
Import QYj.

Import QJM.
Import QuO.
Import Qgu Qb1.

Import Qx5.
Import QeV QoN.
Import Qab.
Import Qpc QUm Qwf QE9 Qy3 QKz.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QZG Q0z QJV QPO Qao.
Import Qgw QZ4 Q0W QPa QIu.
Import Qp4 Qr3 QdD QbA QfP.
Import QtS.
Import Qi2 QbD.
Import QeW Qn7 QMH QLf.
Import Qdl Qfz Qw3 QId Qtv.
Import Qyv QZS.
Import QeB.


Import Q9h Qid Ql0 Qd7 Qsp.
Import Qbo QPb QcO Q13.

Import QeU Qk5 QdT QbW.

Import Qho QjL Qiw.
Import Qkx Qhm Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE.
Import Qg8 QeC.
Import Qgg Qkh.
Import Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qf8 Qip QdV Qci QjI Qag Qji.

Import Qeu Ql6 QlZ Qll.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj.
Import Qbc Qap Qij QbT Qis Qkt QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qe6 QnY Qiz Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Import QbF.
Import Qs8 Qsv QbJ.
Import QtM Qus Qu0.
Import QgV Qbp Qdf.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QhC QoY Qfn Qh0.
Import QvM Qe5 Qxv.
Import MessageFields QgW.
Import QGt Qi9.
Import QzT QqQ.

Import QPG.
Import Qaf.
Import Qax Qbm.
Import QFA QaV.
Import QF4 QG Qc4 Qb0 Qbr.
Import QJE.
Import Qd2 QaR.
Import QPk Qcl.
Import QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk QaC QaI.
Import QaF QaN QhG QaU QaD QY QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.
Import Qj0 Q9E QSY QiE.
Import QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import Qbf QmZ.
Import QJ Qaa QbQ Qba.
Import QBs.
Import Qai QaY Qay.
Import QEu QYI Qdv Qeq QiR.
Import QCs.
Import QkP QLw.
Import QLD QFZ QEE QsE QrD.
Import QMC QJB Qcq.
Import QtI QCC QAd.
Import QKT Qkp QbE QdR.
Import QIY QFY QjC Qnb QEW.
Import Q9Z QFk QIs QxO QNP QyT Qv7 QN8.

Import QaaB Qmq Qsz.
Import Qct Q2Q Q2R Qae Qad Qel.
Import QHu Qqn Q22.
Import QKt Qaj QOz Qug Q6u Q6d.
Import QrS.
Import QaQ Qer Qhf QpR Qbk Qlp QaT.
Import QiD Qx9 QpN Q97 QKk Qiy Qnw QiZ QhB Qih Ql7 QcQ Qro Qh3 Qdm Qi0.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qa1 QhS QQF QSW QTi.
Import Q9V QLK QuD.

Import BBPc QwJ QuD QpN QiD.
Import QPK QxO Qdv Qeq.

Import QNr Qabh.
Import BBJump QabP Qx9.
Import BBSwap Qab8.
Import QN4 QacB QrS.
Import QN9 Qadx.
Import QOa.
Import Qadd QqX.
Import QHs Qady Qadz QadA QQA QtI QyT QCC QLY.
Import QFr.
Import QV0.

Import QFv.
Import Q4J.
Import Qadq Qp0.
Import Qaeg Q96 QacO.
Import Qaaq.



Import QIh QPh.
Import QOp QAS QBf Qwz Qqs QH2 QBI.
Import QsP QsC.

Import QDP.
Import QFW QcC QhN Qis QgY QcG.
Import QyB QR8 QaeJ.
Import QOm QaeK.
Import Qdg.
Import QNJ QxL QoS Qqb QxG Qtc QcZ QbH Qa0 QaO QxJ QzA.
Import QabZ QSm QTq QfH QwM Qmn Qvu Qos.
Import QGL QkP.

Import QQM Qk3 QJC QzT.
Import Qhe.

Import QTG Qkn.

Import QVl.
Import QSV QJq QU4.
Import QHK QVU QT9 QbW QQZ QQN.


Import QvW Qr3.
Import Qpx Qta.
Import QCp QqK QeW.
Import Qp4.
Import Qwc.
Import Qwd.
Import QAq QBO Qn7 QtS Qi2.
Import QeN.

Import QCd.
Import QEa Qvp Qs2.
Import QoN.
Import QeV.


Import QeB Qr4 Qow Qcl Qyv QmZ.
Import Qox QSG QFQ.
Import QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw QaP Qlu.
Import QRn QWb QsK QSw.
Import QWK QRe QF7 QMn QwD QF5 Qfq.
Import QUf.

Import Qef QJa QKP.
Import QmO.
Import QNM QN1.
Import QKX QN7 QKQ Qu2 Qwk.
Import Qrb Qks Qsc.
Import QwQ.
Import Ql7 QhB Qnw.
Import QK7 QvY.
Import Q0X.


Import QC0 QG7 QuZ QrR Qeq.
Import QnS.
Import QP6 QRh QuO QiZ Qkd QnF.
Import Q0Q QLV QH0.
Import QJ3.
Import Qacx QakK QOy QSv.
Import QOw Qabt QMr.
Import QJl QzB QLU QKL QxW QAl.
Import QNo Q23 QNO Qia.
Import Qqo QrG.

Import QSk Qtr Qaf4.
Import QagY Qp5 Q5C.
Import Qakd Q5D Qakc QQP QQk QLN.
Import QwC.
Import Qake Qt9 Qwu Q1V.
Import Qalq.

Import Q1p Q2E.
Import Qxq Qahe Qaiv Qs6 Que Q5l QKc QUe QKS Qt6 Qpg QpQ Q4v QY9 Qux QaiZ QFe Qbs.
Import Qm9 QIs QlA Qr8 Qgu QAz QAv Qfm Qvf Qb1 Qra QNQ Qv7 QvH Qs7.
Import QmD.
Import QpE QOk Quz.
Import Q4O QJb Qm6 QqL.
Import Q0k Q6C Qsl Qy0.
Import QsE QN3 QXy QRN QhS QiD Qkp Qqn QcQ Qug.
Import QWp Qtm.
Import Q1J BBCopy.
Import QV7 Qzn QGn QYO QSj QtG QjC.

Import Qnc Qpy QdR Qi5 Q6m QuN Qs5 QwW QhL Qg2 QaH QzQ QpO Qar.
Import QVA Qlo QkH Qh3.
Import Qmi Qpu Qdm Qom QgM Q0F QEg.
Import QOh QWq QMj Q1M.
Import QmQ QC8.
Import Qsz BBPc Q6E Q6Y QI3 QrD QIo QMu QZN QwJ Qer QyZ QIQ Qqx Qnh QGe QsF QSa QMV QWz Q7h.
Import Qai1.
Import QGs QzD.
Import Q1A QRg Qq3 QaiY Qadl QalM QsQ QUw.
Import QKo Qal4 Qfc Qdl QjJ.
Import QHI QBH QA2.

Import QbB Qbi Qai QbJ QjM QS5 Qf3 Qio QeP QHe Qga QTB QbZ.
Import Qh2 Qfd Qcs QcH Qie QTS QcA.
Import Qwo QqZ Qkr Qcz QuQ Qak Qav.
Import QU6 QmM Qh5 QeO.
Import Qqm.
Import QfA Qk0 QIE QFG Qtt Qk9 QUW QXk Qex Qd2 Qns.
Import QOg Qbw QKs Qpo.
Import QOO.
Import QO3 QAf Qfa QAr QTz Qeu.
Import Q3T QiO Qbp Qbc.
Import QGO QlX Qhp.
Import QfB.
Import QOZ.
Import QR1 Qpl QuU Qbx QlJ QcS.
Import Q5d Qcg.
Import Qeb QOF Qb9 Qm2 Qi8 QhI.
Import Qg0 QcU QaX QaS QbI Qam.
Import QuC Q3U.
Import Qb2 Qgh Qagd Qd4 Qbh QqB QAs QfD QAJ QxC.
Import QaI Ql5 Q1K QJj QN5 Qdj QMg QaC.

Import QalP QaiT Qamm QI7 QafM Qak3 QmY Q2d.
Import QZr QDT QVY Qap.
Import Q7w Qad7 Qaa3 Qaa4 QpW.

Import QmE QEY Qcu.

Import QakD QajO Q6D Q1L Q7x QNX Q25 Qby Qih Qcq Qmg QE1 QafO QIO Qagg QNG Qal8 Qal9 Qhf QbD QhV QgD.
Import QalO Q7O.
Import Qnz Qrh.
Import QnI QsO QLM Qp9 Qct Qr5 QNj QacV Qalr QajP.
Import Qama Qakb Qaf9 QcP.
Import Q9t Q0r QZ8 Qc1 QGm QmL Qc5 Qc6 Qak7 QaaT Qi0.
Import Q0t QaeM Qaal Q3p QafP QV1.
Import Qaz Qdp QjA QLx QxZ QaJ.
Import Q1E Qid.
Import QMe Q1G QZ7.
Import QeM QgO QdL QeX QqF QLG Qcm QrP.
Import Qhk Qlh.
Import QJh Q0D QeR.
Import QlY QuT.
Import Qr7 QMo QKJ QB3 QQf Qlp QaE QiL Qas QaD.
Import QKj Q4d Q3n QHw Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0.
Import Qci QaL Q4x Qc8.
Import QYz Q1F Ql8 QjD QaM QYy Qut.
Import QhJ QhQ.
Import Qco ProtectedGlobal.
Import QeH Qff.
Import QiA QiG Qeg.
Import Qel Qa6.
Import Qee Qjn.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH QaW Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 Qne QlQ QiK QoM QoL QeT Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qc7 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 Qnn Qbo Qdy QoD.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import QDw QgU QrH Qmz Qaa QjH Qur QaZ Qpj Qec QGy QBT QsR Qaj.
Import Q0C Qoz Qah.
Import Qeo QaU QcX Qa4 QBs QIw.
Import Qdw Qhg QaQ Qbk Qad Qae QaY.
Import QbS Q3v QZK QSB QJP Qb5 QbK Qgc QkI QkS QdM QGY QX9 Q2r QIV Qqk Qab Qan Qbt QbC QqG Qbg.

Import QI0 Q3y Q4P Q0q QZ0 Qvx.
Import Q3z Q0E.
Import Q2c QGY QlY.
Import QLG.

Import Q4Q QKL QJP.


Import QNo QAl Qwu QgD.
Import Qmc.
Import QLU.
Import Qyp Qju QhN QgR Qcf QaP QBk.

Import QiH.
Import Qco QeH Qjn.
Import Qff Qiu.
Import Qea.
Import Qiv Qir QiU QdP Qht.
Import Qp1 Qmy QpZ RunInvCont.
Import QmG Qp8 Qig.
Import Qpn.




Import Qx4 Qvh QbB QyF QcK Qcd Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8.
Import QaO QpL Qbc Qpq QcH.
Import Qg9 Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qnl QfH QcN QeD Qxm.
Import QwT Qbm QgN Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qdk QhS Qoe QlI QlU.
Import QkE Qca QnJ Qfc QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QqQ.
Import Quv Qv3 QxS Qzs QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QyU QAg QyV Qh5 QuL QAC QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 QbN Qaz Qh4 Qey Qkz QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qhn.
Import QvZ QrG QwN QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QcA QeA Qfb Qa5 QcG.
Import Qbw Qdi QdO QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qf0 Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import Qe4 Qfk Qic QfF QjK QcJ QqI QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QCT QDf QCU QDq.
Import QkX QDA QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky Qe2 QdQ Qk6 Qma Qmx.
Import QdV Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs QtL.
Import Qio Qsu QsD QgY Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QB8 QlS QBY QCr QDm QhW QCX QDy.
Import Qcn QgT QeW Qcy Qcz QkT Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz QCu QB1 Qmo QDs.
Import QkZ Qsx QuK.
Import QDR.
Import QCY QCn QBw QBd QAI QzN QAX QoH QlB.
Import QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QhR QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import QkU QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi.
Import Qun QwL QwY QwZ Qw4 QwF Qww QDY.

Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN QDB.
Import QyE QzF QDt.
Import QEk Qsm QBy Qlw.
Import QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qut QEd QEo QCZ QED Qyt QEL QEp.
Import QoB.
Import QcF QlF Qoa QjT QcV Qi6 QdA Qdt.
Import QmA.

Import Quy Qhl QcS QlH.

Import QbT QlM Qap.
Import QnR.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 Qbi QB2 Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qpt Qoy Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qlu Qas Qg0.
Import QF8 QBx QFB QAj QcM QCA QCt QCQ Qhw QBg Qrt.
Import QxU.
Import Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb QuV QFC QqW QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG.
Import QHj Qi4 Qlz Qia.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QI6 QkA QGc QiL.
Import Qr7 QMo QZY QKR QKJ Qbt.
Import QdM QeR Qel QJh.
Import Qbk.
Import Qgc QBf Qwz QiG.
Import QXP.
Import QiA Qg1 QdZ QB3.
Import Qeg.
Import Qb5 QbO Qdd QhJ QhQ.


Import Qfo Qi9 QaW QaI.
Import QgH Q2N Qo5 Qjp QHz QpI.
Import Q0L QgE QE2 Q6Q QpE.
Import Q5s Qcu Qci.
Import QxW.
Import Q3A.
Import QOy Q6y Q5N QpA.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 QcO Qo7 PlacedSites Qna HandlerFam3 Qnp QoV QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qay Qat Qbq Qpe Qmb Qlk Qol QhH QeK QhF Qbl Qo1 QoZ Qgf Qon QnP QgV Qe5 Qn1 Qo3 Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qdy QoD QkS Qtu QtB Qcj QlW Qlh Qhk QsJ QvU QmX QiS.
Import Qrk Qyx Qo8 QvK Qw6 Qyd LinDom LinRel Qxx Qes QtN QyG.
Import Q6k QuE.
Import QJl QKj Qrh QmE Qa7 Q7N QdR Qc7 ProtectedGlobal.
Import QaG.
Import QR8 QDP Qcq.
Import Q7u Q87 Q8q Q8r.
Import Q7t Q8I Q8s QH6 QzB.
Import Q6B Q8J QAJ QnI.
Import QbP Q44 Q45 Qnz Qt6 QKS.
Import Q88 QH0 Q6j QyB.
Import QD3 Qef QgM QDE Qoz QrH QpN QaH.
Import Qku.
Import QbY QaV Qcl QbJ.
Import QtP.
Import Qax QKG QeV.
Import QLh Qgh Qvk.

Import QAs QdL QeX Qdj.

Import QeP Qdg Qoh Qav.



Import Q2h Qbg QbC QI7.
Import QDT Qad QYb QZj Q86 Q5M Q9J.
Import QTq Q9K QaY.
Import Q8t Q8K QUY.
Import QXd QxG Qab QaT QcZ QbH Qak QGb QG6 Qah Qcm QqB.
Import QLf QxL Q67.
Import Qtc.
Import QU.
Import QpT.

Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW Qao.
Import QrW Qhb Qag.
Import QzA QG5 QbM.

Import Ql8 Qbo QbK Qno.
Import QxJ.
Import Qkd QLg Qw0.
Import Qaaw Qa4 QrR QbS.
Import Qau QeN Qac QaB QbQ Qee QgU QmZ QiR Qec Qmq Qux QcY QaF QaN.
Import Qmz.
Import QGy QaZ Qa0 Qqb QG8 Qur Qpj QjH QDw.
Import QT QRr Qjj.
Import Qnb.
Import Qqr QjC QxC.
Import Qaf Qaac QsO.
Import QaaQ QJj QSk QQ Qbs QaM Qaj QaC Qnj Qt9 QjD.
Import Qc8 QuM QcX QVz Qrm Qod Qa1.
Import Q4i QwM Qd7 Q3N QbE QuZ QV0 Qeq QdF Qi2 QK7.
Import QC0 QVm.
Import QaeI Qid QMg.
Import Q2E QalQ QamA.
Import Qbz.
Import QiZ QZ QcQ Qsc QjJ QhV Qks.
Import Qaml QBn QqJ Qc6 QGL.
Import Qamx QmL Qaq Qae Qdm Qnw Qct.
Import QnG Qgu QY QhB Qfm Qbf QbF Qdl QaK Qb1 QbA QaR QJ QbD.
Import Qal3 QOb.
Import Q1p Q0c QGs Q0v.
Import Qj2 QxH QJ4 QTc Qai Qjg Qjy QhA Qaa QN QSy QAW QM3 QtQ QG Qqx Qm7.

Import QMD Qah Qca Qd7 Qc8 QeV Qfc Qcm Qor Qsp Qpr QwE QKM Qmn QAy QK6 QbS Qa4 QcP Qxd Qd2 QqG Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC Qcn Qua QeB QgD Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI QO8 QUl QtQ Q2D QYJ QIQ Qqx QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QT QGe QSZ.

Import QTD.

Import QU.
Import Qas.
Import QG QN QaR QJ.
Import Qbf.
Import QbO.
Import QbF.
Import Qx6 Qcq Qay Qdv Qeq Qaa.
Import QFo QEO Qmi QtC Qef QaK Qdm Qqd QfD QY QaT QZ Qac Qab.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 QdF Qfm QaF QaN QbA QcY Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM Qak Qav QQ Qai Qgu.
Import Qy1 QC8 QBn QqJ Qs3.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 QzD Q4R Q4S.
Import Qs7.
Import QM3 QW5.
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
Import Qyz QkP QkD QxH QzC Qn5 QAz QAv QahC QJ4 QKv QgO Qvf Qdg Qoq Qoc QtY QAA Qly QAW QtQ QCi QvH Qzo Qpc QyZ Qqx Q1X QM0 QoR.
Import Qag2 QKh Qyk.
Import QIm.



Import Qak6 Qalt QalE QafE.
Import QHR.


Import Qs7 QZe QW5 QNd QuI.
Import QGs Q6n Qail Qai4 Qakh Qamn Q8y Qaki Qak9 QzD.
Import Qakg Q0v QamR Q1O Q39.

Import Qahm Qcq QFm QNQ.
Import Qim.
Import Qaw Qj2 QmQ QsA Qc5 QjH Qd5 Qpj QaT Qbf QbF QAR QbA QdF Qer Qjg Qjy QhA QSd QWY QBa QoC QNY QJJ QW3 QYT Qrz QeB QaQ Qdp.
Import QSp Qnh QOu.
Import QLs.
Import QLZ.
Import QMX QnG Q6W Q1y Qul QIC QOt Qmi Q8w QYS QmD Qi2 QjJ Qgu Qi0 QaN QtK Ql7 QcQ QbD Qsz QaF Qfm.
Import Q56 QTQ Q3a.
Import QQd.
Import Q4C Qhu QYK QtJ QLb Qaii QRP QYp QGF QrJ QdJ QGf QHy Qbn QgU Qahn Qdl.
Import Q8R QQD QZF Qhf QuZ QcX Qqb Qmz.
Import Q4T.
Import Qr1 QMO Qv8 QpP QMf.
Import BBCopy.
Import Qm9.
Import QNp.
Import QHQ QYo QMl Qy1 QqJ Qs3 Qb1.
Import QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh.
Import QOb Q0G Qeq.
Import Qra.
Import QCj Q5E Q4D.
Import Q57.
Import QWh QVa QUQ QU0.
Import QBm Qaul QZy Q1h Qqi Qqa Qqt Qdw QjX QIK Qaak QfZ QabR.


Import QNz.
Import QHW.
Import QasY Qasg Qarl Q9a QabC QFy QnM Qru Qcb Qash QXv Qn0 Qoo QTJ Qaz Qaca Q7z QMU Qkm.
Import Q37 Q5i Qagp.
Import QZL QDv Qai2 Qm7 Qajh QhZ QIb.
Import QvC QalR QamB.
Import QTo Qdx.
Import Qaa8 Q1z QasB QPv.

Import Qayp QqP Q1o QaBG.
Import QaLH.

Import QI8 QRi Qamo Q0w Q1P.
Import Qaz3 Qaw9 Qawp.
Import QpV.
Import QbB QbZ Qh2 QyC Qh8 QVR QPC QdL QVI QwB QvQ QGi QqA QUX QVS QNl QVT QIz QfI QR5 QVZ Qdj QuJ QeS Qb8 Qrj Qnm QMS QbI Qhn Qdu QD1 QoA Qj3 QTj Qlq QPB QTr Qhy Qb7 Qe4 Qfk QSu QTI QTs Qrx QFI QVJ Qql Qag QOr QHa QVk QR6 QiB Qxw QPR QRc Qfs QeF QfY QfM QaL Qdz Qcd Qd8 Qem Qch QcN Qbi Qda QcK Qck ProtectedGlobal Qe7 Qbm QbJ QeD Qaj QbH QeA Qfb QcI QdY Qbq Qa0 Qa5 Qan QbR QcG QdH Qdn QcH Qcs QdO Qb9 QdB Qat QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qay Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 Qgy Qf9 Qfw QgJ Qb0 QgA Qgm QgG QfV QgI QgL QgB QeI Qgx QeG Qev Qd3 QdE Qe3 QcU QeE QgC Qiq Qe6 QcC Qc2 Qic Qi1 Qa9 Qfy QiJ QkV QV3 QWD QW6 QX2 QA7 Ql2 QKp QJ7 Qlg Qzz Qtj QpB Qil Qby Qfq QXU QaB Qce QaM QbP QaC QfS QeY QcD QaI Qbs Qjd Qf3 Qga QfH QjF Qj7 Qj8 QhE Qe9 Qcg QcF QcV QjG Qg9 Qie Qft QhO Qg5 QeQ Qj9 Qg4 QdT QjO Qkg Qeb Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP Qg7 Qln QmP QkQ Qj4 Qva Qjb Qt3 Qo9 Qri QYa Qhw.

Import Qbv.
Import Qa1.
Import QaV.
Import Qak.
Import Qav.
Import QaA.


Import QfB.

Import Qcc.

Import QfE.
Import QBZ.



Import QLE.
Import QUh.
Import QcM.
Import QVo.
Import QVc.
Import Qn2.
Import QPc.
Import QWc.
Import QR2.
Import QH5 QWd.
Import Qpz QVK.
Import QUI.
Import QMB.

Import QWy.

Import QRE QRt QVy QG9.
Import QWW QWx Qhc QXg.
Import QSJ Qd1 QtE Qao Qcj Qab QaO QaY QdX Qdr Qcw Qng Qac QLz Qbx QcA Qbc QcR.
Import Qka QfO Qbe QaG.
Import QrQ QT Qah QU QbX Qap QQ Qaf QJ QN Qdi QiX Qau.
Import Qyg Qar Qam Qcr QbN QaS Qa3 Qa2 QaD Qfx QaE Qb4 QY QZ QbG Qas QG Qaa.
Import Qc9 Qdo QhU QTa QmF Qad Qai QaJ QoP Qbw.
Import QcJ QGq Qax Qbb Qbj QmB QbU Qbd QhX Qae QkW Qs1 Qsb QaP Qcv Qw7 QrY QXh QXq QjK Qbr.
Import QWu.
Import QdK QoF QKl.
Import QT7 QWE Qd4 Qh6 Qbh.
Import QcO QS3 QqE QbV Qii QjV Qj1 Qde Qd9 QgF Qdq QbL Qgo QXe Qfl QLd QL1 QW7 QQ6.
Import Qgn QJU QLe QBB QUR QYW QZl QZE.
Import QCN QqT QZP Qpi QhT QrE Qew Qcx Qk1 QiI Qds QaX QpC Qhh.
Import QSr.
Import QayR Qmf QoX QHl QlR Qd0 QVd QaR QaK.

Import QrL Q9N.
Import Qab9.
Import QlO QQV QNg QJF Quh QdN QHt Qc4 QFj QIj Qni QIM QcB Qb3 QpU QlE QdC QPE.
Import QsV Qarr Qao3 QCB Qfe QKq QamC Q0V QOL QamS QsH QahL.

Import QSr Qaxb Qauw QaE Qb4.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaO Qao QcR Qb3 QpU QlE QcB QbX QtE QEN Qms QY Qad Qae QdX Qax.
Import QsV QhZ Qaqn Qaxa QG3.


Import QiX QEN QtE QrQ QIj.
Import QYe Qah8.
Import Qdz Qd8 Qem Qch QcN Qda.
Import Qbb Qe7 QbJ QeD Qa1.
Import QbH Qfb QcI QdY Qbq Qa5.
Import Qdn QcH Qcs.
Import Qat Qaj QdU Qdc.
Import QcL QeL QdW Qbm Qez Qfg Qfj Qbc Qcp Qag.
Import Qfr Qa0 Q00.
Import Qfw QdX.
Import Qc4.
Import QcR Q5T QLz QcB.
Import Qazu QaoG QaDH QlE.

Import Qao0.
Import QaL8.

Import QaPd.

Import QaPe.
Import Qaj0.
Import QaMH QaIy Qgm Qacf Qba.
Import QaOn QaOm.

Import Qaoj.
Import Qcu QaB QXL QaFW.
Import Qms QG3 QaJA QaKM QaG8.
Import QaFB Qaoq.
Import QaLn QaH6.
Import QqV QaPf QSr.


Import QeA QfZ Qbr QaV.

Import Qjm Qb2 QY.
Import Qbh Qh6 Qd4 QaX.

Import QaOh.
Import QbN.
Import QdM.
Import Qds Qaz QiB QaG.
Import QU QaY QcA Qau QbG Qak.
Import QMS.
Import QPc Qd1 Qyg Qh2.
Import QSJ Qbs0.
Import Qbs1.
Import Qe6 QgY Qot Qbi.
Import QbK Qbo.
Import QcC.
Import Qcv Qm8 Ql0 QnN.
Import Qan Qjh Qjs Qax.
Import Qaa QrF QGH QhO QuY Qn8.
Import QmT Qij QcG.
Import QAK Qao QbT Qju Qck.
Import QdH.
Import Qfh Qdb QlB.
Import Qcd QcK QhN Qfp.
Import QaO4 Qazw Qyw QzC Qcf Qf2 QgR QbR QbkF Qbno QauI.
Import Qcw Qby QhT Qde Qdq QjS QpC Qb4 QI9 QEw QkJ QJ QaO Qac QdB QaI QQ QG QN QT Qaf Qab Qae QcO Qbv Qdr QaP QoP Qi1 QG1.
Import Qa2 Qa3 Qbw QaJ QaH QiJ Qgn.
Import QaI6 QaKl QaBi Qals Qaa8 QKN Qab9.
Import Q5i.
Import QbX.
Import Qk1 Qhh Qar Qad QaME QbhI QbjE.
Import QaH5 QcM Qey Qatb QaA QJH Qaak Qlf QaE QKq Qaor QamS QOL QaDo Qhu QCB QbBS QbBT.
Import QaMe Qbhw.
Import Qahs QbdQ QbfH QaPv QbfI QbjD.
Import QhZ Qbhu QsV Qaqn Qb0 QdN Qh8 QbZ QbB Qam QZ Qap QcJ Qcc QjK ProtectedGlobal QZU QhX Qhc.
Import Qarr Qao3 QaDf Qaih QaH4.
Import Qa7 QahL QrL Q0V QpU.
Import QUu QSz QCN QsH QlO Qxn QPE Qkm Qbmk QavG.
Import Qbyb.
Import Qay Qdv Qai Qiz Qav QgO QaL QtU QJY QaKy QbcT QdL Qbnn Qba8 QbcS Qbv5 Qoq QaBs QaAd QqI QaaY QaD.
Import Qa8N Qa8O Qa07 QbhJ QbuH QbjF QbdR.
Import Qah Qa4T QaYq QaqH Qbaw Qbyi.


Import QbhM QbFM QbKj Qaxy QOY QbO7.
Import Qalb QafS Qbzt Qyw Qar QaH Qwr QatS Qjm QaP QGq QavO QbHb QbDd Qgn QaAd Qakr QbpM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QajA QajV Qaxy QbjM.
Import QaF QaN QJ QgH QaJ Qalb Qeh Qjm Qa2 QaD Qar QaH QIp QaE Qg4 Qat QY.
Import QapT Qav2 QaqH Qa7F QbfM.
Import QbX Qaxd QbjG QbV QSh Qad Qav Qa3.


Import Qa7 QJ Qax QQ Qaa QaKy Qa4T QavG QtU QbhM.
Open Scope N_scope.
Import Qbo2.
Import Qaz5 QD9 QaUi QaZP QbKr QbUL QbB7.
Import QbUM Qa7E QbFZ Qb05 Qb2 Qdt QKx Qaxy Qalb QbUV.
Import QbF0 Qbyq QbUW Qlz QPA Qh9 QfT Qba Qcg QAY.

Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation work_at:=(Qfz.work_at).
Local Abbreviation checkbody:=(function_body guestFn_validate_block_access_list_gas_limit).
Local Abbreviation block:=(function_body guestFn_execute_block).
Local Abbreviation check_name:=(strlit "validate_block_access_list_gas_limit").
 
Lemma root_domain (t:word 64):ordinaryDomain(t+n2w 48)%w ->ordinaryDomain(t+n2w 64)%w ->ordinaryDomain(t+n2w 56)%w.
Proof.
intros A B;assert(Top:w2n(t+n2w 64)%w+8<=33806089704)by exact(proj2(Qkv.ordinary_cell _ B));unfold ordinaryDomain in *;apply pan_globalsProof.in_addresses in A as(i & E & Li);apply pan_globalsProof.in_addresses.
change(i<3888119741)in Li;change((t+n2w 48)%w=(n2w sourceBase+n2w i*n2w 8)%w)in E.
assert(Up:forall d,(t+n2w(48+d))%w=(n2w(sourceBase+i*8+d):word 64)).
{ intro d;rewrite <-word_add_n2w,WORD_ADD_ASSOC,E,word_mul_n2w,!word_add_n2w;reflexivity. }
pose proof(Up 16)as U;change(48+16)with 64 in U;rewrite U,w2n_n2w in Top;change(dimword 64)with 18446744073709551616 in Top;change sourceBase with 2701131776 in Top.
rewrite N.mod_small in Top by lia.
exists(i+1);split;[|change(i+1<3888119741);lia].
change((t+n2w 56)%w=(n2w sourceBase+n2w(i+1)*n2w 8)%w);pose proof(Up 8)as V;change(48+8)with 56 in V;rewrite V,word_mul_n2w,word_add_n2w;f_equal;lia.
Qed.
 
Lemma row_quick {F}(s0:state 64 F)h r w:mapped s0 ->wm w=memory s0 ->truncate_row s0 h r ->table_bytes r=32 ->quick_table w(Qar.table_address r).
Proof.
intros M0 Wm(Ready & Links)B G s M(Ws & _).
assert(Mem:memory s=memory s0)by exact(eq_trans Ws Wm).
assert(Dom:memaddrs s=memaddrs s0)by(rewrite(proj2 M),(proj2 M0);reflexivity).
assert(Slot:forall t off a,leaf_table_slot s0 t off a ->leaf_table_slot s t off a)by(intros t off a(D & C);unfold leaf_table_slot,gas_cell in *;rewrite Dom,Mem;exact(conj D C)).
destruct Links as[Empty|(pos & next & live & tag & slots & root & _ & Row)].
- destruct Ready as(_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _)).
pose proof Lay as(_ & _ & _ & _ & _ & S0 & _ & _ & S40 & _ & S48);rewrite B in S0.
exists(array_nodes(table_arrays_at r)),(n2w 0),(fun _=>False),(fun _=>n2w 0).
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[|intro Bad;contradiction(Bad eq_refl)]]].
apply Slot;split;[|exact Empty].
pose proof(proj1 S48)as D48;pose proof(proj1(Head 64 next ltac:(auto)))as D64;rewrite(proj2 M0)in *;exact(root_domain _ D48 D64).
- pose proof Row as(Lay & _ & _ & _ & _ & _ & (Index & _) & _).
destruct Index as(_ & _ & S0 & _ & S40 & _ & S56 & (Tree & Top & _) & _);rewrite B in S0,Tree.
exists(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[exact(Slot _ _ _ S56)|]]].
intros _;split;[|exact Top].
unfold ordered_nodes,valid_field,node_link in *;rewrite Mem,Dom;exact Tree.
Qed.
Definition quick_check_price:N:=Eval vm_compute in quick_check_cap account_rows key_rows.
Lemma quick_check_is:quick_check_cap account_rows key_rows=quick_check_price /\dead_cost checkbody<=quick_check_price /\account_rows<=rows_cap /\key_rows<=rows_cap.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma check_quick_work {F}(s:state 64 F):mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\table_count s tab(layout_capacity 24) /\exists h,named_records s h tab) ->
work_at s checkbody quick_check_price.
Proof.
intros M(tab & Name & (pos & Slot & Le) & h & ns & ord & pos' & (_ & Cp) & (_ & Cn) & (_ & Co) & Each);rewrite account_rows_checked in Le.
destruct(values_exist F s [strlit "block_gas_limit"])as(vs & L & En).
destruct vs as[|g [|? ?]];try discriminate L.
refine(goes_work F quick_check_table 100 checkbody s _ quick_check_price (quick_check_table_ok F) M En _);intros w (Wm & Wg);destruct Slot as(_ & Slot).
destruct quick_check_is as(Val & _ & Cap & CapK).
assert(At:forall a x,memory s a=panSem.Word x ->word_at w a=x)by(intros a x Eq;unfold word_at;rewrite <-Wm,Eq;reflexivity).
refine(quick_check_goes account_rows key_rows g w _ Cap CapK _ _ _).
- intros t G;right;rewrite <-Wg,Name in G;injection G as <-;rewrite(At _ _ Slot);exact Le.
- intros t G o Lt D0 D8;rewrite <-Wg,Name in G;injection G as <-;rewrite(At _ _ Cp)in Lt.
destruct(Each o Lt)as(i & v & Oi & Vi & Alt).
assert(Nv:named_value w tab o=v).
{ unfold named_value;rewrite(At _ _ Cn),(At _ _ Co);change(ord+o*n2w 8)%w with(order_slot ord o);rewrite(At _ _ Oi);exact(At _ _ Vi). }
rewrite Nv in *;destruct Alt as[Low|(r & q & C0 & C8 & Rr & Br & Rq & Bq)].
+ exfalso;apply QKx.cell_in in D0;rewrite(proj1 WORD_ADD_0)in D0;unfold QKx.domain_low in D0;lia.
+ split;[rewrite(At _ _ C0);exact(row_quick s h r w M (eq_sym Wm) Rr Br)|right].
destruct(key_table_rows s h q M Rq Bq)as(cn & (_ & Cc) & Lc);rewrite(At _ _ C8),(At _ _ Cc);exact Lc.
- intros k K;rewrite <-Val;exact K.
Qed.
Theorem access_check_quick:phase_ok AccessCheck quick_check_price.
Proof.
destruct quick_check_is as(Val & Dead & _).
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts(covered_both _ _ covered_archives covered_histories)))).
intros input ctxt s0 k (D & (_ & Sites & _) & Arch & Meter & Runs & _) en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite source_work_unfold in Work;exact(N.le_trans _ _ _ (dead_work _ _ en j Z Work)Dead). }
destruct(reached_check_caller start en(proj1 M)At)as(e & site & caller & args & ls & rt & Block & Path0 & Here & Enter & En);subst en.
change(clock caller-1<>0)in Live.
destruct check_shapes as(_ & _ & _ & Mark).
destruct(first_mark_run list_mark check_name block list_site e caller site args Mark Path0 Here)as(y & PathY & Ly).
pose proof(reached_trans _ _ _ _ _ _ Block(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ PathY)))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Ly))as Ty.
destruct(check_after_records y caller site args Ly Here)as(ll & lt & body & v & z & Eq0 & Run & Gl & Mem & Dom & Bem).
pose proof(QaqH.named_body y _ [] body ll lt listbody My Eq0 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ry list_call_here Eq0)as Rl.
destruct(list_names _ _ _ Run)as(bs & Gb);change(FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs))in Gb.
pose proof(QbKe.access_list_from_history input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch y [] ll lt bs Rl Eq0 ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+journal_bytes):word 64).
assert(Lw:w2n low=w2n lg+journal_bytes)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists y [] ll lt bs bo arr lg low Rl Eq0 ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
destruct(exit_records start y z v ll bs bo arr pl rows n cell low M(declaration_base _ _ _ D)Rl My Cat Ready Run)as(dir & Name & (pos & (Sd & Sc) & Le) & h & Rec).
refine(check_quick_work _ Me _ r t j E Good Work).
exists dir;split;[change(FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord dir));rewrite Gl;exact Name|].
split;[|exists h;apply(named_same caller);[reflexivity|reflexivity|reflexivity|exact(named_same z caller h dir Mem Dom Bem Rec)]].
exists pos;split;[|exact Le];split;[change(memaddrs caller(dir+n2w 24)%w);rewrite Dom;exact Sd|].
unfold gas_cell in *;change(memory caller(dir+n2w 24)%w=panSem.Word pos);rewrite Mem;exact Sc.
Qed.
End QbKz.

Module QbCf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QN QJ Qax Qbc.
Definition keys_mark (p:prog 64):=match p with Dec x _ _ (Dec y _ _ (DecCall z _ _ _ _))=>bool_decide(x=strlit "stride" /\ y=strlit "n" /\ z=strlit "out")|_=>false end.
Definition keys_allow (f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit ["alloc";"bal_sort_gt";"bit_length64";"bswap64";"heap_mark";"heap_release";"htab_find_leaf";"htab_get";"htab_has";"memcpy";"memeq";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"sort_elems";"trap_with";"u256_bit_length";"u256_byte_length";"u256_from_be";"u256_limb";"u256_to_be_min"]).
Lemma keys_closed:List.forallb (excluded_entry keys_mark keys_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_mark (p:prog 64):=match p with Dec x _ _ (DecCall y _ f _ (Seq _ (DecCall z _ _ _ _)))=>bool_decide(x=strlit "p" /\ y=strlit "w" /\ f=strlit "rlp_encode_bytes" /\ z=strlit "mark")|_=>false end.
Definition account_allow (f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit ["add_storage_read";"add_touched_account";"alloc";"bal_ensure_account";"bal_sort_gt";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_keys";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"lst_new";"memcpy";"memeq";"rlp_be_len";"rlp_encode_list_header";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"sort_elems";"trap_with"]).
Lemma account_closed:List.forallb (excluded_entry account_mark account_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbCf.

Module Qbd0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QJ QtR.
 
Section Scoped.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition spec_ok (f:mlstring) (Sp:spec):Prop:=forall ps body sh,FLOOKUP guest_table f=Some (ps,(body,sh)) ->
forall (s:state 64 F) w vs kx kr,reached root start body s ->mapped s ->world_is s w ->locals s=FEMPTY |++ ZIP (map fst ps,vs) ->
List.map snd ps=List.map (shape_of (a:=64)) vs ->Sp vs w kx kr ->
forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps body s=Some k ->
match r with Some (panSem.Return v)=>exists w',world_is t w' /\kr v w' k|_=>kx k end.
Definition specs_ok (T:specs):=forall f Sp,spec_of f T=Some Sp ->spec_ok f Sp.
Lemma specs_nil:specs_ok [].
Proof. intros f Sp H;discriminate H. Qed.
Lemma specs_cons f Sp T:spec_ok f Sp ->specs_ok T ->specs_ok ((f,Sp)::T).
Proof. intros A B g R;cbn [spec_of];destruct(name_eqb_spec g f) as [->|];[intros [= <-];exact A|apply B]. Qed.
Lemma call_paid T f args (s:state 64 F) e0 w kx kr vs body ls sh k r t:specs_ok T ->reached root start body (set_locals ls (dec_clock s)) ->mapped s ->env_is s e0 ->world_is s w ->
evs e0 w args (fun vs=>call_vc T f vs w kx kr) ->extra.OPT_MMAP (eval s) args=Some vs ->lookup_code guest_table f vs=Some (body,(ls,sh)) ->
evaluate(body,set_locals ls (dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work statement_steps body (set_locals ls (dec_clock s))=Some k ->
match r with Some (panSem.Return v)=>exists w',world_is t w' /\kr v w' k|_=>kx k end.
Proof.
intros Ts At M E W H V L Run Nt K;pose proof(evs_sound s e0 w args _ vs M E W H V) as C;unfold call_vc in C.
destruct(spec_of f T) as [Sp|] eqn:Q;[|destruct C].
unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b ret]]|] eqn:D;[|discriminate L].
destruct(andb _ _) eqn:Ok;[|discriminate L];injection L as <- <- <-.
apply Bool.andb_true_iff in Ok as [_ Sh];apply bool_decide_spec in Sh.
refine(Ts f Sp Q ps b ret D (set_locals _ (dec_clock s)) w vs kx kr At M W eq_refl _ C r t k Run Nt K).
clear -Sh;revert vs Sh;induction ps as [|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn [map];f_equal;[assumption|apply IH;assumption]].
Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac here W:=pay W;rewrite ?N.add_0_r.
Ltac bad E W Hx:=injection E as <- <-;here W;exact Hx.
Ltac use_ev V H H1:=match type of V with eval ?s ?e=Some ?v=>match goal with M:mapped s,E0:env_is s ?l,W0:world_is s ?w |- _=>
pose proof(ev_sound s l w M E0 W0 e _ v H V) as H1;cbn beta in H1 end end.
Definition rest_ok (R:rest):=forall p (s:state 64 F) e0 w a kx kb kn kr,reached root start p s ->mapped s ->env_is s e0 ->world_is s w ->
R p e0 w a kx kb kn kr ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
outcome r t (a+k) kx kb kn kr.
Theorem vc_sound T R:specs_ok T ->rest_ok R ->rest_ok (vc T R).
Proof.
intros Ts Rs;unfold rest_ok;fix IH 1;intros p s e0 w a kx kb kn kr At M E0 W0 H r t k E Nt W.
destruct p as [|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];
cbn [vc] in H;cbv zeta in H;unfold after in H;try rewrite <-!pcost_eq in H;try solve[destruct H].
8:exact(Rs _ _ _ _ _ _ _ _ _ At M E0 W0 H r t k E Nt W).
all:rewrite source_work_unfold in W;rewrite evaluate_eqn in E;cbn [work_layer] in W;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;here W;exists e0,w;auto.
- destruct H as [Hx H];destruct(eval s e) as [v|] eqn:V;[|bad E W Hx].
destruct(bool_decide _) eqn:Sh;[|bad E W Hx].
rewrite <-source_work_unfold in W.
change (set_locals (locals s |+ (x,v)) s) with (set_var x v s) in W,E.
destruct(source_work_total statement_steps p (set_var x v s)) as [j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s)) as [o u] eqn:B;injection E as <- <-.
use_ev V H H1.
apply left_scope;eapply outcome_eq;[exact(IH p (set_var x v s) ((x,v)::e0) w _ _ _ _ _ (reached_child _ _ _ _ _ _ At (dec_run x sh e p s v V ltac:(apply bool_decide_spec in Sh;congruence))) M (env_cons s e0 x v E0) W0 H1 o u j B Nt J)|lia].
- destruct vk;destruct H as [Hx H];destruct(eval s e) as [v|] eqn:V;
try(bad E W Hx);use_ev V H H1;
(destruct(is_valid_value _ _ _ _);[|bad E W Hx]);
injection E as <- <-;here W;cbn [outcome set_kvar].
+ exists (upd x v e0),w;split;[apply env_upd;exact E0|split;[exact W0|exact H1]].
+ exists e0,(with_global w x v);split;[exact E0|split;[|exact H1]].
split;[exact(proj1 W0)|intro y;cbn [set_global set_globals globals with_global wg];rewrite FLOOKUP_UPDATE].
destruct(name_eqb_spec x y),(decide(x=y));try congruence;apply(proj2 W0).
- destruct H as [Hx H].
destruct(eval s d) as [dv|] eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as [[c]|vs|nm fs];try(bad E W Hx);cbn [word_of] in H1.
destruct(eval s e) as [v|] eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct(mem_stores _ _ _ _) as [m|] eqn:St;[|bad E W Hx].
injection E as <- <-;here W;cbn [outcome].
destruct v as [[u]|vs|nm fs];[|exists e0,(with_memory w m);split;[exact E0|split;[exact(world_with_memory s w m W0)|exact(H2 m)]]..].
cbn [flatten mem_stores] in St;unfold mem_store in St;rewrite (proj2 M) in St;destruct(classical_dec _) as [Dm|];[|discriminate St].
injection St as <-;exists e0,(stored w c u);split;[exact E0|split;[|exact(H2 Dm)]].
split;[|exact(proj2 W0)];cbn [set_memory memory stored wm].
apply functional_extensionality;intro y;rewrite <-(proj1 W0);unfold combin.UPDATE;destruct(decide _);reflexivity.
- destruct H as [Hx H].
destruct(eval s d) as [dv|] eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as [[c]|vs|nm fs];try(bad E W Hx);cbn [word_of] in H1.
destruct(eval s e) as [v|] eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct v as [[u]|vs|nm fs];try(bad E W Hx).
destruct(mem_store_byte _ _ _ _ _) as [m|] eqn:St;[|bad E W Hx].
assert(B:byte_in c) by(unfold mem_store_byte in St;rewrite (proj2 M) in St;destruct(memory s _);destruct(classical_dec _) as [Dm|];[exact Dm|discriminate St]).
injection E as <- <-;here W;exists e0,(with_memory w m);split;[exact E0|split;[exact(world_with_memory s w m W0)|exact(H2 B m)]].
-
destruct(evaluate(p,s)) as [o u] eqn:A;destruct(source_work_total statement_steps p s) as [j J].
assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
pose proof(IH p s e0 w _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) M E0 W0 H o u j A No J) as Out.
destruct o as [o|].
+ cbn beta iota in W;rewrite <-?source_work_unfold,J in W;injection E as <- <-;pay W;refine(outcome_eq _ _ _ _ _ _ _ _ (_:outcome _ _ (a+statement_steps (Seq p q)+j) _ _ _ _) _);[destruct o;exact Out|lia].
+ cbn beta iota in W;rewrite <-?source_work_unfold,J in W;destruct(source_work_total statement_steps q u) as [h Hh];rewrite Hh in W;pay W.
destruct Out as (l' & w' & E' & W' & H').
eapply outcome_eq;[exact(IH q u l' w' _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)) (mapped_preserved _ _ _ _ A M) E' W' H' r t h E Nt Hh)|lia].
- destruct H as [Hx H];destruct(eval s e) as [v|] eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as [[c]|vs|nm fs];try(bad E W Hx);cbn [word_of] in H1;destruct H1 as [Go Stop].
destruct(bool_decide(c=n2w 0)) eqn:Z;cbn [negb] in E,W;rewrite <-source_work_unfold in W.
+ pose proof (reached_child _ _ _ _ _ _ At (branch_run e p q s c V)) as Tq;rewrite Z in Tq;apply bool_decide_spec in Z;destruct(source_work_total statement_steps q s) as [j J];rewrite J in W;pay W.
eapply outcome_eq;[exact(IH q s e0 w _ _ _ _ _ Tq M E0 W0 (Stop Z) r t j E Nt J)|lia].
+ assert(NZ:c<>n2w 0) by(intro e';apply(proj2(bool_decide_spec _)) in e';congruence).
pose proof (reached_child _ _ _ _ _ _ At (branch_run e p q s c V)) as Tp;rewrite Z in Tp;destruct(source_work_total statement_steps p s) as [j J];rewrite J in W;pay W.
eapply outcome_eq;[exact(IH p s e0 w _ _ _ _ _ Tp M E0 W0 (Go NZ) r t j E Nt J)|lia].
- injection E as <- <-;here W;exists e0,w;auto.
- unfold call_work in W;destruct kind as [[[[k0 x]|] [h|]]|];try(destruct k0);cbn [vc] in H;cbv zeta in H;unfold after in H;try rewrite <-!pcost_eq in H;try solve[destruct H];destruct H as [Hx H].
all:destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|bad E W Hx].
all:rewrite (proj1 M) in E,W;destruct(lookup_code guest_table f vs) as [[body [ls ret]]|] eqn:L;[|bad E W Hx].
all:destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|].
all:rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls (dec_clock s))) as [o u] eqn:B.
all:assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
all:destruct(source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
all:assert(En:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|rewrite(proj1 M);exact(conj L (proj1(N.eqb_neq _ _) C))]).
all:pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts (reached_child _ _ _ _ _ _ At (called_run _ _ _ _ _ _ _ En)) M E0 W0 H Args L B No J) as Out.
all:destruct o as [o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as <- <-;pay W;eapply outcome_eq;[exact Out|lia]].
all:destruct Out as (w1 & W1 & Hy & Out);destruct(negb _);[injection E as <- <-;pay W;eapply outcome_eq;[exact Hy|lia]|].
+ destruct(is_valid_value _ _ _ _);injection E as <- <-;pay W;(eapply outcome_eq;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists (upd x v e0),w1;split;[apply (env_upd (set_locals (locals s) u));exact E0|split;[exact W1|exact Out]].
+ destruct(is_valid_value _ _ _ _);injection E as <- <-;pay W;(eapply outcome_eq;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists e0,(with_global w1 x v);split;[exact E0|split;[|exact Out]].
split;[exact(proj1 W1)|intro y;cbn [set_kvar set_global set_globals globals with_global wg set_locals];rewrite FLOOKUP_UPDATE].
destruct(name_eqb_spec x y),(decide(x=y));try congruence;apply(proj2 W1).
+ injection E as <- <-;pay W;(eapply outcome_eq;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists e0,w1;split;[exact E0|split;[exact W1|exact Out]].
+ injection E as <- <-;pay W;(eapply outcome_eq;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists w1;split;[exact W1|exact Out].
- destruct H as [Hx H];unfold call_work in W.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|bad E W Hx].
rewrite (proj1 M) in E,W;destruct(lookup_code guest_table f vs) as [[body [ls ret]]|] eqn:L;[|bad E W Hx].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls (dec_clock s))) as [o u] eqn:B.
assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
assert(En:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|rewrite(proj1 M);exact(conj L (proj1(N.eqb_neq _ _) C))]).
pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts (reached_child _ _ _ _ _ _ At (bound_run x sh f args p s body ls ret En)) M E0 W0 H Args L B No J) as Out.
destruct o as [o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as <- <-;pay W;eapply outcome_eq;[exact Out|lia]].
destruct Out as (w1 & W1 & Hy & Out).
destruct(bool_decide(shape_of v=sh)) eqn:Sh;cbn [andb] in E,W;[|injection E as <- <-;pay W;eapply outcome_eq;[exact Hy|lia]].
destruct(bool_decide(shape_of v=ret))eqn:Rt;[|injection E as <- <-;pay W;eapply outcome_eq;[exact Hy|lia]].
apply bool_decide_spec in Sh;cbn beta iota in E,W;idtac.
destruct(source_work_total statement_steps p (set_var x v (set_locals (locals s) u))) as [h Hh];rewrite Hh in W;pay W.
change (set_locals (locals (set_locals (locals s) u) |+ (x,v)) (set_locals (locals s) u)) with (set_var x v (set_locals (locals s) u)) in E.
destruct(evaluate(p,_)) as [z y] eqn:Q;injection E as <- <-.
apply left_scope.
eapply outcome_eq;[refine(Rs p (set_var x v (set_locals (locals s) u)) ((x,v)::e0) w1 _ _ _ _ _ (reached_child _ _ _ _ _ _ At (continuation_run _ _ _ _ _ _ _ _ _ _ _ En B Sh ltac:(apply bool_decide_spec in Rt;exact Rt))) _ (env_cons (set_locals (locals s) u) e0 x v E0) W1 (Out Sh) z y h Q Nt Hh);exact(mapped_preserved _ _ _ _ B M)|lia].
- pay W;rewrite N.add_0_r;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as <- <-;exact H.
- destruct H as [Hx H];destruct(eval s e) as [v|] eqn:V;[|bad E W Hx].
use_ev V H H1;destruct(_ <=? _)%N;[|bad E W Hx].
injection E as <- <-;here W;exists w;split;[exact W0|exact H1].
- injection E as <- <-;here W;exists e0,w;auto.
Qed.

Lemma turn_sound T R e p I kx kb kn kr:specs_ok T ->rest_ok R ->(forall l w a,I l w a ->turn T R e p I l w a kx kn kr) ->
forall n (s:state 64 F) a w e0,clock s=n ->reached root start (While e p) s ->mapped s ->env_is s e0 ->world_is s w ->I e0 w a ->forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (While e p) s=Some k ->outcome r t (a+k) kx kb kn kr.
Proof.
intros Ts Rs Step;induction n as [n JH] using(well_founded_induction N.lt_wf_0);intros s a w e0 Cl At M E0 W0 H0 r t k E Nt W.
pose proof(Step _ _ _ H0) as [Hx H];unfold after in Hx,H;rewrite <-pcost_eq in Hx,H.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e) as [v|] eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as [[c]|vs|nm fs];try(bad E W Hx);cbn [word_of] in H1;destruct H1 as [Go Stop].
destruct(bool_decide(c=n2w 0)) eqn:Z;cbn [negb andb] in E,W.
{ apply bool_decide_spec in Z;injection E as <- <-;here W;exists e0,w;exact(conj E0(conj W0(Stop Z))). }
assert(NZ:c<>n2w 0) by(intro e';apply(proj2(bool_decide_spec _)) in e';congruence).
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
cbn [negb andb] in W;destruct(evaluate(p,dec_clock s)) as [o u] eqn:B.
rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps p (dec_clock s)) as [j J];rewrite J in W.
assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
pose proof(vc_sound T R Ts Rs p (dec_clock s) e0 w _ _ _ _ _ (reached_child _ _ _ _ _ _ At (while_body_run e p s c V NZ C)) M E0 W0 (Go NZ) o u j B No J) as Out.
pose proof(evaluate_clock _ _ _ _ B) as Bound;cbn [clock dec_clock set_clock] in Bound.
pose proof(mapped_preserved _ _ _ _ B (M:mapped (dec_clock s))) as Mu.
destruct(source_work_total statement_steps (While e p) u) as [h Hh].
destruct o as [o|];[destruct o|];cbn [repeats_loop] in W;cbn [outcome] in Out;try contradiction.
all:try solve[injection E as <- <-;pay W;eapply outcome_eq;[exact Out|lia]].
destruct Out as (l' & w' & E' & W' & I').
rewrite Hh in W;pay W.
eapply outcome_eq;[exact(JH (clock u) ltac:(lia) u _ w' l' eq_refl (reached_child _ _ _ _ _ _ At (while_next_run e p s c _ u V NZ C B (or_introl eq_refl))) Mu E' W' I' r t h E Nt Hh)|lia].
Qed.
Theorem goes_sound T n:specs_ok T ->rest_ok (goes T n).
Proof.
intro Ts;induction n as [|n IH];intros p s e0 w a kx kb kn kr At M E0 W0 H;[destruct H|].
destruct p;try exact(vc_sound T _ Ts IH _ s e0 w a kx kb kn kr At M E0 W0 H).
destruct H as [(I & H0 & Step)|(j & J & Pay & Hx & H0 & Step)];[exact(turn_sound T _ e p I kx kb kn kr Ts IH Step _ s a w e0 eq_refl At M E0 W0 H0)|].
intros r t k E Nt W;pose proof(Pay F s M E0 W0 r t k E Nt W) as Le.
pose proof(turn_sound T _ e p (fun l w _=>J l w) (fun _=>True) (fun _ _ _=>False) _ _ Ts IH Step _ s 0 w e0 eq_refl At M E0 W0 H0 r t k E Nt W) as Out.
assert(Bd:a+k<=a+j) by lia;destruct r as [[]|];cbn [outcome] in *;try exact(Hx _ Bd);try contradiction.
- destruct Out as (? & ? & _ & _ & []).
- destruct Out as (w1 & W1 & Q);exists w1;split;[exact W1|exact(Q _ Bd)].
- destruct Out as (l1 & w1 & E1 & W1 & Q);exists l1,w1;split;[exact E1|split;[exact W1|exact(Q _ Bd)]].
Qed.
Lemma lift_spec f Sp:@QtR.spec_ok F f Sp ->spec_ok f Sp.
Proof. intros H ps body sh D s w vs kx kr _;exact(H ps body sh D s w vs kx kr). Qed.
Lemma lift_specs T:@QtR.specs_ok F T ->specs_ok T.
Proof. intros H f Sp E;apply lift_spec;exact(H f Sp E). Qed.
End Scoped.
End Qbd0.

Module QbKA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QJ QtR QD9 QaNS Qbd0.
Section Site.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition returned_at (p:prog 64)(P:panSem.v 64->Prop):Prop:=
forall s t v,reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->P v.

Lemma tighten_result f p n P Q:
option_map (fun d=>fst(snd d))(FLOOKUP guest_table f)=Some p ->
@QtR.spec_ok F f (priced n P) ->
returned_at p Q ->
spec_ok root start f (priced n (fun vs v=>P vs v /\ Q v)).
Proof.
intros D Base Qs ps body sh Eq s w vs kx kr At M W L Sh (X & Y) r t j Run Nt J.
rewrite Eq in D;cbn in D;injection D as <-.
pose proof(Base ps body sh Eq s w vs kx (fun v w' k=>Q v ->kr v w' k) M W L Sh
(conj X (fun v w' k B V q=>Y v w' k B (conj V q))) r t j Run Nt J)as A.
destruct r as [[]|];try exact A.
destruct A as(w' & E & K);exists w';split;[exact E|apply K;eapply Qs;eassumption].
Qed.
Definition limited_keys (b:N)(v:panSem.v 64):Prop:=match v with
|panSem.RStruct [panSem.Val (Word _);panSem.Val (Word n)]=>w2n n<=b
|_=>False end.
Theorem site_keys b:returned_at (function_body guestFn_htab_keys)(limited_keys b) ->
spec_ok root start (strlit "htab_keys")(priced (fun _=>keys_price)(fun _=>limited_keys b)).
Proof.
intros Cap ps body sh Eq s w vs kx kr At M W L Sh (X & Y) r t j Run Nt J.
refine(tighten_result _ _ _ _ _ _ (htab_keys_spec F) Cap ps body sh Eq s w vs kx kr At M W L Sh
(conj X (fun v w' k B H=>Y v w' k B (proj2 H))) r t j Run Nt J).
vm_compute;reflexivity.
Qed.
End Site.
End QbKA.

Module QbF1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=5000000000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=9000000000000000000.
Definition account_cap:N:=account_base+2*account_rate*(domain_top+300).
Definition account_out (d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val (Word c)=>w2n d<domain_top /\1<=w2n c /\w2n d+w2n c<=domain_top+50 /\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=4852995536578124.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_affine n:copy_steps n<=300+20*n.
Proof. unfold copy_steps;lia. Qed.
Lemma string_affine n:string_steps n<=800+20*n.
Proof. unfold string_steps;lia. Qed.
Lemma string_cap n:string_steps n<=800+20*31104957928.
Proof. unfold string_steps,domain_size;lia. Qed.
Import QbKA.
Definition read_limit:N:=3495251.
Definition local_rows:=limited_keys read_limit.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) string_put);
(strlit "rlp_encode_word",priced (fun _=>380) (fun vs v=>written 1 9 (dst_arg vs) v));
(strlit "rlp_put_u256",priced (fun _=>put_steps) (fun vs v=>written 1 41 (dst_arg vs) v));
(strlit "rlp_list_header_len",priced (fun _=>128) (fun _=>word_in 1 9));
(strlit "rlp_encode_list_header",priced (fun _=>390) (fun vs v=>written 1 9 (dst_arg vs) v));
(strlit "memcpy",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>copy_steps (w2n n)|_=>0 end) copied);
(strlit "heap_mark",cost_only 100);(strlit "heap_release",cost_only 100);
(strlit "sorted_keys32",priced (fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced (fun _=>keys_price) (fun _=>local_rows));
(strlit "htab_get",cost_only get_price);(strlit "htab_has",cost_only get_price);
(strlit "u256_from_be",priced from_be_steps (fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced (fun _=>far_sort) (fun _ _=>True) vs w kx kr)].
Lemma encode_table_ok F root (start:state 64 F):
returned_at root start (function_body guestFn_htab_keys) local_rows ->
Qbd0.specs_ok root start encode_table.
Proof.
intros R;unfold encode_table;repeat refine(Qbd0.specs_cons root start _ _ _ _ _).
all:try exact(Qbd0.specs_nil root start).
all:try exact(site_keys root start _ R).
all:refine(Qbd0.lift_spec root start _ _ _).
exact(encode_bytes_spec F). exact(encode_word_spec F). exact(put_u256_spec F). exact(list_header_len_spec F). exact(encode_list_header_spec F). exact(memcpy_spec F).
exact(mark_spec F). exact(release_spec F). exact(sorted_keys_spec F). exact(htab_get_spec F). exact(htab_has_spec F). exact(from_be_spec F). exact(sort_spec F).
Qed.
 
Definition near (x:word 64):Prop:=w2n x<=domain_top+100.
Lemma small_add (x:word 64) k:w2n x<=domain_top+1000 ->k<=1000 ->w2n (x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite literal_value;unfold wrap,domain_top in *;lia. Qed.
Lemma cursor_add (x y:word 64):w2n x<=domain_top+1000 ->w2n y<=domain_top+1000 ->w2n (x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,domain_top in *;lia. Qed.
 
Lemma close_list (b c h:word 64):w2n b<domain_top ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=domain_top+1000 ->
let l:=(c-(b+n2w 9))%w in inside (b+h)%w (w2n l) ->
w2n l=w2n c-w2n b-9 /\w2n (b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n (b+(h+l))%w<=domain_top+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold domain_top in *;lia) ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9) by (unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n (b+h)%w=w2n b+w2n h) by (apply cursor_add;unfold domain_top in *;lia).
assert(Es:w2n (h+l)%w=w2n h+w2n l) by (apply cursor_add;unfold domain_top in *;lia).
assert(Et:w2n (b+(h+l))%w=w2n b+(w2n h+w2n l)) by (rewrite <-Es;apply sum_value;rewrite Es;unfold wrap,domain_top in *;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as [Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape (v:panSem.v 64):shape_of v=Comb [One;One] ->exists a b:word 64,v=panSem.RStruct [panSem.Val (Word a);panSem.Val (Word b)].
Proof.
intro H;destruct v as [?|l|? ?];try discriminate H;cbn [shape_of] in H;injection H as H.
destruct l as [|x [|y [|? ?]]];try discriminate H;cbn [List.map MAP] in H;injection H as Hx Hy.
destruct x as [[a]|?|? ?];try discriminate Hx;destruct y as [[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
| H:shape_of ?v=Comb [One;One] |- _=>is_var v;apply pair_shape in H;destruct H as (? & ? & ->)
| H:local_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as [|?l|];try contradiction
| H:local_rows (panSem.RStruct ?l) |- _=>is_var l;destruct l as [|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change (w2n b<=read_limit) in H
| H:key_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as [|?l|];try contradiction
| H:key_rows (panSem.RStruct ?l) |- _=>is_var l;destruct l as [|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change (few b) in H end.
Ltac picked:=match goal with |- context[EL 0 (?x::?l)]=>change (EL 0 (x::l)) with x;cbv beta iota| |- context[EL 1 (?x::?y::?l)]=>change (EL 1 (x::y::l)) with y;cbv beta iota end.
Ltac wstep:=first [exact I|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=4856995536578224.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
| H:written _ _ _ ?v |- _=>is_var v;unfold written,dst_arg in H;destruct H as (? & _)
| H:written _ _ _ _ |- _=>unfold written,dst_arg,word_in,panSem.ValWord in H;destruct H as (? & ? & ?)
| H:word_in _ _ _ |- _=>unfold word_in,panSem.ValWord in H;destruct H as (? & ?)
| H:string_put _ _ |- _=>unfold string_put in H;destruct H as (? & ? & ? & ? & ?)
| H:_<=string_steps ?x |- _=>pose proof(N.le_trans _ _ _ H (string_cap x));apply (fun G=>N.le_trans _ _ _ G (string_affine x)) in H
| H:_<=copy_steps ?x |- _=>apply (fun G=>N.le_trans _ _ _ G (copy_affine x)) in H end.
Ltac numerals:=rewrite ?skeys_literal in *;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,put_steps,get_price,keys_price,far_sort_cost,domain_top in *.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:string_steps (w2n (n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:from_be_steps [x;ValWord (n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles (p:prog 64):list (prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[] end.
Definition loop_at k p:=nth k (whiles p) panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k (function_body guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta [account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account function_body panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n (?x+n2w ?k)%w]=>rewrite (small_add x k) by (sums;unfold domain_top in *;lia)
| |- context[w2n (?x+?y)%w]=>rewrite (cursor_add x y) by (sums;unfold domain_top in *;lia) end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n (?c-(?b+n2w 9))%w |- _=>
let E:=fresh "Lp" in assert(E:w2n (c-(b+n2w 9))%w=w2n c-(w2n b+9)) by (rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with (_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_) by (sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption) ltac:(lia) ltac:(sums;lia) ltac:(sums;unfold domain_top in *;lia) In) as (L1 & L2 & L3);
try match c with (_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_) by (sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
| H:w2n (?x+n2w ?k)%w<_ |- _=>rewrite (small_add x k) in H by (sums;unfold domain_top in *;lia)
| H:w2n (?x+?y)%w<_ |- _=>rewrite (cursor_add x y) in H by (sums;unfold domain_top in *;lia) end.
Ltac norm_sum:=repeat match goal with H:?A<=domain_top+_ |- _=>match A with
| context[w2n (?x+n2w ?k)%w]=>rewrite (small_add x k) in H by (sums;unfold domain_top in *;lia)
| context[w2n (?x+?y)%w]=>rewrite (cursor_add x y) in H by (sums;unfold domain_top in *;lia) end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied [panSem.Val (Word (?b+?h)%w);_;panSem.Val (Word (?c-_)%w)] _ |- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=domain_top+9 |- _=>generalize dependent x;intros end;try payload.
End QbF1.

Module QbPm.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9 Qa2t Qa7E QbdW.
Import QaUi Qb0H.
Import finite_map alist.
Import Qa2t QbdW Qa7F Qaxy Qae Qalb.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Import QY QaZP QbKA QbF1 QJ Qbc QbCf Qax.
Local Abbreviation keys:=(function_body guestFn_htab_keys).
Lemma keys_count_at {F}(s t:state 64 F) tab v:
mapped s ->locals s=FEMPTY |++ [(strlit "t",ValWord tab)] ->
table_count s tab read_limit ->
evaluate(keys,s)=(Some(panSem.Return v),t) ->local_rows v.
Proof.
intros M L(n & (_ & Cell) & Le) Run.
destruct(source_work_total statement_steps keys s)as(k & W).
unshelve epose proof(keys_count_ok F [(strlit "t",One)] keys (Comb[One;One]) ltac:(vm_compute;reflexivity)
s _ [ValWord tab] (fun _=>True) (fun v _ _=>local_rows v) M (world_exists F s) L eq_refl
_ _ _ _ Run ltac:(discriminate) W)as A.
- split;[auto|];cbv beta iota;intros x w' j _.
change (w2n (word_at {|wm:=memory s;wg:=FLOOKUP(globals s)|} (tab+n2w 24)%w)<=read_limit).
unfold word_at;cbn [wm];unfold gas_cell in Cell;rewrite Cell;exact Le.
- destruct A as(w & _ & P);exact P.
Qed.

Definition short_return {F}(s:state 64 F):=forall z v,evaluate(keys,s)=(Some(panSem.Return v),z) ->local_rows v.
Lemma keys_at_call {F}(s:state 64 F) tab ls b rt:
mapped s ->lookup_code(code s)(strlit "htab_keys")[ValWord tab]=Some(b,(ls,rt)) ->
table_count s tab read_limit ->
forall u,reached b (set_locals ls(dec_clock s)) keys u ->short_return u.
Proof.
intros M Look Count u Path.
assert(D:FLOOKUP guest_table(strlit "htab_keys")=Some([(strlit "t",One)],(keys,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
destruct(reach_first _ _ _ _ Path)as[(_ & <-)|(q & y & C & Tail)].
- intros z v E;refine(keys_count_at _ _ tab v _ _ _ E);[exact M|reflexivity|exact Count].
- let k:=eval hnf in (function_body guestFn_htab_keys) in change (function_body guestFn_htab_keys) with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach keys_mark keys_allow keys_closed a st _ _ ltac:(exact(proj1 M)) ltac:(vm_compute;reflexivity) Tail)as Bad;discriminate Bad end.
Qed.

Lemma keys_at_sorted {F}(s:state 64 F) tab tmp ls b rt:
mapped s ->lookup_code(code s)(strlit "sorted_keys32")[ValWord tab;tmp]=Some(b,(ls,rt)) ->
table_count s tab read_limit ->
forall u,reached b (set_locals ls(dec_clock s)) keys u ->short_return u.
Proof.
intros M Look Count u Path.
assert(D:FLOOKUP guest_table(strlit "sorted_keys32")=Some([(strlit "t",One);(strlit "tmp",One)],(function_body guestFn_sorted_keys32,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & y & C & Tail)];[discriminate Bad|].
let k:=eval hnf in (function_body guestFn_sorted_keys32) in change (function_body guestFn_sorted_keys32) with k in C.
inversion C;subst.
- match goal with A:QJ.entry_call ?st _ _ _ _ _|-_=>
destruct A as(vs & Args & Code & _);change(Some[ValWord tab]=Some vs)in Args;injection Args as <-;
exact(keys_at_call st tab _ _ _ M Code Count u Tail)end.
- match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach keys_mark keys_allow keys_closed a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1 (mapped_preserved _ _ _ _ B M))end) ltac:(vm_compute;reflexivity) Tail)as Bad;discriminate Bad end.
Qed.
End QbPm.

Module QbPn.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qax Qbc QbCf.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).

Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb (excluded_entry mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->
forall t,reached b (set_locals ls(dec_clock s)) target t ->Post t.
Lemma avoid E p:excludes_site mark allow p=true ->visit E p.
Proof.
intros Off s ((M & _) & _) t Path;pose proof(excluded_reach _ _ Good _ _ _ _ (proj1 M) Off Path);congruence.
Qed.
Lemma ignore_call E f args:allow f=true ->on_call E f args.
Proof.
intros Ok s b ls rt ((M & _) & _) En t Path.
pose proof(excluded_body _ _ Good _ _ _ _ _ _ (proj1 M) En Ok)as Off.
pose proof(excluded_reach _ _ Good b (set_locals ls (dec_clock s)) _ _ (proj1 M) Off Path);congruence.
Qed.
Lemma visit_seq E a M b:mark(Seq a b)=false ->excludes_site mark allow a=true ->
Triple E a M (fun _=>True) ->visit M b ->visit E(Seq a b).
Proof.
intros N A T B s S t Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)].
- congruence.
- inversion C;subst;[exact(avoid E _ A _ S t Tail)|refine(B _ _ t Tail);match goal with H:evaluate _=(None,_)|-_=>exact(proj1(T _ _ _ S H)eq_refl)end].
Qed.

Lemma visit_dec E x sh e p c:mark(Dec x sh e p)=false ->
(forall s v h,Sem E s ->eval s e=Some v ->heap_ptr_at s h ->Den(locals s)h c v) ->
clean x c=true ->visit((x,c)::drop x E)p ->visit E(Dec x sh e p).
Proof.
intros N D Cl Next s S t Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst;refine(Next _ _ t Tail).
eapply sem_set;[exact S|exact Cl|intros h H;apply D;[exact S|eassumption|exact H]].
Qed.
Lemma visit_bind E f args E1 oc x sh p:mark(DecCall x sh f args p)=false ->
on_call E f args ->Calls E f args E1 oc ->fresh_name x oc=true ->
visit(bind x oc E1)p ->visit E(DecCall x sh f args p).
Proof.
intros N On Cal Cl Next s S t Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst.
- eapply On;[exact S|eassumption|exact Tail].
- refine(Next _ _ t Tail).
match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>
destruct A as(vs & Args & Look & _);destruct(Cal s vs _ _ _ _ _ S Args Look B)as(En & h & H & Ho & D)
end.
eapply called_set;eassumption.
Qed.

Lemma visit_dec0 E x sh e p:mark(Dec x sh e p)=false ->
visit(drop x E)p ->visit E(Dec x sh e p).
Proof.
intros N Next s S t Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst;refine(Next _ _ t Tail);eapply sem_forget;exact S.
Qed.
Lemma visit_loop_off E I g p J rest:mark(Seq(While g p)rest)=false ->
excludes_site mark allow (While g p)=true ->
withinb I E=true ->ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->
Triple I p J (fun _=>True) ->withinb I J=true ->visit I rest ->visit E(Seq(While g p)rest).
Proof.
intros N Off A Op Ow Tp B Tr.
refine(visit_seq _ _ _ _ N Off _ Tr).
intros s t r S Run.
refine(t_while s1 hp rows R out Q records zones d0 I g p _ Op Ow _ s t r
(sem_within s1 hp rows R out Q records zones d0 I E s A S) Run).
intros a z r0 Sa Ra;destruct(Tp a z r0 Sa Ra)as(Nm & Rt).
split;[intros Z;exact(sem_within s1 hp rows R out Q records zones d0 I J z B(Nm Z))|exact Rt].
Qed.
End Encoding.
End QbPn.

Module QcJD.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qax Qbc QbCf.
Import QbPm QbPn Qaxy QbFZ QbF0.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return).

Local Abbreviation keys:=(function_body guestFn_htab_keys).
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0 keys short_return).
Lemma follow_seq a b (s t:state 64 F):
mapped s ->excludes_site keys_mark keys_allow a=true -> reached(Seq a b)s keys t ->
exists u,evaluate(a,s)=(None,u) /\reached b u keys t.
Proof.
intros M A Rch;destruct(reach_first _ _ _ _ Rch)as[(Bad & _)|(q & u & C & Tail)];[discriminate Bad|].
inversion C;subst;[pose proof(excluded_reach _ _ keys_closed _ _ _ _ (proj1 M) A Tail)as Bad;discriminate Bad|eexists;split;eassumption].
Qed.
Definition write_end q hl N:=Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]):prog 64.
Lemma see_close E hl q c k N rest:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->
Visit((q,Hi 31)::drop q(drop hl E))rest ->
Visit E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N(Seq(write_end q hl N)rest))).
Proof.
intros Iq Hk K Ne St Next s S t Rch;pose proof(proj1(proj1 S))as M.
destruct(reach_first _ _ _ _ Rch)as[(Bad & _)|(pp & ss & C & Tail)];[discriminate Bad|].
inversion C;subst.
- match goal with A:QJ.entry_call _ _ _ ?b ?ls _|-_=>
pose proof(excluded_body _ _ keys_closed _ _ _ _ _ _ (proj1 M) A eq_refl)as Off;
pose proof(excluded_reach _ _ keys_closed b (set_locals ls(dec_clock s)) _ _ (proj1 M) Off Tail)as Bad;discriminate Bad end.
- match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>
destruct A as(vs & Args & Look & _);rename B into Body end.
pose proof(mapped_preserved _ _ _ _ Body M)as Mz.
unfold moved,write_end in Tail.
match type of Tail with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mz eq_refl Tail)as(u1 & Run1 & Rem1)end.
match type of Run1 with evaluate(_,?st)=_=>pose proof(mapped_preserved _ st _ _ Run1 Mz)as Mx end.
match type of Rem1 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mx eq_refl Rem1)as(u2 & Run2 & Rem2)end.
match type of Rem2 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ (mapped_preserved _ _ _ _ Run2 Mx) eq_refl Rem2)as(u3 & Run3 & Rem3)end.
refine(Next u3 _ t Rem3).
match type of Run1 with evaluate(_,?st)=_=>assert(Sub:evaluate(moved hl q N (Seq(write_end q hl N)panLang.Skip),st)=(None,u3))by
(unfold moved,write_end;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run1;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run2;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run3;rewrite evaluate_eqn;reflexivity)end.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(length_quiet s1 hp rows R out Q records zones d0 E[N]s vs b ls _ v z S Args Look Body)as(Ez & h & H & Ho & _);
pose proof(called_set s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1 end.
cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as <-.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(length_arg s x b ls _ M Look)as(n & ->)end.
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](function_body guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=(Some(panSem.Return ?v),?z)=>destruct(header_length u0 z n v M eq_refl Body)as(w & -> & W9)end.
refine(proj1(moved_run s1 hp rows R out Q records zones d0 E hl q c k N (Seq(write_end q hl N)panLang.Skip) _ (fun _=>True) _ u3 None w n Iq Hk K Ne _ S1 _ W9 _ _ (or_introl eq_refl) Sub)eq_refl).
+ apply t_closed_assign;apply t_skip.
+ unfold has_word;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
+ rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
+ intros s' L;apply St;intros y _;rewrite L;reflexivity.
Qed.
End Encoding.
End QcJD.

Module QcJE.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qax Qbc QbCf.
Import QbPm QbPn Qaxy QbFZ QbF0.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return).
Lemma read_on E x:List.In(x,Reads)E ->VisitCall E(strlit "htab_keys")[Var Local x].
Proof.
intros In s b ls rt S (vs & Args & Look & _) u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & q & Hq & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;injection Args as <-.
refine(keys_at_call s _ ls b rt M Look _ u Path).
pose proof(read_ready _ _ _ _ _(proj2(proj2 Rd))p q Hq)as(B32 & Row & _).
refine (key_table_rows s hp q M _ B32).
refine(truncate_row_segments s1 s hp q Row(encoding_domain s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones s c k a En(read_segment_away X Y s1 hp acc rows R out Q parts records zones Rd Wc p q c k Hq Seg)(row_segments_below s1 hp q c k Row Seg)C).
Qed.
Lemma sorted_on E x y:List.In(x,Stor)E ->VisitCall E(strlit "sorted_keys32")[Var Local x;Var Local y].
Proof.
intros In s b ls rt S (vs & Args & Look & _) u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & r & Hr & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;destruct(FLOOKUP(locals s)y)as[tv|]in Args;[|discriminate Args];injection Args as <-.
refine(keys_at_sorted s _ tv ls b rt M Look _ u Path).
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_ & _ & (B32 & Row & _) & _).
refine (key_table_rows s hp r M _ B32).
refine(truncate_row_segments s1 s hp r Row(encoding_domain s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones s c k a En(row_segment_away X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(row_segments_below s1 hp r c k Row Seg)C).
Qed.
End Encoding.
End QcJE.

Module QchR.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import QcJD QbPm QcJE QbPn QbCf.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(t_calls s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac word_at:=eapply(calls_word s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_load].
Local Ltac u256_at:=eapply(calls_u256 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(t_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|eapply(t_closed_assign s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply calls_sort_list;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(visit_dec s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(ignore_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);inside.
Lemma account_visited:visit s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return [(strlit "dst",Dst);(strlit "ad",Acct)](function_body guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore) ltac:(eapply(calls_bytes s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_const]).
eapply(visit_seq s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore) ltac:(apply(calls_mark s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(eapply sorted_on;known) ltac:(eapply calls_sorted_keys;known).
vd plus_nine.
eapply(visit_dec0 s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);[inside|vt].
eapply(visit_loop_off s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed _ ((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply calls_get_storage;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply calls_be).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with word_at. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

eapply(see_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|vt].
vd ltac:(eapply d_reads;known).
vb ltac:(eapply read_on;known) ltac:(eapply calls_read_keys;known).
eapply(avoid s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);inside.
Qed.
End Encoding.
End QchR.

Module QchS.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qax Qbc QbCf.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).

Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb (excluded_entry mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->
forall t,reached b (set_locals ls(dec_clock s)) target t ->Post t.
Lemma last_loop E I g p J rest:mark(Seq(While g p)rest)=false ->mark(While g p)=false ->
excludes_site mark allow rest=true ->withinb I E=true ->ordinary_with_bytes p=true ->
Triple I p J (fun _=>True) ->withinb I J=true ->visit I p ->visit E(Seq(While g p)rest).
Proof.
intros Sn Wn Off A Op Tp B V s S t Rch.
destruct(reach_first _ _ _ _ Rch)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst.
2:
{ match goal with Run:evaluate _=(None,_)|-_=>
pose proof(mapped_preserved _ _ _ _ Run(proj1(proj1 S)))as M;pose proof(excluded_reach _ _ Good _ _ _ _ (proj1 M) Off Tail);congruence end. }
clear C Rch;rename u into s;apply(sem_within s1 hp rows R out Q records zones d0 I E s A)in S.
remember(clock s)as fuel eqn:Hf;revert s Hf S Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> S Tail.
pose proof(sem_same s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(q & u & C & Rest)];[congruence|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/ _|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(byte_flow_sound p Op _ _ _ Run)as Fl;
destruct Alt as[->| ->];[refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);exact(sem_within s1 hp rows R out Q records zones d0 I J z B(proj1(Tp _ _ _ Sd Run)eq_refl))|contradiction Fl] end.
Qed.
End Encoding.
End QchS.

Module Qc7j.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Import Qbyc Qcf QbR Qcv Qax Qf2 QgR QT.


Import Qbc QbBU QchR QchS QbPn QbCf QbF1 QbKA QbPm.
Definition child_allow (f:funname):= (account_allow f || keys_allow f || bool_decide(f=strlit "sorted_keys32"))%bool.
Lemma child_closed:List.forallb (excluded_entry account_mark child_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition small_account {F}(en:state 64 F):=returned_at (function_body guestFn_bal_encode_account) en (function_body guestFn_htab_keys) local_rows.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->
on_call s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S (vs & Args & Look & _) u Reach;pose proof S as(En & h & H & Ho).
destruct(Ho p _ Ip)as(pv & Lp & (d & -> & Bd));destruct(Ho m _ Im)as(mv & Lm & (f & l & -> & Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as <-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> & Ld & La).
pose proof(enc_heap s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(encoding_frame s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as <- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }

destruct(reach_first _ _ _ _ Reach)as[(_ & Eq)|(q & y & C & Tail)].
- subst u;intros x z v At Run;exact(account_visited X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run).
- let k:=eval hnf in(function_body guestFn_bal_encode_account)in change(function_body guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach account_mark child_allow child_closed a st _ _ ltac:(exact(proj1(proj1 En))) ltac:(vm_compute;reflexivity) Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
End Qc7j.

Module QbUX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import QtR.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

Import QJ QD9 Qbd0.
Section SiteContracts.
Context {F:Type}(root:prog 64)(start:state 64 F).
Theorem body_ok T n f Sp ps body sh:(forall s,reached root start body s ->specs_ok body s T) ->FLOOKUP guest_table f=Some (ps,(body,sh)) ->distinct (map fst ps)=true ->
(forall vs w kx kr,List.map snd ps=List.map (shape_of (a:=64)) vs ->Sp vs w kx kr ->
goes T n body (entry_env ps vs) w 0 kx (fun _ _=>kx) (fun _ _=>kx) kr) ->spec_ok root start f Sp.
Proof.
intros Ts D Nd H ps' body' sh' D' s w vs kx kr At M W L Sh S0 r t k E Nt K.
rewrite D in D';injection D' as <- <- <-.
assert(En:env_is s (entry_env ps vs)).
{ intros x v u A U;enough(Q:FLOOKUP (locals s) x=Some v) by congruence;rewrite L;apply list_env;[|exact A];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal (@length _) Sh) as Q;rewrite !length_map in Q;exact Q. }
pose proof(goes_sound body s T n (Ts s At) body s _ w 0 _ _ _ _ (reached_root _ _) M En W (H vs w kx kr Sh S0) r t k E Nt K) as Out;rewrite N.add_0_l in Out.
destruct r as [[]|];cbn [outcome] in Out;try exact Out;try contradiction;destruct Out as(l & w' & _ & _ & Q);exact Q.
Qed.
Theorem goes_work T d p (s:state 64 F) l n:specs_ok root start T ->reached root start p s ->mapped s ->env_is s l ->
(forall w,world_is s w ->goes T d p l w 0 (fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->Qfz.work_at s p n.
Proof.
intros Ts At M E H r t k Run Nt K.
pose proof(goes_sound root start T d Ts p s l _ 0 _ _ _ _ At M E (world_exists F s) (H _ (world_exists F s)) r t k Run Nt K) as Out;rewrite N.add_0_l in Out.
destruct r as [[]|];cbn [outcome] in Out;try exact Out;try contradiction;[destruct Out as(l' & w' & _ & _ & Q)|destruct Out as(w' & _ & Q)|destruct Out as(l' & w' & _ & _ & Q)];exact Q.
Qed.
End SiteContracts.
End QbUX.

Module QcJF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9 Qa2t Qa7E QbdW.
Import QaUi Qb0H.
Import finite_map alist.
Import Qa2t QbdW Qa7F Qaxy Qae Qalb.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Import QaZP QbF1.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out (dst_arg vs) v k ->kr v w' k.
Definition account_turn:N:=9000010000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QaZP.count_table.
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)] end.
Ltac opened_specs:=match goal with |- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota | |- keys_count _ _ _ _=>unfold keys_count;cbv beta iota end.
Ltac wstep::=first [exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac lwalk::=repeat first [third|match goal with |- item_spec _ _ _ _=>unfold item_spec;cbv beta iota | |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t (ad m:panSem.v 64) total (va vt vr vi vc vs:panSem.v 64) w a (kx:N ->Prop) kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn ((strlit "j",ValWord j)::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs) w k) ->
goes count_table (Nat.add 20 n) (inner 0 (list_loop 2)) ((strlit "j",ValWord (n2w 0))::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::outer_env va vt vr vi vc vs) w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs /\
inside (word_at w (t+n2w 48)%w) (w2n j*w2n (n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0 (-> & j & total' & -> & In & Co);unfold count_table,QaZP.count_table,list_table,outer_env;reduce.
pose proof(cell_rows _ _ In) as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(Qaz5.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:row_read _ _ _ |- _=>destruct R as [R|R];[exfalso;lia|apply inside_cell in R;pose proof(next_prefix _ _ _ In R) as In'] end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Theorem code_sizes_few n cp cnt (cl scap sc ad m:panSem.v 64) total j0 (va vt vr vi vc vs:panSem.v 64) w a (kx:N ->Prop) kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs) w' k) ->w2n j0=0 ->
goes count_table (Nat.add 20 n) (inner 1 (list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::outer_env va vt vr vi vc vs) w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs /\
laid (cp+n2w 16)%w (w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0 (j & total' & -> & In & Co);unfold count_table,QaZP.count_table,list_table,outer_env;reduce.
pose proof(laid_rows _ _ In) as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(Qaz5.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:ordinaryDomain (?c+(_+_))%w |- _=>rewrite field_add in R;pose proof(laid_step _ _ In ltac:(unfold rows_cap in *;lia) R) as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Theorem sizes_few n x y total vt vr vc vs w a (kx:N ->Prop) kb kn kr h:w2n y<=account_rows ->a<=h ->
(forall k,k<=h+size_rate*(account_rows+1) ->kx k) ->
(forall i total' w' k,k<=h+10+size_rate*account_rows ->kn ((strlit "total",ValWord total')::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs) w' k) ->
goes count_table (Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord (n2w 0)) vc vs) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs /\w2n i<=account_rows /\a0<=h+size_rate*w2n i)).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;unfold account_rows;split;lia].
- intros l0 w2 a0 (i & total' & -> & Ir & Co);unfold count_table,QaZP.count_table,list_table,outer_env;reduce.
split;[apply Hx;unfold after,size_rate,account_rows,rows_cap in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word x);panSem.Val (Word y)]) with (panSem.Val (Word y)) in G;cbv beta iota in G.
destruct(Qaz5.signed_true i _ ltac:(unfold account_rows,rows_cap,half in *;lia) G) as [G1 G2].
assert(Ir2:w2n i+1<=account_rows) by lia.
assert(Ei:=step_word i ltac:(unfold account_rows,rows_cap,half in *;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with (h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia|] end.
intros j t2 k9 Ck;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with (h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia| |reflexivity] end.
intros j3 t3 w3 k8 Ck3;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,size_rate,get_price,account_rows,rows_cap in *;split;lia].
+ apply Hn;unfold after,size_rate,account_rows,rows_cap in *;lia.
Qed.
Definition few_encode_cap:N:=account_turn*account_rows+account_rate*(domain_top+100)+2*account_cap.
Theorem encode_few n x y total buf p0 vt vr vc vs w a (kx:N ->Prop) kb kn kr h:w2n y<=account_rows ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn (encode_env p buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs) w' k) ->
goes count_table (Nat.add 60 n) (list_loop 3) (encode_env p0 buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord (n2w 0)) vc vs) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i p:word 64,l0=encode_env p buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs /\w2n i<=account_rows /\
(p=p0 \/w2n p0<=w2n p<=domain_top+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[unfold account_rows;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0 (i & p & -> & Ir & Pp & Co);unfold count_table,QaZP.count_table,list_table,encode_env,outer_env;reduce.
assert(Gap:w2n p-w2n p0<=domain_top+50) by (destruct Pp as [->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*account_rows) by (apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word x);panSem.Val (Word y)]) with (panSem.Val (Word y)) in G;cbv beta iota in G.
destruct(Qaz5.signed_true i _ ltac:(unfold account_rows,rows_cap,half in *;lia) G) as [G1 G2].
assert(Ir2:w2n i+1<=account_rows) by lia.
assert(Ei:=step_word i ltac:(unfold account_rows,rows_cap,half in *;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _ |- _=>unfold account_out,dst_arg in O;first[is_var v;destruct v as [[?]|?|? ?];try contradiction|destruct O as (? & ? & ? & ?)] end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,domain_top in *;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,domain_top in *;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by (unfold domain_top in *;lia);split;[right;destruct Pp as [->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,domain_top in *;destruct Pp as [->|?];lia.
+ apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+size_rate*(account_rows+1)+2*far_sort_cost+10*keys_price.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,far_sort_cost,size_rate,account_rows,rows_cap,get_price,keys_price,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia.
Theorem tail_few ar i cap sr w (kx:N ->Prop):(forall t:word 64,wg w (strlit "bal_accounts")=Some (ValWord t) ->w2n (word_at w (t+n2w 24)%w)<=account_rows) ->
(forall k,k<=few_tail_cap ->kx k) ->
goes count_table 150 list_tail [(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QaZP.count_table,list_table;rewrite far_sort_literal.
cbv beta iota zeta delta [list_tail guestFn_build_block_access_list_rlp function_body panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,word_at ?v a=word_at w a,B:forall x,name_eqb x (strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v (strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>
assert(Few:w2n(word_at v (t+n2w 24)%w)<=account_rows) by(rewrite A;apply Count;rewrite <-(B (strlit "bal_accounts") eq_refl);exact G) end.
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with (h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|] end.
intros iA tA wA kA CA;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with (h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|] end.
intros iB pB wB kB CB;unfold encode_env,outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.

Eval vm_compute in few_tail_cap.
End QcJF.

Module QcJG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Import Qbyc Qcf QbR Qcv Qax Qf2 QgR QT.


Import QbBU QaPw QbFG QGq Qah QJ Qa7y.



Import QKx Q4E QacI QaHH Qaz5 QaNS Q71 QaZN QaR9 Qa2t Qa7E QbdW Qa7F.
Import Qalb Qw3 Qtv QcE QaF QaN QgH.

Local Opaque source_work.
Local Abbreviation work_at:=(Qfz.work_at).
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Import Qcw Qt3 Qb9 Qe8 Qaxy QbjM QbfM QaZP.
Local Definition sourceBase:N:=2701131776.
Import Qbo2 QbKA QbUX QbF1 QcJF.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached list_tail s (function_body guestFn_bal_encode_account) en ->
returned_at (function_body guestFn_bal_encode_account) en (function_body guestFn_htab_keys) local_rows.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
Qbd0.spec_ok list_tail s (strlit "bal_encode_account") QcJF.account_spec.
Lemma count_ok (s:state 64 F):keys_at_accounts s ->Qbd0.specs_ok list_tail s count_table.
Proof. intros A;refine(Qbd0.specs_cons _ _ _ _ _ (Accounts s A) _).
exact(Qbd0.lift_specs _ _ _ (QaZP.count_table_ok F)).
Qed.
Lemma tail_short_work (s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\table_count s tab(layout_capacity 24)) ->
work_at s list_tail few_tail_cap.
Proof.
intros Cap M(tab & Name & pos & Slot & Le);rewrite account_rows_checked in Le.
destruct(values_exist F s [strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs & L & En).
destruct vs as[|ar [|i [|cap [|sr [|? ?]]]]];try discriminate L.
refine(QbUX.goes_work list_tail s count_table 150 list_tail s _ few_tail_cap (count_ok s Cap) (reached_root _ _) M En _);intros w (Wm & Wg);destruct Slot as(_ & Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite <-Wg,Name in G;injection G as <-.
unfold word_at;rewrite <-Wm;unfold gas_cell in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
builder_ready X en hp acc rows R out Q ->with_catalog X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
gas_cell en bs 8=Word(table_address r8) ->gas_cell en bs 24=Word(table_address r24) ->
instance_ready en hp r8 ->instance_ready en hp r24 ->table_bytes r8=20 ->table_bytes r24=52 ->
(forall b n,instance_segments r8 b n ->X b n /\Y b n) ->(forall b n,instance_segments r24 b n ->X b n /\Y b n) ->
gas_cell en (table_address r8) 24=Word c8 ->w2n c8<=scan_limit ->gas_cell en (table_address r24) 24=Word c24 ->w2n c24<=scan_limit ->
work_at en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaD9.access_list_shape in *;unfold QaD9.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply work_cast.
apply dec_work;intros sr E1.
pose proof(QaD9.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(table_address r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaD9.one_shape _ _ _ E1)))as At1.
apply dec_work;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaD9.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(gas_cell en(table_address r24)24)=ValWord c24);refine(load_cell _ (strlit "sr") 24 _ _ _ E2);unfold has_word;looks;reflexivity. }
subst cp;apply dec_work;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as <-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(cataloging_frame X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:has_word s3(strlit "sr")(table_address r24))by(unfold s3,has_word;looks;reflexivity).
assert(P3:has_word s3(strlit "cap")c24)by(unfold s3,has_word;looks;reflexivity).
assert(I3:has_word s3(strlit "i")(n2w 0))by(unfold s3,has_word;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply seq_after_work;[exact(read_loop_work s3 c24 _ (proj1 Cat3) I3 P3 L3 L24)|intros s4 Lp1].
pose proof(catalog_read_loop X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(run_keeps_key _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaD9.second_part in *;apply dec_work;intros ar E5.
pose proof(QaD9.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:gas_cell s4 bs 8=gas_cell en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold contained_word.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as (Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(table_address r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaD9.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:gas_cell s4(table_address r8)24=Word c8).
{ rewrite<-V8;assert(Seg:instance_segments r8(table_address r8)88)by(unfold instance_segments,array_segments,table_segment;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold contained_word.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as (Bx & _).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(cataloging_frame X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:has_word s5(strlit "ar")(table_address r8))by(unfold s5,has_word;looks;reflexivity).
assert(H5:gas_cell s5(table_address r8)24=Word c8)by exact Head.
clearbody s5;apply seq_after_work;[apply assign_work|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply seq_after_work;[apply assign_work|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(assign_none _ _ _ _ A6)as(c6 & E6 & ->);destruct(assign_none _ _ _ _ A7)as(c7 & E7 & ->).
pose proof(load_cell _ (strlit "ar") 24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as <-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(cataloging_frame X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:has_word s7(strlit "ar")(table_address r8))by(unfold s7,has_word;looks;exact L5).
assert(P7:has_word s7(strlit "cap")c8)by(unfold s7,has_word;looks;reflexivity).
assert(I7:has_word s7(strlit "i")(n2w 0))by(unfold s7,has_word;looks;reflexivity).
clearbody s7;apply seq_after_work;[exact(touched_loop_work s7 c8 _ (proj1 Cat7) I7 P7 L7 L8)|intros s8 Lp2].
pose proof(catalog_touched_loop X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite tail_same;exact(tail_short_work s8 (Keys s8 Cat8)(proj1 Cat8)(cataloged_count X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End QcJG.

Module QdLu.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Import Qbyc Qcf QbR Qcv Qax Qf2 QgR QT.


Import QbBU QchR QchS QbPn QbCf QbKA QbPm.
Import QbFG Qc7j QcJG.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(t_calls s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac word_at:=eapply(calls_word s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_load].
Local Ltac u256_at:=eapply(calls_u256 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(t_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|eapply(t_closed_assign s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply calls_sort_list;known).
Local Ltac add_step:=add_width.


Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(ignore_call s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);inside.
Local Ltac vsq T:=eapply(visit_seq s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account [] access_tail.
Proof.
unfold access_tail.
vb ltac:(vi) ltac:(eapply calls_alloc;first[apply wordy_const|known]).
vb ltac:(vi) ltac:(eapply calls_account_keys;known).
vsq ltac:(eapply t_call;eapply calls_sort_keys;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(visit_dec0 s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(visit_loop_off s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed _ [(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply calls_get_account;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply calls_item).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(t_within s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True) _ _ _);[inside|eapply t_set0|inside]
|refine(t_within s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv (fun _=>True) _ _ _);[inside|eapply t_skip|inside]]).
next_index. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. next_index. }
{ inside. }
next_index. }
{ inside. }

vb ltac:(vi) ltac:(eapply calls_alloc;first[apply wordy_op|known]).
eapply(visit_dec s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(last_loop s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed _ [(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply calls_get_account;known).
bind_with ltac:(eapply(calls_encode X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. next_index. }
{ inside. }
vb ltac:(vi) ltac:(eapply calls_get_account;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]) ltac:(eapply(calls_encode X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y (u:state 64 F) hp0 acc R out s:
cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M & _ & (hp & rows & Q & parts & records & zones & _ & Rd & Wc) & _).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M (n2w 0) s _).
split;[exact(encoding_start X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_ & _ & _ & _ & _ & H & _ & _);exact H|intros x c []]].
Qed.
End QdLu.

Module Qctm.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9 QbF1.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition items_env (j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a (kx:N ->Prop) kb kn kr h:w2n r<=domain_top+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(domain_top+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=domain_top+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn (items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (inner 0 (account_loop 0)) (items_env (n2w 0) cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=domain_top+100 /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold domain_top in *;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0 (j & cs & w1 & -> & Fc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold item_rate,domain_top in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied [panSem.Val (Word (?b+?h)%w);_;panSem.Val (Word (?c-_)%w)] _ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qctm.

Module QcJH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9 QbF1 Qctm.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition slots_env (i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 80 n) (account_loop 0) (slots_env (n2w 0) q0 w0 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(0?=40)=Lt) end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a0+4860000000000000) _ _ _ _ _).
* sums;unfold domain_top in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=domain_top+41) by (sums;unfold domain_top in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2 (try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcJH.

Module Qc7k.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9 QbF1 Qctm QcJH.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition tail_env (kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a (kx:N ->Prop) kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1) ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->
kn (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots (ValWord sc) mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 1) (tail_env (n2w 0) (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 (n2w 0) q slots (ValWord sc) mark w1 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots (ValWord sc) mark w1 p d ad acc tmp /\w2n kept<=w2n i<=read_limit /\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;unfold read_limit;split;lia].
- intros l0 w2 a0 (i & kept & -> & (Ki & Ic) & Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word ks);panSem.Val (Word cnt)]) with (panSem.Val (Word cnt)) in G;cbv beta iota in G.
apply signed_true in G;[destruct G as [G1 G2]|unfold read_limit,half in *;lia].
assert(Ci:w2n i+1<=read_limit) by (lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,get_price,read_limit in *;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in *;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in *;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,get_price in *;split;lia].
+ apply Hn;[lia|unfold after,read_rate,read_limit in *;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 2) (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold domain_top in *;lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qc7k.

Module QdLv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9 QbF1 Qctm QcJH Qc7k.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)] end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in *;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header (d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<domain_top ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=domain_top+9 ->
inside (d+h)%w (w2n (np-(d+n2w 9))%w) ->
w2n (h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n (h+(np-(d+n2w 9)))%w<=domain_top+9.
Proof.
intros -> D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold domain_top in *;lia) ltac:(lia)).
destruct(close_list d np h D (conj H1 H9) ltac:(lia) ltac:(unfold domain_top in *;lia) In) as (El & Et & Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n (h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n (d+n2w 9)%w)) by (rewrite (cursor_add h (np-(d+n2w 9))%w) by (unfold domain_top in *;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia) ltac:(lia) In) as (E & T);apply Hr;unfold account_out;rewrite E in *.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<domain_top,Ep:w2n (?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied [panSem.Val (Word (?d+?h)%w);_;_] _,H1:1<=w2n ?h,H9:w2n ?h<=9 |- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:is_loop p=false ->goes T (Datatypes.S n) p e0 w a kx kb kn kr ->QtR.vc T (goes T n) p e0 w a kx kb kn kr.
Proof. destruct p;cbn [is_loop];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_ |- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64 |- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=domain_top+9 |- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=domain_top+9) by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9)) by (numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with |- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with (h:=a0) end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops (n:nat) (p:prog 64):prog 64:=match p with
| Seq (While _ _) q=>match n with O=>q|S n=>after_loops n q end
| Seq _ q=>after_loops n q | Dec _ _ _ q=>after_loops n q | DecCall _ _ _ _ q=>after_loops n q | _=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 5 (function_body guestFn_bal_encode_account)) in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 2 (function_body guestFn_bal_encode_account)) in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 1 (function_body guestFn_bal_encode_account)) in exact p).
Ltac joins_with G:=cbn [Nat.add] in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->w2n p+9<=w2n q<=domain_top+50 ->
a<=7160000000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 60 n) codes_rest ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=domain_top+9 |- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n (np-(d+n2w 9))%w=w2n np-w2n st9) by (apply sub_value;change (w2n st9<=w2n np);lia);rewrite ?Ep in * end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->w2n p+9<=w2n q<=domain_top+50 ->
a<=7131000000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 170 n) kept_rest (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
stage 7140000000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7150000000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7160000000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof (codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr) as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change (d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdLv.

Module QdLw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9 QbF1 Qctm QcJH Qc7k.
Import QdLv.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->
a<=7070000000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 180 n) reads_rest (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof (kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr) as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change (d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w (kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200 (function_body guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in *.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w) in *.
match goal with P:string_put _ _ |- goes _ _ _ ((_,_)::(_,panSem.Val (Word (?p+_)%w))::(_,panSem.RStruct [panSem.Val (Word ?ks);panSem.Val (Word ?cnt)])::(_,panSem.Val (Word ?sc))::(_,panSem.Val (Word ?mark))::(_,panSem.Val (Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<domain_top /\w2n st9+1<=w2n p<=domain_top+31) by
(plain;split;[assumption|rewrite cursor_add by (unfold domain_top in *;lia);lia]);
assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9)) by (plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0 (Dt & Pt) Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:local_rows (panSem.RStruct [panSem.Val (Word ?x);panSem.Val (Word ?y)]) |- _=>assert(Few:w2n y<=read_limit) by exact K;clear K end.
eapply reads_goes with (h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in *;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7070000000000000000+list_rate*(w2n pA-w2n st9)) by (clear Few;unfold read_rate,read_limit in *;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof (reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr) as G;cbn [Nat.add] in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdLw.

Module QdLx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh Qaz5 QaNS Q71 QaZN QaR9 Qa2t Qa7E QbdW.
Import QaUi Qb0H.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Import Qa7F QbF1 QdLw QcJF QbKA QbUX QcJG QbfM.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->Qbd0.spec_ok list_tail s (strlit "bal_encode_account") account_spec.
Proof.
intros Cap;eapply(QbUX.body_ok list_tail s encode_table 200 _ _ _ (function_body guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u (Cap u R))|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdLx.

Module QchT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QajA QajV Qaxy QbjM.
Import QaF QaN QJ QgH QaJ Qalb Qeh Qjm Qa2 QaD Qar QaH QIp QaE Qg4 Qat QY.
Import QapT Qav2 QaqH Qa7F QbfM.
Import QbX Qaxd QbjG QbV QSh Qad Qav Qa3.


Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation work_at:=(Qfz.work_at).
Import Qbo2.
 
Import QdLu QdLx QcJG.
Lemma nameless_few {F}(s:state 64 F) n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->work_at s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _ ((1+_)+0) _ (dec_work _ _ _ _ s 0 _ r t k E Nt W) _).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few (start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
prior_withdrawal_catalog caller bo arr pl rows n bs cell ->access_list_ready_band caller bs low arr ->
work_at (set_locals ls(dec_clock caller)) listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in *.
destruct(block_row_counts caller bo arr pl rows n bs cell Mc Cat)as(Counts & _).
pose proof Cat as((Gb & Lp & Pb & _) & _ & (hq & lg & buf & items & rq & Hq & _ & _ & _ & _ & _ & All & (Fresh & _) & _) & _).
destruct Ready as(hr & acc & grows & R & out & Q & parts & records & zones & X & Y & Hr & Rd & Wc & Xb & Xl & Seg).
assert(E:hr=hq)by(unfold heap_ptr_at in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[account_index_table]) ->exists r,represents_block_row caller bs row r /\instance_ready caller hq r /\forall b m,instance_segments r b m ->X b m /\Y b m).
{ intros row In;destruct(block_item caller bs items row All In)as(r & Ir & Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(fresh_instance_is_reusable caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[account_index_table]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[account_index_table]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8 & (S8 & B8 & _) & I8 & X8);destruct(Item _ In24)as(r24 & (S24 & B24 & _) & I24 & X24).
destruct(Counts _ In8)as(t8 & T8 & c8 & K8 & L8);destruct(Counts _ In24)as(t24 & T24 & c24 & K24 & L24).
assert(E8:t8=Qar.table_address r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qar.table_address r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24 (catalog_keys X Y en hq acc R out) Ms Bs At _ _ Gb ltac:(lia) Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(builder_ready_frame X caller en hq acc grows R out Q eq_refl Rd).
- exact(with_catalog_frame X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=880544102319097797163120296.
Lemma few_list_checked:few_scanned_cap=few_list_literal /\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val & Dead).
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts(covered_both _ _ covered_archives covered_histories)))).
intros input ctxt s0 k (D & (_ & Sites & _) & Arch & Meter & Runs & _) en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite source_work_unfold in Work;exact(N.le_trans _ _ _ (dead_work _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs & Gb)|No].
2:{ refine(nameless_few en _ (fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(list_caller start en(proj1 M)At)as(caller & args & ls & rt & Enter & En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QbKe.access_list_from_history input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+journal_bytes):word 64).
assert(Lw:w2n low=w2n lg+journal_bytes)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(declaration_base _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QchT.

Module QdLy.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qbpe QLy Qpc Qvt Qx3 Qboa QbNw QbKl QbB9 QbUE QbUI QbFN QbUK QbfP QbPd QbFT QbPf QakG Qaqq QRA Qbf QJ Qq6 Qrg Qt4 QC1.
Open Scope N_scope.

Import QMP Qb0S Qb0U Qb0V Qbo4 QaLL Qb0W QbfQ Qa8T.
Import Qb0X QakH QbKx QbfL QbdV Qa4W QbO8.
Import Qb8h Qanv.
Import QchC QanL.

Import Qc7i QbF0.
Import QbKz QchT.
Definition live_phases:=replaced union_phases AccessCheck quick_check_price.
Lemma live_phases_ok:phases_ok live_phases.
Proof. exact(replace_phase _ _ _ union_phases_ok access_check_quick). Qed.
Definition encoder_phases:=replaced live_phases AccessList QchT.few_list_literal.
Lemma encoder_phases_ok:phases_ok encoder_phases.
Proof. exact(replace_phase _ _ _ live_phases_ok QchT.access_list_few). Qed.
Definition union_quote:=Qboa.clock_quote(charged_ticks(work_total encoder_phases)).

Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(with_budget baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;exact(adjusted_certificate _ encoder_phases_ok). Qed.
Print lowered_bound.


Eval vm_compute in (work_total encoder_phases,QchT.few_list_literal).
End QdLy.

Module QchU.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QajV Qxa Qaog Q19 Q8V QajB Qacq Q1q QJ Qaa.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:covered_env cached.
Proof.
refine(layered_sound refreshed account_prices_ok [(strlit "cache_get_root",cache_cost)] _);vm_compute;reflexivity.
Qed.
Definition cached_state_cost:N:=Eval vm_compute in match funded_root_calc table_limit QajB.set_price (over cached) capped_from_witness with Some n=>n|None=>0 end.

Lemma cached_state_checked:funded_root_calc table_limit QajB.set_price (over cached) capped_from_witness=Some cached_state_cost /\dead_cost replay<=cached_state_cost.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque funded_root_calc QajB.set_price over capped_from_witness cached_state_cost cached.
Theorem cached_state_phase:phase_ok StateRoot cached_state_cost.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_root_counts(covered_both _ _ cached_prices_ok (covered_both _ _ from_witness_capped (funded_mpt _ covers_witness))))).
intros input ctxt s0 k (Counts & Env & Bw & Fund) en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite source_work_unfold in Work;exact(N.le_trans _ _ _ (dead_work _ _ en j Z Work)(proj2 cached_state_checked)).
- refine(funded_root_paid replay en table_limit QajB.set_price capped_from_witness(over cached)_(Counts en At _)_ _ _ _(proj1 cached_state_checked)en r t j(reached_root _ _)M E Good Work).
+ reflexivity.
+ lia.
+ intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+ intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+ intros s1 As;exact(Fund s1(reached_trans _ _ _ _ _ _ At As)).
Qed.

Print cached_state_cost.
End QchU.

Module QdLz.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qbpe QLy Qpc Qvt Qx3 Qboa QbNw QbKl QbB9 QbUE QbUI QbFN QbUK QbfP QbPd QbFT QbPf QakG Qaqq QRA Qbf QJ Qq6 Qrg Qt4 QC1.
Open Scope N_scope.

Import QMP Qb0S Qb0U Qb0V Qbo4 QaLL Qb0W QbfQ Qa8T.
Import Qb0X QakH QbKx QbfL QbdV Qa4W QbO8.
Import Qb8h Qanv.
Import QchC QanL.

Import Qc7i QbF0.
Import QbKz QchT.
Import QdLy QchU.
Definition cache_phases:=replaced encoder_phases StateRoot cached_state_cost.
Lemma cache_phases_ok:phases_ok cache_phases.
Proof. exact(replace_phase _ _ _ encoder_phases_ok cached_state_phase). Qed.
Definition union_quote:=Qboa.clock_quote(charged_ticks(work_total cache_phases)).

Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(with_budget baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;exact(adjusted_certificate _ cache_phases_ok). Qed.
Print lowered_bound.


Eval vm_compute in (work_total cache_phases,cached_state_cost).
End QdLz.

Module Qat0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN.
Import QXj QaM QaBy QdD.
Import QtR QD9 QLO Qabp Qgw QrC.
Import Qkv QaHI QaDx Q4m.
Import QaHJ.
Import QdQ QcE QQ Qamc QW9.
Import Qxa Qvr Qau1 QJ Qaa QcC Qcv QbR Qax QbW Qah QaP.
Import alist.
Open Scope N_scope.
Import Q61.

Local Opaque evaluate guest_table source_work.
 
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma at_grow gap s key sh f args q a b:mapped s ->has_heap s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->Qfz.work_at (set_locals ls (dec_clock s)) body a) ->floor_ok (DecCall key sh f args panLang.Skip)=true ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->room z+gap<=room s) ->(forall en,child_run (DecCall key sh f args q) s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->paid_at C en q b) ->
paid_at C s (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+(b-C*gap))).
Proof.
intros M H P Ok Less Q r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(floor_room _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn [evaluate_body] in E,D0.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:Bd.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ Bd M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection W as <-;injection E as <- <-;injection D0 as <- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U & _);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn [evaluate_body] in D0;injection D0 as <- <-;destruct(Fl eq_refl)as(U & Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd)as Lt.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;
destruct(Q entry ltac:(eapply continuation_run;eassumption) Mz Y ltac:(intros x Dx;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) o2 y h Qe) as (X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as <- <-;injection W as <-;split;[change(owed C o2 (set_locals ?l y))with(owed C o2 y);clear -X X2 Lt;assert(C*room z+C*gap<=C*room s)by nia;lia|exact Y2].
Qed.
End Rules.
Definition alloc_name:mlstring:=strlit "alloc".
Lemma alloc_decl:FLOOKUP guest_table alloc_name=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_less {F} gap (s:state 64 F) e n body ls rt v z:mapped s ->has_heap s ->eval s e=Some(ValWord n) ->gap<=w2n n ->
QJ.entry_call s alloc_name [e] body ls rt ->evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->room z+gap<=room s.
Proof.
intros M H Ev Pos (vs & Args & L & Ck) E;cbn [extra.OPT_MMAP] in Args;rewrite Ev in Args;injection Args as <-.
rewrite(proj1 M) in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)in L;[|discriminate L];injection L as <- <- <-.
refine((fun Q=>_)(QbKt.alloc_takes _ z n v (M:mapped(set_locals _ (dec_clock s))) H _ E)).
- destruct Q as [Q _];match type of Q with _<=room ?x=>change(room x)with(room s)in Q end;lia.
- unfold has_word;cbn;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option (N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(flat_part T X).
Definition call_part f args (l:renv):option N:=option_map fst (T f (List.map (range l) args)).
 
Definition behind (p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone (refine e true l) a then refine e false l else stay p l|_=>stay p l end.
Fixpoint grow fuel (l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with
| Dec x _ e q=>plus (Some (statement_steps p)) (grow fuel (setr x (range l e) l) q)
| Seq a b=>plus (Some 1) (plus (flat_at l a) (grow fuel (behind a l) b))
| DecCall x sh f args q=>if floor_ok (DecCall x sh f args panLang.Skip) then plus (Some (statement_steps p)) (plus (call_part f args l)
(match args with [e]=>if andb (name_eqb f alloc_name) (1<=?fst (flat (range l e))) then option_map (fun n=>n-C*fst(flat(range l e))) (flat_at (rdrop x l) q) else grow fuel (rdrop x l) q
|_=>grow fuel (rdrop x l) q end)) else None
| _=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->reached_row root start f args out.
Hypothesis Xs:loops_reached root start X.
Lemma knows_behind p l (s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t (behind p l).
Proof.
intros K E;pose proof(knows_stay p l s t K E) as St;unfold behind.
destruct p as [| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a) eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|] eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V) as R.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E,R.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as <-;exact R.
- destruct(gone_leaves a _ s t G R E).
Qed.
Lemma other_locals l x (s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en (rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(name_eqb_spec x z) as [->|Dz];[discriminate A|].
rewrite (Oth z ltac:(congruence)) in V;exact(K z c u A V).
Qed.
Theorem grow_ok fuel:forall p l n (s:state 64 F),grow fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->paid_at C s p n.
Proof.
induction fuel as [|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->paid_at C s q m).
{ intros q m Qm Rq;destruct(flat_paid T X root start Ts Xs l q m s Qm Rq M K) as [B Ok];exact(at_flat C s q m Ok M H B). }
destruct p;cbn [grow] in Q;try exact(Fl _ _ Q Re).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H _);exact(knows_set s l _ _ v K (range_sound s l K _ v V)).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
apply at_seq;[exact(Fl _ _ Qa (reached_child _ _ _ _ _ _ Re (seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re (seq_right_run _ _ s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0) eqn:Fo;[|discriminate Q] end.
apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with |-paid_at C s (DecCall y sh f args ?q) _=>
assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qfz.work_at (set_locals ls (dec_clock s)) body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _) as [[a1 ret]|] eqn:Tq;[|discriminate Qa];cbn [option_map fst] in Qa;injection Qa as <-;
pose proof En as (vs & V & L & _);rewrite (proj1 M) in L;
exact(proj1 (reached_paid root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq (reached_child _ _ _ _ _ _ Re (bound_run _ _ _ _ _ s body ls rt En)) M K eq_refl V L E Nt W))|];
assert(Pl:grow fuel (rdrop y l) q=Some b ->paid_at C s (DecCall y sh f args q) (statement_steps (DecCall y sh f args q)+(a+b)));
[intro Qp;apply at_bind_flat;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp (reached_child _ _ _ _ _ _ Re Step) Me He (other_locals l y s en K Oth))|] end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as [|e [|? ?]];try exact(Pl Qb) end.
match type of Qb with (if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)] end;clear Pl.
apply andb_true_iff in G as [Nm G];apply N.leb_le in G.
match type of Nm with name_eqb ?f _=_=>destruct(name_eqb_spec f alloc_name) as [->|];[|discriminate Nm] end.
destruct(flat_at (rdrop _ l) _) as [c|] eqn:Qc;[|discriminate Qb];cbn [option_map] in Qb;injection Qb as <-.
apply (at_grow C (fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+ intros body ls rt v z En E;pose proof En as (vs & V & L & _);rewrite(proj1 M) in L.
cbn [extra.OPT_MMAP] in V;destruct(eval s e) as [x|] eqn:Ex;[|discriminate V];injection V as <-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _) eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh;inversion Sh as [|? ? ? ? Hs _];subst.
destruct x as [[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as (w & ->);pose proof(flat_inside _ _ (range_sound s l K _ _ Ex)) as I1.
refine(alloc_less (fst(flat(range l e))) s e w body ls rt v z M H Ex _ En E);lia.
+ intros en Step Me He Oth;destruct(flat_paid T X root start Ts Xs _ _ c en Qc (reached_child _ _ _ _ _ _ Re Step) Me (other_locals l _ s en K Oth)) as [B Ok].
exact(at_flat C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End Qat0.

Module Qb8r.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QajV Qxa Qaog Q19 Q8V QajB Qacq Q1q QJ Qaa.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.

Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.


Import QeN.

Import words.

Import QawK.
Import Qat0 QbKy QbB5 Q4m QaRb QaLQ QaM9.

 
Definition lean_rate:N:=300000000000000000.
Definition rows_fun:=mlstring ->list rng ->option (N*rng).
Definition least (A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some (if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root (start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->reached_row root start f args out.
Lemma least_holds {F} root (start:state 64 F) A B:holds root start A ->holds root start B ->holds root start (least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args) as [x|] eqn:X;destruct(B f args) as [y|] eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root (start:state 64 F) T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root (start:state 64 F):loops_reached root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known (upper_map round_given) sharp_rows.
Definition curves:rows_fun:=known bls_base curve_rows.
Definition digits:rows_fun:=least base_rows (known (fst QbdU.sharp_state) (snd QbdU.sharp_state)).
Local Abbreviation grown T p:=(grow lean_rate T no_loops 100 [] p).
Definition run_body:prog 64:=function_body guestFn_run_precompile.
Lemma grown_paid {F} root (start:state 64 F) T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->paid_at lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(grow_ok lean_rate T no_loops root start H (no_loops_hold root start) 100%nat p [] n s Q Re M Hp (knows_none F s)).
Qed.
Definition body_of (o:option (list (mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root (start:state 64 F) f p n:FLOOKUP guest_table f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->paid_at lean_rate s p n) ->rate_holds lean_rate root start (f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p) by exact(f_equal body_of (eq_trans (eq_sym D') D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root (start:state 64 F) T f p n:FLOOKUP guest_table f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->rate_holds lean_rate root start (f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D (grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479911.
Definition grown_names:list (mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list rate_row:=List.map (fun a=>(fst a,([],snd a))) grown_names.
Definition pair_row:rate_row:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:is_some (grown base_rows (function_body guestFn_pre_ecrecover)) 127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:is_some (grown base_rows (function_body guestFn_pre_sha256)) 175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:is_some (grown base_rows (function_body guestFn_pre_ripemd160)) 175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:is_some (grown base_rows (function_body guestFn_pre_p256verify)) 127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:is_some (grown curves (function_body guestFn_pre_bls_g1_msm)) 4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:is_some (grown curves (function_body guestFn_pre_bls_g2_msm)) 4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:is_some (grown curves (function_body guestFn_pre_bls_pairing)) 2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:is_some (grown digits (function_body guestFn_pre_modexp)) modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490318.


Lemma new_computed:is_some (walk lean_rate base_rows no_loops (pair_row::grown_rows) 200 [] run_body) pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP guest_table (strlit "pre_alt_bn128_pairing_check")=Some([],(function_body guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok (function_body guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP guest_table (strlit "pre_ecrecover")=Some([],(function_body guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP guest_table (strlit "pre_sha256")=Some([],(function_body guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP guest_table (strlit "pre_ripemd160")=Some([],(function_body guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP guest_table (strlit "pre_p256verify")=Some([],(function_body guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP guest_table (strlit "pre_bls_g1_msm")=Some([],(function_body guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP guest_table (strlit "pre_bls_g2_msm")=Some([],(function_body guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP guest_table (strlit "pre_bls_pairing")=Some([],(function_body guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP guest_table (strlit "pre_modexp")=Some([],(function_body guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque grow walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) round_given.
Lemma base_hold:holds root start base_rows.
Proof. exact(rows_hold root start round_given Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves (known_ok F bls_base curve_rows bls_base_sound curve_rows_sound)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold (fine_rows root start _ _)).
assert(G:good F QbdU.sharp_state).
{ unfold QbdU.sharp_state;apply(plan_good F trial_text (trial_text_ok F));split;[exact(@Qa2A.modexp_table_sound F)|constructor;[exact(QbdU.mod_row_fine F)|constructor]]. }
exact(known_ok F _ _ (proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall (rate_holds lean_rate root start) grown_rows.
Proof.
unfold grown_rows,grown_names;cbn [List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold (is_some_eq _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold (is_some_eq _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold (is_some_eq _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold (is_some_eq _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold (is_some_eq _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold (is_some_eq _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold (is_some_eq _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold (is_some_eq _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall (rate_holds lean_rate root start) R ->walk lean_rate base_rows no_loops R 200 [] run_body=Some n ->returns_paid lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold (no_loops_hold root start) Rs 200 run_body [] n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start pre_pair s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->returns_paid lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _ (List.Forall_cons _ _ grown_hold) (is_some_eq _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(at_flat lean_rate s _ _ pair_floor M H (few_pairs_work root start s Re M (V s Re M))).
Qed.
End Prices.
End Qb8r.

Module QcJI.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.
Import QeN.
Import words.
Import QawK.
Import QaGN.
Import QaKs QamV Qq6 Qrg.
Import Qaue QaMl QaqJ Qav4 QaxA Qb8r.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Lemma pre_entry {F} root (start:state 64 F) n:
returns_paid lean_rate root start run_body n ->
rate_holds lean_rate root start (with_pre n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body) by exact(f_equal body_of (eq_trans (eq_sym D) Qarw.run_decl)). subst body.
exact(P s R M H).
Qed.

Lemma funded_check:is_some (seeded_quote [with_pre pre_new] lean_rate marked_given [84;85;240;245] paid_ranges) funded_price=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem done_rate:given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) lean_rate funded_price).
Proof.
intro G;refine(covered_map _ _ _ (covered_both _ _ G (covered_both _ _ all_marked done_pairs_hold)));intros input ctxt s0 k (H & Site & Ready) s t j At M Heap E W.
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))]. }
exact(proj2(seeded_opcodes frame_iteration s [with_pre pre_new] lean_rate marked_given [84;85;240;245] paid_ranges funded_price
Gm (List.Forall_cons _ (pre_entry _ _ _ (run_precompile_paid _ _ (H s At) (Ready s t At E))) (List.Forall_nil _))
(is_some_eq _ _ funded_check) s t j (reached_root _ _) M Heap E W)).
Qed.
End QcJI.

Module Qb8s.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import Qvr Q6H.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.
Import QaT QHI Qcu.
Import QeN Qac QbQ.
Import QcY QL2 QaZ.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import Qvr Q6H QauK.
Import QU QaB QcY QeN QL2 QaZ QarZ QaM7 QW9.
Import Qau2 QaNT QaLM QawK.
Import Qaxz.
Import Qayu QaxA QakG Qaov.
Import QaTc QaSf QaqJ QaMk.
Import Qaz6 QaTd QaTe.
Import Qb8r.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Lemma hot_rate_lift {F} root (start:state 64 F) p n:
floor_ok p=true ->returns_paid witness_rate root start p n ->
returns_paid lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(floor_room p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root (start:state 64 F):
paid_env witness_rate root start (QKe.rate_of hot_layers) ->
List.Forall (rate_holds lean_rate root start) hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import QcJI QaGN Qaue.
Definition split_rows price m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 create_plan (hot_rows++seeded_rates lean_rate m [with_pre price]).
Lemma split_cost {F} root (start:state 64 F) m R n:
(forall f args out,known m sharp_rows f args=Some out ->reached_row root start f args out) ->
List.Forall (rate_holds lean_rate root start) R ->
paid_split lean_rate m R split_all=Some n ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(known_case s (strlit "op") split_all eq_refl)as(a & Ia & Kn).
destruct(most_paid (paid_range lean_rate m R) split_all n a C Ia)as(j & Q & Le).
unfold paid_range in Q.
destruct(walk_ok lean_rate _ sharp_loops R root start A
(loops_hold root start) B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=upper_map marked_given in paid_split lean_rate m (split_rows price m) split_all.

 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote (normal_lookup (upper_map marked_given)) [(dispatch_name,done_flat)] frame_step_select with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote (normal_lookup (upper_map marked_given)) [(dispatch_name,done_flat)] frame_step_select=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root (start:state 64 F) gs price q:
rate_holds lean_rate root start (with_pre price) ->
(let m:=upper_map gs in paid_split lean_rate m (split_rows price m) split_all=Some q) ->
List.Forall (given_on root start) gs ->
paid_env witness_rate root start (QKe.rate_of hot_layers) ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) q.
Proof.

intros Pre Check G E.
refine(split_cost root start _ _ _ (rows_hold _ _ _ G) _ Check).
unfold split_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold seeded_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 exit_plan [].
Definition exit_cost m:=walk lean_rate (known m sharp_rows) sharp_loops (exit_rows m) 200 [] frame_finish_select.

Definition lower_given:=List.app restore_given [(strlit "destroy_storage",marked_price)].
Lemma revert_exit_checked:is_some (exit_cost (upper_map lower_given)) revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using upper_map normal_lookup frame_finish_select walk known sharp_loops.
Lemma revert_exit_paid {F} root (start:state 64 F):
List.Forall (given_on root start) lower_given ->
returns_paid lean_rate root start frame_finish_select revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ sharp_loops _ root start (rows_hold _ _ _ G)
(loops_hold root start) _ 200%nat _ [] _ s (is_some_eq _ _ revert_exit_checked) At M H _).
- unfold exit_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor].
- intros x a v A;discriminate A.
Qed.

Import QaMl.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call (set_clock k s0) frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at lean_rate s frame_iteration price).
Theorem finished_dear:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price ->given_in_rounds round_given ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given done_pairs_hold) (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k (((G & Pair) & Site & Union) & E & Logs & Undo) s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:paid_env witness_rate frame_iteration s (QKe.rate_of hot_layers)).
{ intros f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). }
assert(P:paid_env lean_rate frame_iteration s (QKe.rate_of [(dispatch_name,done_flat)])).
{ apply paid_env_put.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite dispatch_decl in D;injection D as _ <- _;exact(marked_dispatch _ _ marked_given pre_new done_flat (QcJI.pre_entry _ _ _ (run_precompile_paid _ _ G (Pair s t At Run))) done_checked Gm B). }

pose proof(upper_env _ _ _ Gm)as Env.
assert(GU:List.Forall (given_on frame_iteration s) scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(given_one _ _ "htab_union_into" _ _ _ (Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall (given_on frame_iteration s) new_given).
{ constructor;[|exact G].
refine(given_one _ _ "incorporate_child_on_success" merge_prefix scratch_merge_flat _ (scratch_merge_reached _ _ GU (Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall (given_on frame_iteration s) restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall (given_on frame_iteration s) lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s)).
{ refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). }
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+(28+revert_exit_flat)) eq_refl _).
refine(exclusive_sequence _ s done_select revert_exit_flat _ (proj1 M) M H _ (N.le_refl _) _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _ (reached_child _ _ _ _ _ _ Sq (seq_left_run _ _ _)) M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u (reached_child _ _ _ _ _ _ Sq (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hu).
Qed.
End Qb8s.

Module QaRi.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT Qay QUm Qwf QE9 Qy3 QKz.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN QHE.
Import QrI QrO QHJ QuB QAb QYs QSF QSU Qzv.
Import Qo0 QZm QxI QZG Q0z QJV QPO Qao Qgw QZ4.
Import Q0W QPa QIu.
Import words.
Import Qp4 Qr3 QY QcE QaF QdD QJ QbA QfP QtS Qi2 QeW QMH QLf.
Import Qdl QZS QeB Qasq Qfz Qw3 QId Qtv Qn7 QbD QaaK QbF.
Import QaR QaN QgH QNB QQ Qbf QaDy.
Import Qb7V Qxa Qvr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
 
Lemma dec_at {F} C (s:state 64 F) key sh e v q n:eval s e=Some v ->paid_at C (set_var key v s) q n ->paid_at C s (Dec key sh e q) (statement_steps(Dec key sh e q)+n).
Proof.
intros V Q r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E,W.
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (key,v)) s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(statement_steps(Dec key sh e q)+j+owed C o z<=statement_steps(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma seq_at {F} C (s:state 64 F) p q a b:paid_at C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->paid_at C u q b) ->paid_at C s (Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(P _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C (Some z) u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ L ltac:(discriminate) J)as(X & Y);cbn [owed resumes] in X.
destruct(Q u eq_refl (Y eq_refl) _ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma return_at {F} C (s:state 64 F):has_heap s ->paid_at C s (panLang.Return(panLang.Const(n2w 0))) 2.
Proof.
intros H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
match type of E with context[if ?c then _ else _]=>destruct c end;injection E as <- <-.
- split;[change(2+C*room s<=2+C*room s);lia|intros _;exact H].
- split;[change(2+0<=2+C*room s);lia|discriminate].
Qed.
Lemma idle_loop_end {F}(s:state 64 F) r t:~driver_active s ->evaluate(frame_loop,s)=(r,t) ->(r=None /\t=s) \/r=Some Error.
Proof.
intros Off E;unfold frame_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s frame_guard)as[[[w]| |]|]eqn:G;try solve[injection E as <- _;now right].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in E;[injection E as <- <-;left;auto|].
exfalso;apply Off;exists w;split;[exact G|intro H;apply(proj2(bool_decide_spec _)) in H;congruence].
Qed.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (unit cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->gas_potential s n ->P s p ->has_heap s ->
evaluate(frame_iteration,dec_clock s)=(None,u) ->driver_active u ->
source_work statement_steps frame_iteration (dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p /\k+rate*room u<=cheap+rate*room s) \/p'+unit<=p).
Hypothesis U:0<unit.
Hypothesis Steps:spill_transitions root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:returns_paid rate root start frame_iteration terminal.
Hypothesis Done:forall s t,reached root start frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at rate s frame_iteration dear.
Lemma unit_paid p' p:p'+unit<=p ->dear*(p'/unit)+dear<=dear*(p/unit).
Proof using U.
intro Le;assert(A:p'/unit+1<=p/unit) by(rewrite <-(N.div_add p' 1 unit) by lia;apply N.div_le_mono;lia).
assert(B:dear*(p'/unit+1)<=dear*(p/unit)) by(apply N.mul_le_mono_l;exact A).
rewrite N.mul_add_distr_l,N.mul_1_r in B;exact B.
Qed.
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof using U.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n) by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,gas_potential s n ->P s p ->has_heap s ->reached root start frame_loop s ->mapped s ->
evaluate(frame_loop,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps frame_loop s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p/unit)+rate*room s /\(resumes r=true ->has_heap t).
Proof using U Steps Rounds Dear Done.
intro n;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(potential_positive s n Pot) as Positive.
assert(Idle:forall x h,~driver_active x ->has_heap x ->evaluate(frame_loop,x)=(r,t) ->source_work statement_steps frame_loop x=Some h ->
h+owed rate r t<=4+rate*room x /\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(idle_loop x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate (Some Error) t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(driver_active s)) as [On|Off];[|destruct(Idle s k Off Heap E W)as(A & B);split;[lia|exact B]].
pose proof On as (v & G & NZ).
unfold frame_loop in E,W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta [ValWord] in E,W.
destruct(bool_decide(v=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn [negb andb] in E,W.
destruct(clock s=?0) eqn:C;[injection E as <- _;contradiction|].
apply N.eqb_neq in C.
cbn [negb andb] in W;destruct(evaluate(frame_iteration,dec_clock s)) as [res u] eqn:B.
assert(nt:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps frame_iteration (dec_clock s)) as [j J].
assert(Inside:reached root start frame_iteration (dec_clock s)) by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear (dec_clock s) Inside M Heap res u j B nt J)as(Full & Kept);change(room(dec_clock s))with(room s)in Full.
rewrite <-source_work_unfold,J in W;change(statement_steps(While frame_guard frame_iteration)) with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n) by(rewrite <-(N.mul_1_r (4+cheap)) at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p/unit)+rate*room s) by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work statement_steps frame_loop u=Some h ->evaluate(frame_loop,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p/unit)+rate*room s /\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None) as -> by(destruct Way as [->| ->];[reflexivity|exfalso;exact(frame_iteration_flow _ _ _ B)]).
assert(Next:reached root start frame_loop u) by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(mapped_preserved _ _ _ _ B M) as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(driver_active u)) as [Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active) as (m & Pm & Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J) as (p' & Pp & Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum & Ha);split;[|exact Ha].
apply(ledger_step n m (dear*(p'/unit)) (dear*(p/unit)) j (rate*room s) (rate*room u) (owed rate r t) h terminal Less);[|exact Sum].
destruct Pay as[(Le & K)|Le].
+ assert(dear*(p'/unit)<=dear*(p/unit)) by(apply N.mul_le_mono_l,N.div_le_mono;lia);lia.
+ pose proof(unit_paid p' p Le).
pose proof(proj1(Done (dec_clock s) u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=dear+rate*room s)in Charged;lia.
- destruct(Idle u h Off Hu Rest H)as(A & Ha);split;[lia|exact Ha]. }
destruct(source_work_total statement_steps frame_loop u) as [h H].
destruct res as [res|];[destruct res|];cbn [repeats_loop] in W;
try solve[apply same_some in W;subst k;injection E as <- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(frame_iteration_flow _ _ _ B)];
change(While frame_guard frame_iteration) with frame_loop in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k) in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens/unit)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(function_body guestFn_run_frames)s ->mapped s ->exists n p,gas_potential s n /\n<=cap /\P s p /\p<=tokens) ->
returns_paid rate root start (function_body guestFn_run_frames)(ledger_total cap tokens).
Proof using U Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n & p & Pot & Hn & Pp & Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap) by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p/unit)<=dear*(tokens/unit)) by(apply N.mul_le_mono_l,N.div_le_mono;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens/unit))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s (strlit "go") One (panLang.Const(n2w 1)) _ (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) _ eq_refl _).
refine(seq_at rate _ frame_loop _ _ 2 _ (fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Rx:reached root start (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) x) by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i (potential_memory s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp) Heap
(reached_child _ _ _ _ _ _ Rx (seq_left_run frame_loop _ x)) M L Good I)as(A & G).
split;[lia|exact G].
Qed.
End Ledger.
End QaRi.

Module QdLA.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import Qvr Q6H.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.
Import QaT QHI Qcu.
Import QeN Qac QbQ.
Import QcY QL2 QaZ.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import Qvr Q6H QauK.
Import QU QaB QcY QeN QL2 QaZ QarZ QaM7 QW9.
Import Qau2 QaNT QaLM QawK.
Import Qaxz.
Import Qayu QaxA QakG Qaov.
Import QaTc QaSf QaqJ QaMk.
Import Qaz6 QaTd QaTe.
Import Qb8r.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Lemma hot_rate_lift {F} root (start:state 64 F) p n:
floor_ok p=true ->returns_paid witness_rate root start p n ->
returns_paid lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(floor_room p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root (start:state 64 F):
paid_env witness_rate root start (QKe.rate_of hot_layers) ->
List.Forall (rate_holds lean_rate root start) hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition split_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 create_plan (hot_rows++round_rates lean_rate m).
Lemma split_cost {F} root (start:state 64 F) m R n:
(forall f args out,known m sharp_rows f args=Some out ->reached_row root start f args out) ->
List.Forall (rate_holds lean_rate root start) R ->
paid_split lean_rate m R split_all=Some n ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(known_case s (strlit "op") split_all eq_refl)as(a & Ia & Kn).
destruct(most_paid (paid_range lean_rate m R) split_all n a C Ia)as(j & Q & Le).
unfold paid_range in Q.
destruct(walk_ok lean_rate _ sharp_loops R root start A
(loops_hold root start) B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=upper_map marked_given in paid_split lean_rate m (split_rows m) split_all.

 
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root (start:state 64 F) gs q:
(let m:=upper_map gs in paid_split lean_rate m (split_rows m) split_all=Some q) ->
List.Forall (given_on root start) gs ->
paid_env witness_rate root start (QKe.rate_of hot_layers) ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _ (rows_hold _ _ _ G) _ Check).
unfold split_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(rates_hold _ _ _ _ G)].
Qed.
Definition exit_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 exit_plan [].
Definition exit_cost m:=walk lean_rate (known m sharp_rows) sharp_loops (exit_rows m) 200 [] frame_finish_select.

Definition lower_given:=List.app restore_given [(strlit "destroy_storage",marked_price)].
Lemma revert_exit_checked:is_some (exit_cost (upper_map lower_given)) revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using upper_map normal_lookup frame_finish_select walk known sharp_loops.
Lemma revert_exit_paid {F} root (start:state 64 F):
List.Forall (given_on root start) lower_given ->
returns_paid lean_rate root start frame_finish_select revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ sharp_loops _ root start (rows_hold _ _ _ G)
(loops_hold root start) _ 200%nat _ [] _ s (is_some_eq _ _ revert_exit_checked) At M H _).
- unfold exit_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor].
- intros x a v A;discriminate A.
Qed.

Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price ->given_in_rounds round_given ->covered_paid lean_rate frame_iteration revert_exit.
Proof.
intros Sm Given;refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ Given (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k ((G & Site & Union) & E & Logs & Undo) s At M H.
specialize(G s At).
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:paid_env witness_rate frame_iteration s (QKe.rate_of hot_layers)).
{ intros f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). }
assert(P:paid_env lean_rate frame_iteration s (QKe.rate_of [(dispatch_name,mark_flat)])).
{ apply paid_env_put.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite dispatch_decl in D;injection D as _ <- _;exact(marked_dispatch _ _ marked_given mark_flat mark_checked Gm B). }

pose proof(upper_env _ _ _ Gm)as Env.
assert(GU:List.Forall (given_on frame_iteration s) scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(given_one _ _ "htab_union_into" _ _ _ (Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall (given_on frame_iteration s) new_given).
{ constructor;[|exact G].
refine(given_one _ _ "incorporate_child_on_success" merge_prefix scratch_merge_flat _ (scratch_merge_reached _ _ GU (Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall (given_on frame_iteration s) restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall (given_on frame_iteration s) lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s)).
{ refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). }
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+(mark_select+5)) eq_refl _).
refine(exclusive_sequence _ s mark_select revert_exit_flat _ (proj1 M) M H (N.le_refl _) _ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _ (reached_child _ _ _ _ _ _ Sq (seq_left_run _ _ _)) M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u (reached_child _ _ _ _ _ _ Sq (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hu).
Qed.
End QdLA.

Module Qc7l.
Import QGL Qs3 QyB QY QC0 QuZ Qd7 QwM QOm QhB QjD QcX.
Import Q3N Qqb Q4i QSm QVz Qnz QH0 QdR Qc6 QZ Qaq Qdl.
Import QaK Qeq Qa0 Qb1 QcQ QdF Qsc QdP QzD QTQ Q56.
Import QWe QpQ QzB Q0Q Qaev QrR Qac QaDv QaFc QHR QaEF QaED.
Import QaFd QaFe QaDw QbE QK7 Q4A QIw Qa7 QjJ QG7 Qad Qae.
Import Basic.
Import Qg3 Qav Qo0 Qao QHL QGN QuB QrI QrO Qzv Qwr Qh8.
Import QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI Qvd.
Import QBJ QQy Qgw QuI QWj QaGa.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qsz QjR QME QYc QKo Qr8 QFo Qgu QT QMH QOj Qkd.
Import QU Qna QFY QaT Qec Qi2 QbF QIo Qaj Qak QaG QWU QPP.
Import QPW Qa4 Qp9 QQ Qgz QaCK QaDr QaDs QaDt QaAZ QaBJ Qapo QaBI.
Import QaCL Qaqp QaDu QaCN QazN QaCM QGs Q0c Q3a QqX Qab QsZ.
Import Qer Qnh QQf QtQ QrS Qkp Qy2 Qaod QasH Qaru.
Import QI8 QsF QafB QNJ Qam6 QGg QatF QAH Qafc.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qpc.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0e Q9z Qm9 Qj2 QnG QkP Qb0 QxH.
Import QzC Qn5 QgO QlO Qoq Qai.
Import Qoc Qjg Qjy QhA Qty Qhu QAA Qly.
Import QeB QM3 QCi Qzo QyZ Qqx Qs7 QZe Qvf QM0 QJ4.
Import QAW QvH QAv QAz Qyz Qaso QaO QLX QYY.
Import Qm7 Qaa QN Qaxe Qap7 Qaxx Qav1 QaAw QaGL Qays QBb Qazj.
Import QRN QSC Qaz QajR QqJ QhV Qn7 QaR QdD QaF QaN.
Import QNB QJ QbO QhS QaB QcY Qbf Qfm QrD Qdx QaxY.
Import QaxX QbA QQg QaDm Qvt Qx3 Qq6 Qrg Qt4 QC1 QVO Qaq5.
Import QaAx Qaq6 Qasq Qdv QFk QtP QauI Q39 QMc Qdg QeP.
Import Qay QTL Qks QiZ QbD QaBK QoS QaDy QaEG QaEH QaGd Qapa.
Import QUS QRA Qan Qasp QaAv QeM Qbl QPs QJb QeR QlY.
Import QbC Qxa Qvr QKe QaEa QaKr QarZ QabU Q91 QamU QalV Qapb.






Import QamU QalV Qapb.
Open Scope N_scope.
Import ListNotations.
Import QamV Q6H QakG Qaov Qaqq QaPy QaQr.
Import QaJL QaKm Q1O Qty Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaIp Qau2 QKe.
Import Qaxz.
Import Qb8s QaRi.
Theorem system_rated_frames rate cheap dear terminal:139+storage_cheap<=cheap ->139+create_cheap<=cheap ->
covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) rate cheap) ->covered_paid rate frame_iteration terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call (set_clock k s0) frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at rate s frame_iteration dear) ->
covered_paid rate (function_body guestFn_run_frames) (ledger_total 98 cheap dear terminal regular_root_credit (regular_root_credit+98)).
Proof.
intros Cs Cc Split Dear Done.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup Split)(covered_both _ _ (covered_both _ _ (covered_both _ _ Dear Done) rounds_open_credit)
(covered_both _ _ covered_facts(covered_later _ 3(covered_both _ _ covered_facts covered_histories)))))).
intros input ctxt s0 k ((D & Rounds) & ((Row & Fin) & Fund) & Facts & Late & Meter & _).
unfold start_setup in D;unfold start_facts in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(raised_premises input ctxt s0 (k+3) D Meter Checked)as Prem.
refine(ledger_run_frames _ _ open_potential 98 cheap dear terminal rate ltac:(lia) Pay (rated_rounds input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)
Row Fin _ _ _ Fund).
intros s t q Me G;exact(open_potential_data s t q Me G).
Qed.

Import QaYx Qayu QaqJ Qav4 Qaue Qb8r QdLA QcJI.
Definition low_total:N:=Eval vm_compute in ledger_total 98 funded_price done_exit revert_exit regular_root_credit (regular_root_credit+98).
Theorem low_frames:given_in_rounds round_given ->covered_paid lean_rate (function_body guestFn_run_frames) low_total.
Proof.
intros G;change low_total with(ledger_total 98 funded_price done_exit revert_exit regular_root_credit (regular_root_credit+98)).
refine(system_rated_frames _ _ _ _ _ _ (done_rate G)(revert_dear all_marked G)(finished_dear all_marked G));vm_compute;discriminate.
Qed.
End Qc7l.

Module QdLB.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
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
Import QN QT Qg3 QG Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Import QYr Qxh QdD QaF QQ QJ Qvr QKe.

Import QaKV QaRc QRA QUS Q19 QaGc QaEa QbO5 Qq6 Qvt QBM QbW QJ Qarw Qgw Q4n.
Import Qa1d QaR7 Q1q Qt4 Qrg Qbf QabU QamV QakG Qaov Qac0 Qakl.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Import Qaqq QayV QUS Qc7l Qb8r QbPl QaqJ QRA QaGc.
Lemma sign_check:is_some (delegation_rate lean_rate (auth_map marked_given)) delegation_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque delegation_rate auth_map.
Theorem delegation_paid_lower:signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid lean_rate QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) delegation_flat).
Proof.
intros O;refine(covered_map _ _ _ (covered_both _ _ O sign_marked));intros input ctxt s0 k (G & Clear) s At.
assert(Gm:List.Forall (given_on (function_body guestFn_set_delegation) s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(delegation_rate_ok (function_body guestFn_set_delegation) s lean_rate (auth_map marked_given) _ delegation_flat (is_some_eq _ _ sign_check) s(reached_root _ _)).
exact(with_sign_ok _ _ _ (upper_env (function_body guestFn_set_delegation) s marked_given Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",delegation_flat)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table [] (full_over message_list) low_seed chain_names with Some l=>l|None=>[] end.
Lemma low_rows_are:row_table [] (full_over message_list) low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check (eq_refl (Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall (given_on root start) message_list ->returns_paid lean_rate root start (function_body guestFn_run_frames) low_total ->
returns_paid lean_rate root start (function_body guestFn_set_delegation) delegation_flat ->paid_env lean_rate root start (rate_of low_rows).
Proof.
intros G R D;refine(row_table_ok lean_rate root start [] (full_over message_list) chain_names (full_over_ok root start message_list G) (List.Forall_nil _) low_seed low_rows _ low_rows_are).
refine(paid_env_put lean_rate root start [(strlit "set_delegation",delegation_flat)] _ _ _ _);[refine(paid_env_put lean_rate root start [] _ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof delegation_decl as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:covered_budget destroy_program destroy_given ->blob_price_fine ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
List.Forall (given_on QG.entry_call start) message_list /\paid_env lean_rate QG.entry_call start (rate_of low_rows)).
Proof.
intros A C;pose proof(low_frames(rounds_given_from(budget_within frame_iteration _ _ A)C))as R.
pose proof(delegation_paid_lower(signing_given_from(budget_within(function_body guestFn_set_delegation)_ _ A)C))as D.
refine(covered_map _ _ _(covered_both _ _ (base_given_at A C)(covered_both _ _ R D))).
intros input ctxt s0 k (G & Hr & Hd);cbv zeta;pose proof(message_list_ok _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QdLB.

Module Qc7m.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc Qacp QD8 QWP QaaG.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QadS Qaga QaaV QafR Qanr Q2k Q9y QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Qm7 Q9z QaGH QaD7 QaGI Qaot QacG Q9O QLX.
Import QaIm Qaux QGg Qy2 Qda.
Import QaHE QaKn QSz QUu QabT Qagu Qaq4 QaHD QvQ Qae4 QawJ QhW QaKo.
Import QaHG QaKq Qas6 QaI8 QayI Q1X QBb QMc Qavr QhA Qty.
Import QaxZ QRY.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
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
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q37 QPE Q5i QKq Qagp.
Import QZL Qm7 Qajh.
Import QvC QPv QalR QamB Qew.
Import QTo.
Import Qzp.
Import Q1z Q8d QSz Q8N.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QaV QbH Qni Quh Qkm QS6 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Import Qq6 Qrg Qt4 QC1 QOX QMp QH9 QTX QaWH QaX4 QBb QMc Qavr Qaux QeP Qdg Qdx QaxZ QUu QgR Qai QaO.
Import QaW4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QOY Qa1b QaUk QaYr Qa1c Qbcf QbhN Qaqq QYt QXj QaM.
Import Qvr QKe QaKV QaRc QRA QUS Q19 Qvt QBM Qar0 QaR8 Qa6s Qao Qb3 QdD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaYu Qdv Qay QeP Qax.
 

Import QdLB QcJA QbdV QbfL Qa4W Q6H QaBL QbKk Qa4Z QaW5 QbfR Qbyp Qaht Qb8r.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) system_program sys ->returns_paid lean_rate system_program sys builder_body Qbyp.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(covered_map _ _ _ Qbyp.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(rate_at witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",Qbyp.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table [] (full_over system_list) system_seed [strlit "incorporate_tx_into_block"] with Some l=>l|None=>[] end.
Definition system_flat:N:=Eval vm_compute in match row_price [] (full_over system_list) system_rows system_program with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table [] (full_over system_list) system_seed [strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check (eq_refl (Some system_rows)). Qed.
Lemma system_computed:has_value (row_price [] (full_over system_list) system_rows system_program) system_flat=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context (start:state 64 HostMemory.HostMemory).
Local Opaque full_over message_list low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall (given_on QG.entry_call start) message_list ->paid_env lean_rate QG.entry_call start (rate_of low_rows) ->
(forall sys,reached QG.entry_call start system_program sys ->reached_budget system_program sys merge_program merge_heap_price) ->
(forall sys,reached QG.entry_call start system_program sys ->returns_paid lean_rate system_program sys builder_body Qbyp.system_builder_literal) ->
returns_paid lean_rate QG.entry_call start system_program system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall (given_on system_program x) system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ decl_merge (Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(given_inner _ _ _ _ Rx a). }
pose proof(full_over_ok system_program x system_list Gl)as E.
assert(Seed:paid_env lean_rate system_program x (rate_of system_seed)) by exact(put_paid _ _ _ _ _ _ _ decl_builder (Builder x Rx) (env_inner _ _ _ _ Rx _ _ Rows)).
pose proof(row_table_ok lean_rate system_program x [] (full_over system_list) _ E (List.Forall_nil _) system_seed system_rows Seed system_rows_are)as Paid.
exact(row_price_ok lean_rate system_program x [] (full_over system_list) system_rows system_program system_flat E (List.Forall_nil _) Paid (some_value _ _ system_computed) x (reached_root _ _) Mx Hx).
Qed.
End System.
Theorem system_paid:covered_budget destroy_program destroy_given ->blob_price_fine ->system_merge_priced ->precise_builder ->covered_paid lean_rate system_program system_flat.
Proof.
intros G Bl M B;refine(covered_map _ _ _(covered_both _ _ (low_lists G Bl)(covered_both _ _ M B))).
intros input ctxt s0 k ((L & Rows) & Mg & Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.

Definition checked_small:N:=Eval vm_compute in value_of (checked_rate system_flat).
Definition tail_small:N:=Eval vm_compute in value_of (tail_rate checked_small).
Lemma small_computed:has_value (checked_rate system_flat) checked_small=true /\has_value (tail_rate checked_small) tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QbfR.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+QbfR.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:covered_budget destroy_program destroy_given ->blob_price_fine ->system_merge_priced ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite <-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small (system_paid G Bl M B) (some_value _ _ (proj1 small_computed)) (some_value _ _ (proj2 small_computed))).
Qed.

Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:covered_budget destroy_program destroy_given ->blob_price_fine ->system_merge_priced ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k ((D & Facts) & Sys).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(paid_budget _ _ _ _ _ Sys u r z j At Mu (system_heap _ u M B U P At) E Nt W)as Le.
rewrite <-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate (system_room _ u M B U P At));lia.
Qed.
End Qc7m.

Module Qc7n.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import QEw QaN QaF Qag QfZ Qay Qdv Qcd.
Import QaiS QU5 QXv QbA.
Import QGW QS6 Qa0 Qbm.
Import QaiH Q9X Qb6 Qan.
Import Qbc Qcj QcR Qb3 QpU QtE QEN Qms QdX Qax.
Import QkJ QIj QRd QG3.
Import QM5 QbN Qas QdK Qbx Qat Q0K Qcy.
Import QGp QcI.
Import QbJ QjM QiO QS5 Qf3 Qio QeP QHe Qga Qdj QTB.
Import Qh2 Qfd Qcs QcH Qie QZ QTS QcA.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qaq.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Import QyM QUW.
Import QrQ QmB QT QU QbX Qap QrY QlE QpC Qai QcB Qs1 Qew Qdi QiX Qad Qau.
Import QqT QLq.
Import Qka QaD QaX Qam QaG QXn Qo0 QeC Qbu Qjr QaY QbZ Qac QbB QiT.
Import Qae.
Import Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import QaA QkD QY QtU QaL QQ QcP Qbi Qab Q7a QJ QtY QsS Qey Qa5 QN QG QoR Qkc Qao QvP Q7I.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QOv Qmf QoX Qj1 Qlg QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 Qaa QcN.
Import Q7A QQL QOW Qdo QbG.
Import Quh Qkm QCB QbH QaO Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qfe.
Import QBm Qzm Qxn.
Import Qkf QkL QbV QkF QvQ Qik QpF Qoo.
Import QQw.
Import Q8N QJT QZI Qni QRk QM4 QOd QabT QasG QaAX.
Import QIR.
Import Qwr Qh8 QHa QahA QasJ Qalb QaQ QaS Qa2 Qbe QaJ Qar QaH QayI.
Import QRY QapE Qa6p.
Import Qaww Qv3 QamJ Qaxy Qsg Qpm QqS Qa6q Qawr Q7Q.
Import Qagu Qa8F Qar0 QbuO QaR8 Qbym QqE QaoJ Qlz QvA QYn.
Open Scope N_scope.
Import QcJy QchP QbCd QbCe Qa6s Qxa QbFX QY Qwr Qh8.
Import finite_map.
Import mlstring.
Import Qc7b Qc7c Qakl Qac0 Qab.
Import words.
Import Qc7d Qb0Z Qc7e.
Import QcIW Qrg Qt4 QC1 QbdV QbKl Qxa.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls merge_program merge_heap_price.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
 
Definition system_merge_price:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)inner_limit.
Lemma system_merge_price_is:priced_merge(union_allowance inner_limit)inner_limit=system_merge_price.
Proof. vm_compute;reflexivity. Qed.
Theorem system_merge_credit:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0) sys_body sys ->reached sys_body sys merge_program s ->
Qfz.work_at s merge_program system_merge_price).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(system_merge_seeded covered_facts covered_histories))).
intros input ctxt s0 k (Facts & Seeds) sys s Root At.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Seeds sys s Root At)as(bs & tx & arr & extra & H & Old & hp & old & others & Src & bw & ow & T & Fc & _).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(merge_union_credits _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as Un.
destruct(merge_table_counts _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as(_ & Outer).
rewrite <-system_merge_price_is.
exact(priced_merge_work s (union_allowance inner_limit) inner_limit (path_mapped _ _ _ _ M Site) Un Outer).
Qed.
Definition system_merge_small:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) system_program sys ->reached_budget system_program sys merge_program system_merge_price).
Theorem system_merge_small_ok:system_merge_small.
Proof.
refine(covered_map _ _ _ system_merge_credit).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Local Set Printing Width 300.
Print system_merge_price.
End Qc7n.

Module QaQu.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qaz8 Qa7J Qa8 Qxv Qax0 QamF QaoP QaC.
Import QazO QbyI Qvc Qbj1 QJC QbaO QbhY Qau QZ Qdk.
Import alignment.
Import Quv QlJ Qa9.
Import QIu QaFj QdD QYr QdV QdQ Qxz QaZX QaYD QaoV.

Import QaL QJ QbmG QaLQ QbyK Qaj QN QaDC.

Import Q62 Q5a Qmj QU QT QQ QbO Qaa.
Import Qag Qce.
Import Classical.
Import Qab.
Import Base Classical.
Import QaN QgH QaF Qg3 QT QN QQ QcE Qq2.
Import Qay Qfz QdD.
Import Q0o.
Import QJ.
Import Qmj QaLQ QbyK QaLP Qbu QRZ QbVu QaFj QaDC QaL Qgw Qxh.
Import QIu Qa2A QPa Q1s QbaO QaoV.
Import QbKZ QbO QaYD QU QbGc.
Import QjY.
Import Qc7 Qaq QhC QvM QY Qaj MessageFields.
Import QciO.
Import panSem.
Import QN QT QU Qaj QY Qag QQ Qau QaL Qdk QhS QaU QJ Qpx.
Import QjY Qc7 Qab.
Import QbmG QaLQ Qmj QaMn QaM9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Definition few_pair_limit:=881.


Theorem few_pair_count {F} (s t:state 64 F) ev balance q r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s (gas_load(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(pair_meter,s)=(None,t) ->
exists left,memory t (ev+n2w 64)%w=panSem.Word left /\w2n left+pair_fee(w2n q)=w2n balance /\w2n q<=few_pair_limit.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Run & _ & ->).
change(match eval s pairing_charge_expr with Some v=>Some[v]|None=>None end=Some vs) in Args.
rewrite(pair_fee_eval s q r QR) in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(charge_gas_debit entry mid ev balance (n2w(pair_fee(w2n q))) ret Ev eq_refl Gas Run) as (left & Cell & Eq) end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold pair_fee in Eq;unfold few_pair_limit;lia]].
Qed.
Lemma few_check_entry {F} (charge paid at_call:state 64 F) ev balance q rem pc ls rt:
code charge=guest_table ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->
eval charge (gas_load(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(pair_meter,charge)=(None,paid) ->
evaluate(length_guard,paid)=(None,at_call) ->
entry_call at_call (strlit "bn254_pairing_check") check_args pc ls rt ->
pc=function_body guestFn_bn254_pairing_check /\has_word (set_locals ls(dec_clock at_call)) (strlit "n_pairs") q /\w2n q<=few_pair_limit.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(length_fallthrough _ _ Guard);subst at_call.
destruct(few_pair_count _ _ _ _ _ _ C Ev G QR Fit Cap E) as (left & _ & _ & Bound).
assert(Loc:locals paid=locals charge) by (exact(proj1(QaZ.discard_done _ _ _ _ E))).
destruct Entry as (vs & Args & Look & _).
change(check_args) with ([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64)) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval paid (panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]))) as [ptr|] eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid (RField 0(Var Local(strlit "qr")))=Some(ValWord q)) by (cbn [eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(function_body guestFn_bn254_pairing_check,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
Definition few_inputs {F} (s:state 64 F):=exists ev balance q rem,
code s=guest_table /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s (gas_load(strlit "ev")64)=Some(ValWord balance) /\
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\
pair_fee(w2n q)<dimword 64 /\w2n balance<=30002500.

Definition few_debits {F} (s:state 64 F):=forall caller,
caller_path checker_binding bind_result caller pre_pair s ->exists charge paid,
few_inputs charge /\evaluate(pair_meter,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Definition few_meter_balance {F} (s:state 64 F):=exists ev bal,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s (gas_load(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=30002500.
Lemma few_balance_preserved {F} (s t:state 64 F):
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->
few_meter_balance s ->few_meter_balance t.
Proof.
intros Frame Domain (ev & bal & Ev & Read & Cap);unfold memory_globals in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold gas_load in Read|-*;cbn [eval] in Read|-*.
rewrite (gas_address_eval s _ _ _ Ev) in Read;rewrite (gas_address_eval t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem few_balance_debit {F} (s caller:state 64 F) n:
mapped s ->pairing_input_length s n ->w2n n<=2^32 ->few_meter_balance s ->
caller_path checker_binding bind_result caller pre_pair s ->
exists charge paid,few_inputs charge /\evaluate(pair_meter,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(wrapper_division_frame _ _ _ (proj1 M) Len Path) as (charge & paid & Frame & Code & QR & R & Fee & Guard).
pose proof(path_mapped _ _ _ _ M R) as MC.
destruct(few_balance_preserved s charge Frame (eq_trans(proj2 MC)(eq_sym(proj2 M))) Balance)
as (ev & bal & Ev & G & Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply pairing_fee_fits_length;exact Fit|].
pose proof(N.div_mod (w2n n) 192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
Definition few_message_inputs {F} (s:state 64 F):= exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
memaddrs s (ev+n2w 112)%w /\gas_cell s ev 112=panSem.Word msg /\
memaddrs s (msg+n2w 96)%w /\gas_cell s msg 96=panSem.Word n /\
memaddrs s (ev+n2w 64)%w /\gas_cell s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=30002500.
Lemma few_input_debit {F} (s:state 64 F):mapped s ->few_message_inputs s ->few_debits s.
Proof.
intros M (ev & msg & n & gas & Ev & DM & Msg & DN & Len & DG & Gas & Fit & Cap) caller.
apply(few_balance_debit s caller n M).
- exists msg;split;[exact(frame_slot_read _ _ _ _ Ev DM Msg)|].
set (st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st (panLang.Load One (QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn [eval];rewrite(increment_eval st (strlit "msg") msg (n2w 96) eq_refl).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s (msg+n2w 96)%w))=Some(ValWord n));unfold gas_cell in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(frame_slot_read _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\gas_cell s ev 112=panSem.Word msg /\
gas_cell s msg 96=panSem.Word n /\gas_cell s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=30002500.

Lemma frame_values_preserved {F} (s t:state 64 F):
memory_globals t=memory_globals s ->frame_values s ->frame_values t.
Proof.
intros Fm (ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap);unfold memory_globals in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold gas_cell in *;rewrite Mem,Gl;auto 8.
Qed.
Theorem few_funds_wrapper {F} (s:state 64 F):mapped s ->frame_values s ->few_debits s.
Proof.
intros Map (ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap) caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(decl_path_load _ _ _ _ _ _ _ _ eq_refl P) as (v & Read).
assert(DM:memaddrs s (ev+n2w 112)%w) by exact(loaded_address s (gas_addr(strlit "ev")112) _ v (gas_address_eval s _ ev _ Ev) Read).
pose proof(frame_slot_read s ev 112 msg Ev DM Msg) as M.
pose proof(word_path_decl _ _ _ _ _ _ _ _ _ eq_refl M P) as NPath.
destruct(decl_path_load _ _ _ _ _ _ _ _ eq_refl NPath) as (v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s (msg+n2w 96)%w) by exact(loaded_address st (QU.increment(strlit "msg")(n2w 96)) _ v' (increment_eval st (strlit "msg") msg (n2w 96) eq_refl) ReadN).
assert(L:pairing_input_length s n).
{ exists msg;split;[exact M|];change(eval st (panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn [eval];rewrite(increment_eval st (strlit "msg") msg (n2w 96) eq_refl).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s (msg+n2w 96)%w))=Some(ValWord n));unfold gas_cell in Len;rewrite Len;reflexivity|contradiction]. }
destruct(wrapper_division_frame _ _ _ (proj1 Map) L Path) as (charge & paid & Frame & C & QR & R & Fee & Guard).
unfold memory_globals in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev)) by (rewrite Gl;exact Ev).
pose proof(paid_meter_address charge paid ev _ _ C EvC QR Fee) as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(few_input_debit s Map _ caller Path);exists ev,msg,n,gas;repeat first [assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End QaQu.

Module Qc7o.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qaxf QatK Qauz QbKT QatJ Qatm Q4o QaAy QaoP QaDC Qgw Qxh QdD QaF QcE QLI Qfz QU.
Import QbGm QcL0 Qb85 QPV QciG Qax1.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Import QaYE.
Import alignment.
Import QbmF QbrW QaYE.
Import QbyJ.
Import QbCx Qbpl Qbu QaFj QdD QgH.
Import QbVF QbK9 QbPK QbaO Qbj1 QbhY Qa7J Qvc Qay QRZ.
Import Parameters SourceSemantics.

Import Qkv QciW QbyI Qxv QaI.
Import Qb9u QtV Qcu2 Qcja Qae QZ.
Import Qb9v QciV.
Import Base Classical.
Import words alignment.
Import list.
Import asm.

Import SourceSemantics.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import QsP QKx.


Import QbOZ QKx QaIo QaM Qgw QdD QrC.
Import QLO.

Import Qgw Qa2A QaRb Q4m.
Import Qbu QaLP QaK1 QaPD QaFj QbaO QRZ.
Import QciV Qc5M QcIP Qaxf.
Open Scope N_scope.
Local Opaque evaluate source_work.
 
Definition rotate_plan:list step:=[Row 60 "fq_poly_submul" [top;top;(0,2^300);(0,12);(0,12)]].
Definition rotate_state:state2:=List.fold_left (take trial_text) rotate_plan inverse_state.
Definition rotate_price:N:=586759.
Example rotate_checked:option_map rc (plan_price trial_text rotate_state 420 rotate_after_division [])=Some rotate_price.
Proof. vm_compute;reflexivity. Qed.
Lemma rotate_state_good F:good F rotate_state.
Proof. unfold rotate_state;apply(plan_good F trial_text (trial_text_ok F));exact(inverse_state_good F). Qed.
Lemma state_sound {F} (st:state2) n p c:good F st ->option_map rc (plan_price trial_text st n p [])=Some c ->@fine_budget F statement_steps p c.
Proof.
intros [Env All] B0;unfold plan_price in B0;intros s r t k M E Nt W.
destruct(price _ _ n p []) as [o|] eqn:B;[|discriminate B0];injection B0 as <-.
exact(proj1 (price_sound _ _ n F (known_ok F _ _ Env All) (any_loop_ok F trial_text (trial_text_ok F) _ Env) p s [] o M (knows_none F s) B r t k E Nt W)).
Qed.
Lemma rotation_work {F}:@fine_budget F statement_steps rotate_after_division rotate_price.
Proof. exact(state_sound rotate_state 420 rotate_after_division rotate_price (rotate_state_good F) rotate_checked). Qed.
Local Opaque rotate_price.
Definition rotation_run:N:=1+(913789+rotate_price).
Definition rotation_tight:N:=1000+rotation_run.
Theorem tight_reduce_rotate_work {F} (s:state 64 F) a b qb n lead inv v:
n<13 ->fq_inv_result lead inv ->array_disjoint a b ->array_disjoint qb a ->array_disjoint qb b ->
full_context s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->degree_certificate s a 13 v ->
Qfz.work_at s reduce_then_rotate rotation_run.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(division_start_index s a v Slot Cert) as [fuel Index].
apply(sequence_work_at (panLang.While division_guard division_iteration) rotate_after_division 913789 rotate_price s (proj1 Ctx)).
- exact(full_division_price_sound s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@rotation_work F).
Qed.
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition tight_outer:=statement_steps euclid_outer+(statement_steps euclid_outer+(before+rotation_tight))*14.
Hypothesis Before:@fine_budget F statement_steps (before_mark reduction_site_mark euclid_pass) before.
Hypothesis Finish:@fine_budget F statement_steps inverse_finish finish.
Hypothesis Start:@fine_budget F statement_steps (before_mark inverse_driver_mark QaFj.inverse_body) start.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.
Lemma tight_pass_work (s t:state 64 F) r k:mapped s ->full_pass_arrays s ->
evaluate(euclid_pass,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_pass s=Some k ->k<=before+rotation_tight.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(cut_or_visit _ _ _ _ inverse_normal_tail s) as [[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M (eq_trans BE E) Good (eq_trans BW W));unfold rotation_tight,rotation_run in *;lia.
- destruct(path_result _ _ _ _ _ Path _ _ E) as (last & Run).
destruct(source_work_total statement_steps reduce_then_rotate u) as (j & J).
destruct(prefix_work_split _ _ _ _ _ Path _ _ W J) as (z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate) PW) as Paid.
destruct(full_pass_rotation _ _ M Arrays Path) as (n & Inputs).
destruct Inputs as (a & b & qb & x & y & tmp & lead & inv & v & Small & Inv & AB & QA & QB & C & D & Deg & _).
pose proof(tight_reduce_rotate_work u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J) as Suffix.
unfold rotation_tight,rotation_run in *;lia.
Qed.
Lemma tight_outer_work (s t:state 64 F) r k:mapped s ->installed_full_workspace s ->
evaluate(euclid_outer,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_outer s=Some k ->k<=tight_outer.
Proof.
intros M Work E Good W.
set(inv:=fun (st:state 64 F)(n:N)=>mapped st /\installed_full_workspace st /\n=1+divisor_rank st).
assert(B:k<=statement_steps euclid_outer+(statement_steps euclid_outer+(before+rotation_tight))*(1+divisor_rank s)).
{ eapply(ranked_fine_work statement_steps euclid_guard euclid_pass inv (before+rotation_tight));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u [Map [(a & b & qb & x & y & tmp & Init) ->]] G NZ C Run NT.
pose proof(tick_full_workspace _ _ _ _ _ _ _ Init) as At.
assert(A:full_pass_arrays(dec_clock st)) by (apply full_workspace_arrays;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(tight_pass_work (dec_clock st) _ _ _ Map A Run NT H)|].
destruct exit as [[]|];try lia;try solve[exfalso;exact(pass_cont_free _ _ _ Run)].
exists(1+divisor_rank u);split.
- pose proof(full_array_pass_decreases (dec_clock st) _ _ Map A Run (or_introl eq_refl)) as Drop.
assert(Same:divisor_rank(dec_clock st)=divisor_rank st).
{ unfold divisor_rank;change(locals(dec_clock st)) with (locals st);destruct(FLOOKUP(locals st)(strlit "r1")) as [[[b0]|fs|nm fs]|];try reflexivity;apply rank_same_memory;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(full_workspace_after_pass (dec_clock st) u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold tight_outer;pose proof(divisor_rank_cap s);nia.
Qed.
Local Opaque euclid_outer inverse_finish.
Lemma tight_driver_work (s t:state 64 F) r k:mapped s ->installed_full_workspace s ->
evaluate(inverse_driver,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps inverse_driver s=Some k ->
k<=1+tight_outer+finish.
Proof.
intros M I E NT W;rewrite driver_shape in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct(evaluate(euclid_outer,s)) as [[exit|] mid] eqn:Loop.
- injection E as R T;subst r t;destruct(source_work_total statement_steps euclid_outer s) as (j & J).
pose proof(tight_outer_work _ _ _ _ M I Loop NT J);rewrite <-!source_work_unfold,J in W;injection W as <-;change(1+j<=1+tight_outer+finish);lia.
- destruct(source_work_total statement_steps euclid_outer s) as (j & J).
pose proof(tight_outer_work _ _ _ _ M I Loop ltac:(discriminate) J) as Outer.
destruct(source_work_total statement_steps inverse_finish mid) as (h & H).
pose proof(Finish mid r t h
(mapped_preserved _ _ _ _ Loop M) E NT H).
rewrite <-!source_work_unfold,J,H in W;injection W as <-;change(1+(j+h)<=1+tight_outer+finish);lia.
Qed.
Theorem tight_initialized_work (s t:state 64 F) r k:
mapped s ->full_inverse_initialized s ->evaluate(QaFj.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps QaFj.inverse_body s=Some k ->k+1<=start+(1+tight_outer+finish).
Proof.
intros M Init E NT W;exact(observed_cut_price _ _ _ _ start (1+tight_outer+finish) s r t k driver_path Start ltac:(lia)
(fun u P Mu r' t' j=>tight_driver_work u t' r' j Mu (Init u P)) M E NT W).
Qed.
Theorem tight_inverse_work (s t:state 64 F) r k:
mapped s -> evaluate(QaFj.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps QaFj.inverse_body s=Some k ->k+1<=start+(1+tight_outer+finish).
Proof.
intros M E NT W;apply(tight_initialized_work s t r k M);try assumption.
intros u Path;destruct(raw_inverse_workspace s u M Path) as (hp & st & ls & Map & Loc & Bound & Init).
assert(Ptr:has_word st(strlit "r0") hp) by(unfold has_word;rewrite Loc;cbn [raw_bind array_names List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(initialized_base_access st u hp Map Ptr Init) as Dom.
assert(Space:inverse_space hp).
{ split;[exact(proj1(ordinary_cell _ Dom))|split;[rewrite(raw_layout_value hp 6 Dom ltac:(lia)) in Bound;exact Bound|exact(ordinary_aligned_cell hp Dom)]]. }
refine(allocated_full_workspace u hp _ Space (layout_after_initialization st u hp (raw_workspace_layout st hp ls Dom Loc) Init)).
exact(Qab.path_mapped _ _ _ _ Map (path_visits _ _ _ _ _ Init _ _ (reached_root initialized_body st))).
Qed.
End Sharp.
Definition tight_inverse:N:=Eval vm_compute in start_price+(1+tight_outer before_price+finish_price).
Print tight_inverse.
Section Sound.
Context {F:Type}.
Local Opaque modexp_table normal_lookup inverse_state.
Theorem tight_work:@fine_budget F statement_steps (function_body guestFn_fq12_inv) tight_inverse.
Proof.
pose proof(f_equal (fun a=>fst (fst a)) straight_checked) as A;pose proof(f_equal (fun a=>snd (fst a)) straight_checked) as C;pose proof(f_equal snd straight_checked) as D;cbn [fst snd] in A,C,D.
intros s r t k M E Nt W.
pose proof(tight_inverse_work before_price finish_price start_price (open_sound _ _ _ A) (open_sound _ _ _ C) (open_sound _ _ _ D) s t r k M E Nt W) as L.
change(start_price+(1+tight_outer before_price+finish_price)) with tight_inverse in L;lia.
Qed.
End Sound.
End Qc7o.

Module QdLC.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcE QaF QN QT QU QQ QdD Qgw QrC Qa2A QaV0 QhF QrV.
Import QtR QLO QaDx Qayt QcIP.
Import Qc7o.
Open Scope N_scope.

 
Definition few_table:=curve_table |+ (strlit "fq12_inv",tight_inverse).
Lemma few_table_sound {F}:@normal_env F (normal_lookup few_table).
Proof.
assert(D:FLOOKUP guest_table (strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))) by (vm_compute;reflexivity).
exact(put_body_bound _ _ _ _ _ _ curve_table_sound D tight_work).
Qed.
Definition few_rows:list row:=Eval vm_compute in List.fold_left (more_rows few_table) bn_steps ([]:list row).
Lemma few_computed:list_eqb row_eqb (List.fold_left (more_rows few_table) bn_steps []) few_rows=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma few_checked:List.fold_left (more_rows few_table) bn_steps []=few_rows.
Proof. exact(list_same _ row_same _ _ few_computed). Qed.
Theorem few_rows_sound {F}:List.Forall (row_fine F) few_rows.
Proof. exact(eq_ind _ (fun T=>List.Forall (row_fine F) T) (derived_rows few_table bn_steps few_table_sound [] (List.Forall_nil _)) _ few_checked). Qed.
End QdLC.

Module Qb06.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QgH QaF Qg3 QT QN QQ QcE Qq2.
Open Scope N_scope.
Import Qay Qfz QdD.
Import Q0o.
Import QJ.
Import Qmj QaLQ QbyK QaLP Qbu QRZ QbVu QaFj QaDC QaL Qgw Qxh.
Import QbmG QaMn QaM9.
Import QU QaDx QtR QLO Qayt QcIQ.
Local Opaque evaluate guest_table source_work.
Import QaQu Qc7o QdLC.
 
Definition few_pairs:renv:=[(strlit "n_pairs",(0,few_pair_limit))].
Definition few_check_price:N:=7968942534253.
Lemma few_computed:match body_price few_table few_rows 6000 pairing_check few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
 
Lemma body_from_known {F} m T n p l k0 (s:state 64 F):@normal_env F (normal_lookup m) ->List.Forall (row_fine F) T ->
match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->work_at s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l) as [o|] eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite <-C;unfold body_price in B.
exact(proj1 (price_sound _ _ n F (known_ok F m T Env All) (loop_ok F m Env) p s l o M K B r t k E Nt W)).
Qed.
Local Opaque few_table few_rows body_price price.
Theorem few_check_work {F} (s:state 64 F) q:mapped s ->has_word s (strlit "n_pairs") q ->w2n q<=few_pair_limit ->work_at s pairing_check few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn [rassoc] in A;destruct(name_eqb_spec x (strlit "n_pairs")) as [->|];[|discriminate A];injection A as <-.
unfold has_word in Q;rewrite Q in V;injection V as <-;apply inside_of;cbn [fst snd];lia. }
exact(body_from_known few_table few_rows 6000 pairing_check few_pairs few_check_price s few_table_sound few_rows_sound few_computed M K).
Qed.
Definition few_wrapper_price:N:=payment_prefix_cost+statement_steps bind_result+few_check_price+post_check_cost.
Theorem few_wrapper_work {F} root (start s:state 64 F):
reached root start pre_pair s -> mapped s ->
few_debits s ->
work_at s pre_pair few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set (suffix:=statement_steps bind_result+(few_check_price+post_check_cost)).
assert(Suffix:forall u,caller_path checker_binding bind_result u pre_pair s ->mapped u ->work_at u bind_result suffix).
{ intros u Path Mu.
pose proof(path_visits _ _ _ _ _ Path _ _ R) as Bind.
destruct(Inputs u Path) as (charge & paid & Values & Meter & Guard).
destruct Values as (ev & bal & q & rem & C & Ev & G & QR & Fit & Cap).
change(work_at u (DecCall (strlit "res") One (strlit "bn254_pairing_check") check_args post_check)
(statement_steps bind_result+(few_check_price+post_check_cost))).
apply(entry_binding_work _ _ _ _ _ few_check_price post_check_cost _ Mu).
- intros body ls rt Entry.
destruct(few_check_entry _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry) as (-> & Count & Bound).
exact(few_check_work _ q (Mu:mapped (set_locals ls (dec_clock u))) Count Bound).
- exact(@normal_quote_sound F _ scalar_table_sound _ _ post_price). }
pose proof(observed_cut_price _ _ _ _ payment_prefix_cost suffix s r t k checker_cut
(@normal_quote_sound F _ scalar_table_sound _ _ prefix_price)
ltac:(unfold suffix,post_check_cost;lia) Suffix M E NT W).
unfold few_wrapper_price,suffix in *;lia.
Qed.
Theorem few_pairs_work {F} root (start s:state 64 F):reached root start pre_pair s ->mapped s ->frame_values s ->work_at s pre_pair few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M (few_funds_wrapper s M V)). Qed.
End Qb06.

Module QaKX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

 
Local Transparent guest_table guestAst.
Lemma shift_decl:decl_of (strlit "nlz32") [(strlit "x",One)] (function_body guestFn_nlz32) One.
Proof. look_up. Qed.
Lemma big_decl:decl_of (strlit "bn_divmnu") [(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "un",One);(strlit "vn",One)] (function_body guestFn_bn_divmnu) One.
Proof. look_up. Qed.
Local Opaque guest_table guestAst.
Definition down_state (E:env) x c top (l:env) (_:world) (a:N):Prop:=exists i,i<=512 /\l=upd x (ValWord (n2w i)) E /\a+c*i<=top.
Definition down_with (E:env) x y c top (l:env) (_:world) (a:N):Prop:=exists i v,i<=513 /\l=upd x (ValWord (n2w i)) (upd y (ValWord v) E) /\a+c*i<=top.
Definition up_state (E:env) x m c top (l:env) (_:world) (a:N):Prop:=exists i,i<=m /\l=upd x (ValWord (n2w i)) E /\a+c*(m-i)<=top.
Lemma more_left i:i<wrap ->(if word_cmp Lower (n2w 0) (n2w i:word 64) then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<i.
Proof. intros B G;destruct(N.eq_dec i 0) as [->|];[exfalso;apply G;reflexivity|lia]. Qed.
Lemma more_up i m:i<wrap ->m<wrap ->(if word_cmp Lower (n2w i:word 64) (n2w m) then n2w 1 else n2w 0:word 64)<>n2w 0 ->i<m.
Proof. intros A B G;apply word_test in G;cbn [word_cmp] in G;rewrite lower_iff,!small_word in G by assumption;apply N.ltb_lt;exact G. Qed.
Definition up_with (E:env) x y m c top (l:env) (_:world) (a:N):Prop:=exists i v,i<=m /\l=upd x (ValWord (n2w i)) (upd y (ValWord v) E) /\a+c*(m-i)<=top.
Definition trial_state (E:env) top (l:env) (_:world) (a:N):Prop:=exists q r g,w2n q<2^32 /\l=upd (strlit "again") (ValWord (n2w (if g:bool then 1 else 0))) (upd (strlit "rhat") (ValWord r) (upd (strlit "qhat") (ValWord q) E)) /\a+60*(w2n q+(if g then 1 else 0))<=top.
Lemma trial_down (q x y:word 64):(if word_cmp Lower x (q*y)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<w2n q.
Proof.
intro G;apply word_test in G;destruct(N.eq_dec (w2n q) 0) as [Z|];[|lia].
assert(q=n2w 0) as -> by(apply word_eq_w2n;exact Z);cbn [word_cmp] in G.
replace (n2w 0*y)%w with (n2w 0:word 64) in G by(rewrite <-(n2w_w2n y),word_mul_n2w,N.mul_0_l;reflexivity).
rewrite lower_iff in G;apply N.ltb_lt in G;change (w2n (n2w 0:word 64)) with 0 in G;lia.
Qed.
Lemma one_less (q:word 64):0<w2n q ->w2n (q-n2w 1)%w=w2n q-1.
Proof. intro H;rewrite sub_value;change (w2n (n2w 1:word 64)) with 1;lia. Qed.
Ltac parts:=match goal with H:quotient_low ?v |- _=>destruct H as (? & ? & -> & ?) end.
Ltac open_tracked:=match goal with |- tracked _ _ _ _ _ _ _=>refine(conj _ (conj _ _));cbv beta;[try exact I| |] end.
Definition big_round:N:=257698200000.  
Section Size.
Variable width:N.
Hypothesis bound_width:width<=512.
Definition big_price:N:=(width+1)*big_round+250000.
Ltac fin Hx:=try(apply Hx;unfold after,big_price,big_round in *;lia).
Ltac fields:=progress(repeat match goal with |-context[EL ?i (?x::?l)]=>let v:=eval lazy in (EL i (x::l)) in change(EL i (x::l)) with v end);cbv iota beta.
Section Steps.
Variables (T:specs) (d:nat).
Definition kept p e w a kx kb kn kr:Prop:=vc T (goes T d) p e w a kx kb kn kr.
Lemma kept_goes p e w a kx kb kn kr:match p with While _ _=>False|_=>True end ->kept p e w a kx kb kn kr ->goes T (Datatypes.S d) p e w a kx kb kn kr.
Proof. intros N0 H;destruct p;try contradiction N0;exact H. Qed.
Lemma kept_seq p q e w a kx kb kn kr:kept p e w (after a (pcost (Seq p q))) kx kb (fun l w a=>kept q l w a kx kb kn kr) kr ->kept (Seq p q) e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_dec x sh t q e w a kx kb kn kr:kx (after a (pcost (Dec x sh t q))) ->
ev e w t (fun v=>kept q ((x,v)::e) w (after a (pcost (Dec x sh t q))) kx (fun l=>kb (drop_name x l)) (fun l=>kn (drop_name x l)) kr) ->kept (Dec x sh t q) e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_if t p q e w a kx kb kn kr:kx (after a (pcost (If t p q))) ->
ev e w t (fun v=>word_of v (fun c=>(c<>n2w 0 ->kept p e w (after a (pcost (If t p q))) kx kb kn kr) /\(c=n2w 0 ->kept q e w (after a (pcost (If t p q))) kx kb kn kr))) ->kept (If t p q) e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_open p e w a kx kb kn kr:vc T (goes T d) p e w a kx kb kn kr ->kept p e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_turn t q I l w a (kx:N ->Prop) (kn:env ->world ->N ->Prop) kr:kx (after a (pcost (While t q))) ->
ev l w t (fun v=>word_of v (fun c=>(c<>n2w 0 ->kept q l w (after a (pcost (While t q))) kx kn I kr) /\(c=n2w 0 ->kn l w (after a (pcost (While t q)))))) ->turn T (goes T d) t q I l w a kx kn kr.
Proof. exact(fun A B=>conj A B). Qed.
End Steps.
Global Opaque kept.
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,big_round in *;lia|reduce;split;intro G].
Ltac one_step:=lazymatch goal with
| |- goes _ _ (While _ _) _ _ _ _ _ _ _=>fail
| |- goes _ _ _ _ _ _ _ _ _ _=>apply kept_goes;[exact I|]
| |- kept _ _ (While _ _) _ _ _ _ _ _ _=>apply kept_open;cbn [vc]
| |- kept _ _ ?p _ _ _ _ _ _ _=>first[apply kept_seq|apply kept_dec|apply kept_if|apply kept_open];reduce end.
Ltac downs:=match goal with |-context[(n2w ?i-n2w 1)%w]=>rewrite (down_word i) by(unfold wrap;lia) end.
Ltac lwalk:=repeat first[exact I|parts|downs|progress intros|progress values|shifts|fields|open_tracked|unknown|one_step|match goal with |- _ /\ _=>split end].
Lemma span_word m n:n<=m ->m<=512 ->(n2w m-n2w n+n2w 1:word 64)%w=n2w (m-n+1).
Proof. intros A B;apply word_eq_w2n;rewrite sum_value;rewrite ?sub_value;rewrite ?small_word;unfold wrap;try lia;change (w2n (n2w 1:word 64)) with 1;lia. Qed.
Definition big_args (vs:list (panSem.v 64)) (_:world):Prop:=match vs with
[panSem.Val (Word _);panSem.Val (Word _);panSem.Val (Word _);panSem.Val (Word m);panSem.Val (Word _);panSem.Val (Word n);panSem.Val (Word _);panSem.Val (Word _)]=>0<w2n n /\w2n n<=w2n m /\w2n m<=width|_=>False end.
Definition big_table:specs:=[(strlit "div64by32",tracked three_words 4000 (fun _ _ v _=>quotient_low v));(strlit "nlz32",cost_only 200)].
Lemma fixed_low F f n m ps body sh:decl_of f ps body sh ->attempt_fixed_prices f=Some m ->m<=n ->@spec_ok F f (cost_only n).
Proof.
intros D P Le;refine(cost_only_ok F f ps body sh n D _);intros s r t k M E Nt W;pose proof(@attempt_fixed_sound F _ _ _ _ _ D P s r t k M E Nt W);lia.
Qed.
Lemma big_table_ok F:@specs_ok F big_table.
Proof. apply specs_cons;[apply divide_spec|apply specs_cons;[|apply specs_nil]]. apply (fixed_low F _ 200 79 _ _ _ shift_decl);[vm_compute;reflexivity|vm_compute;discriminate]. Qed.
Lemma plus_one i:(n2w i+n2w 1:word 64)%w=n2w (i+1).
Proof. apply word_add_n2w. Qed.
Ltac next_up i:=match goal with |- up_with _ _ _ _ _ _ _ _ _=>exists (i+1);eexists;split;[lia|split;[rewrite (plus_one i);reflexivity|unfold after in *;lia]] end.
Ltac next_down j:=match goal with |- down_with _ _ _ _ _ _ _ _=>exists (j-1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in *;lia]] end.
Lemma next_word l (vs:list (panSem.v 64)):One::l=List.map (shape_of (a:=64)) vs ->exists w r,vs=panSem.Val (Word w)::r /\l=List.map (shape_of (a:=64)) r.
Proof. destruct vs as [|[[w]|fs|n fs] r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Theorem big_spec F:@spec_ok F (strlit "bn_divmnu") (tracked big_args big_price (fun _ _ _ _=>True)).
Proof.
apply(body_ok F big_table 40 _ _ _ _ _ (big_table_ok F) big_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
(change(List.map snd _) with [One;One;One;One;One;One;One;One] in Sh).
(destruct(next_word _ _ Sh) as (q & v1 & -> & S1);destruct(next_word _ _ S1) as (r & v2 & -> & S2);destruct(next_word _ _ S2) as (u & v3 & -> & S3);
destruct(next_word _ _ S3) as (m & v4 & -> & S4);destruct(next_word _ _ S4) as (v & v5 & -> & S5);destruct(next_word _ _ S5) as (n & v6 & -> & S6);
destruct(next_word _ _ S6) as (un & v7 & -> & S7);destruct(next_word _ _ S7) as (vn & v8 & -> & S8)).
destruct v8 as [|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as (N1 & NM & Mx).
assert(Hr':forall v w' k,k<=big_price ->kr v w' k) by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite <-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n) in *;set(mm:=w2n m) in *;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,big_table;cbn [function_body body].
one_step;do 2 (one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (down_with l (strlit "j") (strlit "k") 4100 2200000)) end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a (j & k' & Le & -> & Pay);enter Hx.
+ apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in *;lia]].
+ lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in *;lia.
- lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (down_state l (strlit "i") 100 60000)) end.
{ exists(n-1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
intros l u1 a (i & Le & -> & Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (down_state l (strlit "i") 100 120000)) end.
{ exists(m-1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear i Le a Pay;intros l u2 a (i & Le & -> & Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
rewrite (span_word m n) by(unfold wrap;lia).
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (down_with l (strlit "j") (strlit "i") big_round ((width+1)*big_round+130000))) end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in *;lia]]. }
clear Pay a;intros l u3 a (j & z & Lej & -> & Pay);enter Hx.
+   apply more_left in G;[|unfold wrap;lia].
assert(Room:a+big_round<=(width+1)*big_round+130000) by(unfold big_round in *;lia).
assert(Hx':forall k,k<=a+big_round ->kx k) by(intros;apply Hx;unfold big_price,big_round in *;lia).
lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:clear G;match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (trial_state l (a+257698043000))) end.
1,3:do 2 eexists;exists true;split;[|split;[reflexivity|]];[first[assumption|reflexivity]|];cbv iota;unfold after;
first[change (w2n (n2w 4294967295:word 64)) with 4294967295;lia|match goal with H:w2n ?x<2^32 |-context[w2n ?x]=>change (2^32) with 4294967296 in H;lia end].
all:intros l u4 b (qh & rh & g & Small & -> & Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:try match goal with
| L:(if word_cmp Lower _ (?x*_)%w then _ else _)<>n2w 0 |- trial_state _ _ _ _ _=>apply trial_down in L;pose proof(one_less x L) as Q1;
do 2 eexists;exists true;split;[|split;[reflexivity|]];rewrite Q1;[|unfold after];change (2^32) with 4294967296 in *;cbv iota in *;lia
| |- trial_state _ _ _ _ _=>do 2 eexists;exists false;split;[|split;[reflexivity|]];[assumption|unfold after;cbv iota in *;lia] end.
 
all:assert(Cost':b<=a+257698043000) by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_with l (strlit "i") (strlit "k") n 100 (a+257698100000))) end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c (i1 & k1 & Le1 & -> & Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+257698100000) by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:try(next_down j).
all:match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_with l (strlit "i") (strlit "k") n 100 (a+257698160000))) end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e (i2 & k2 & Le2 & -> & Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in *;lia];try(next_up i2).
all:assert(Cost2':e<=a+257698160000) by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:next_down j.
+ clear G;lwalk;fin Hx.
rewrite (span_word m n) by(unfold wrap;lia).
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (up_state l (strlit "j") 513 60 ((width+1)*big_round+170000))) end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u4 a (j2 & Lj & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (up_state l (strlit "i") n 100 ((width+1)*big_round+230000))) end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u5 a (i2 & Li & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in *;lia.
Qed.

End Size.
End QaKX.

Module QbKB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7.
Import QdD Qgw Qa2A QLO QaRb Q4m Qb0E Qbyk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work modexp_table normal_lookup length_state.

Import QaKX.
Section Narrow.
Variable width:N.
Hypothesis small_width:width<=512.
Definition narrow_length:state2:=take trial_text (modexp_table,[]) (Row 600 "digits_len" [top;(0,width)]).
Definition cost_len:=22*width+7.
Hypothesis table_len:snd narrow_length=[(strlit "digits_len",([top;(0,width)],(cost_len,(0,width))))].
Lemma narrow_good F:good F narrow_length.
Proof. unfold narrow_length;apply take_good;[apply trial_text_ok|apply start_good]. Qed.
Definition mod_table:specs:=[(strlit "digits_len",row_spec [top;(0,width)] cost_len (0,width));(strlit "memcpy",cost_only copy_price);(strlit "memzero",cost_only clear_price);
(strlit "bn_divmnu",tracked (big_args width) (big_price width) (fun _ _ _ _=>True))].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[apply big_spec;exact small_width|apply specs_nil]]]].
- pose proof(proj2 (narrow_good F)) as R;rewrite table_len in R;exact(spec_from_row F _ _ _ _ (List.Forall_inv R)).
- refine(cost_only_ok F _ _ _ _ _ copy_decl _);exact(@modexp_table_sound F _ _ _ _ _ copy_decl (f_equal fst leaves_checked)).
- refine(cost_only_ok F _ _ _ _ _ clear_decl _);exact(@modexp_table_sound F _ _ _ _ _ clear_decl (f_equal snd leaves_checked)).
Qed.
Definition mod_price:N:=(big_price width)+copy_price+clear_price+cost_len+1000.
Definition mod_args:list rng:=[top;(0,width);top;(1,512);top;top;top;top].
Lemma next_word l (vs:list (panSem.v 64)):One::l=List.map (shape_of (a:=64)) vs ->exists w r,vs=panSem.Val (Word w)::r /\l=List.map (shape_of (a:=64)) r.
Proof. destruct vs as [|[[w]|fs|n fs] r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Lemma next_range a A x (r:list (panSem.v 64)):List.Forall2 ranged (a::A) (panSem.Val (Word x)::r) ->inside a (w2n x) /\List.Forall2 ranged A r.
Proof. intro H;inversion H as [|? ? ? ? P Q];split;[exact P|exact Q]. Qed.
Theorem bn_mod_spec F:@spec_ok F (strlit "bn_mod") (row_spec mod_args mod_price top).
Proof.
apply(body_ok F mod_table 40 _ _ _ _ _ (mod_table_ok F) bn_mod_decl eq_refl).
intros vs w kx kr Sh (A & Hx & Hr);unfold mod_args in A.
(change(List.map snd _) with [One;One;One;One;One;One;One;One] in Sh).
(destruct(next_word _ _ Sh) as (u & v1 & -> & S1);destruct(next_word _ _ S1) as (m & v2 & -> & S2);destruct(next_word _ _ S2) as (v & v3 & -> & S3);
destruct(next_word _ _ S3) as (n & v4 & -> & S4);destruct(next_word _ _ S4) as (r & v5 & -> & S5);destruct(next_word _ _ S5) as (q & v6 & -> & S6);
destruct(next_word _ _ S6) as (un & v7 & -> & S7);destruct(next_word _ _ S7) as (vn & v8 & -> & S8)).
destruct v8 as [|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
(destruct(next_range _ _ _ _ A) as [_ A1];destruct(next_range _ _ _ _ A1) as [M1 A2];destruct(next_range _ _ _ _ A2) as [_ A3];destruct(next_range _ _ _ _ A3) as [N1 _];clear A A1 A2 A3).
(apply inside_flat in M1;[|lia];apply inside_flat in N1;[|lia]).
assert(Hr':forall v w' k,k<=mod_price ->kr v w' k) by(intros;apply Hr;[assumption|apply top_all]);clear Hr;rename Hr' into Hr.
unfold guestFn_bn_mod,mod_table;cbn [function_body body].
Ltac guards:=match goal with |- List.Forall2 ranged _ _=>constructor;[apply top_all|constructor;[apply inside_of;cbn [fst snd];lia|constructor]] end.
Ltac pay Hx Hr:=solve[apply Hx;unfold after,mod_price in *;lia|apply Hr;unfold after,mod_price in *;lia].
Ltac value:=match goal with |- shape_of ?v=One ->_=>destruct v as [[?]|?|? ?];intro;[|discriminate|discriminate]
|H:ranged (0,width) (panSem.Val (Word _)) |- _=>apply inside_flat in H;[|lia] end.
(repeat first[pay Hx Hr|guards|value|progress unfold row_spec|progress lwalk]).
 
match goal with L:(if word_cmp Lower ?x n then _ else _)=n2w 0 |- big_args _ _ _=>apply word_test_not in L;cbn [word_cmp] in L;rewrite lower_iff in L;apply N.ltb_ge in L end.
unfold big_args;lia.
Qed.
Definition mod_row:row:=(strlit "bn_mod",(mod_args,(mod_price,top))).
Lemma mod_row_fine F:row_fine F mod_row.
Proof. exact(row_from_spec F _ _ _ _ (bn_mod_spec F)). Qed.

End Narrow.
Print mod_row_fine.
Eval vm_compute in snd(narrow_length 16).
End QbKB.

Module Qa7H.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Lemma mask_value (y:word 64) c k:w2n y<2^32 ->k<=32 ->c=2^32-2^k ->w2n(word_and y (word_and (n2w c) (word_1comp (n2w 0))))=w2n y/2^k*2^k.
Proof.
intros B K ->.
assert(C:N.ldiff (N.ones 32)(N.ones k)=2^32-2^k).
{ rewrite N.ldiff_ones_r,N.shiftr_div_pow2,N.shiftl_mul_pow2,!N.ones_equiv.
assert(P:2^32=2^(32-k)*2^k)by(rewrite <-N.pow_add_r;f_equal;lia).
assert(0<2^k)by(apply N.neq_0_lt_0,N.pow_nonzero;discriminate).
assert(0<2^(32-k))by(apply N.neq_0_lt_0,N.pow_nonzero;discriminate).
assert(D:N.pred(2^32)/2^k=2^(32-k)-1).
{ symmetry;apply(N.div_unique _ _ _(2^k-1));[lia|]. rewrite P;nia. }
rewrite D,N.mul_sub_distr_r,<-P,N.mul_1_l;reflexivity. }
assert(0<2^k)by(apply N.neq_0_lt_0,N.pow_nonzero;discriminate).
assert(S0:w2n(n2w(2^32-2^k):word 64)=2^32-2^k)by(apply small_word;unfold wrap;change(2^32)with 4294967296;lia).
assert(S1:word_and (n2w(2^32-2^k):word 64) (word_1comp (n2w 0))=n2w(2^32-2^k)).
{ unfold word_and at 1;rewrite S0;change(w2n(word_1comp(n2w 0:word 64)))with(N.ones 64);rewrite N.land_ones,N.mod_small;[reflexivity|change(2^64)with 18446744073709551616;change(2^32)with 4294967296;lia]. }
rewrite S1;unfold word_and;rewrite S0,<-C.
assert(L:N.land(w2n y)(N.ldiff(N.ones 32)(N.ones k))=w2n y/2^k*2^k).
{ replace(N.land(w2n y)(N.ldiff(N.ones 32)(N.ones k)))with(N.ldiff(N.land(w2n y)(N.ones 32))(N.ones k)).
- rewrite N.land_ones,N.mod_small by exact B;rewrite N.ldiff_ones_r,N.shiftr_div_pow2,N.shiftl_mul_pow2;reflexivity.
- apply N.bits_inj;intro i;rewrite ?N.ldiff_spec,?N.land_spec,?N.ldiff_spec;destruct(N.testbit(w2n y)i),(N.testbit(N.ones 32)i),(N.testbit(N.ones k)i);reflexivity. }
rewrite L;apply small_word;unfold wrap;pose proof(N.Div0.mul_div_le(w2n y)(2^k));change(2^32)with 4294967296 in B;lia.
Qed.
Lemma mask_low (y:word 64) c k:(if word_cmp Equal (word_and y (word_and (n2w c) (word_1comp (n2w 0)))) (n2w 0) then n2w 1 else n2w 0:word 64)<>n2w 0 ->
c=2^32-2^k ->k<=32 ->w2n y<2^32 ->w2n y<2^k.
Proof.
intros G C K B;apply word_test in G;cbn[word_cmp]in G;apply bool_decide_spec in G;apply(f_equal w2n)in G.
rewrite(mask_value y c k B K C)in G;change(w2n(n2w 0:word 64))with 0 in G.
assert(Z:w2n y/2^k=0)by(apply N.eq_mul_0 in G;destruct G as[G|G];[exact G|exfalso;revert G;apply N.pow_nonzero;discriminate]).
apply N.div_small_iff in Z;[exact Z|apply N.pow_nonzero;discriminate].
Qed.
Lemma mask_high (y:word 64) c k:(if word_cmp Equal (word_and y (word_and (n2w c) (word_1comp (n2w 0)))) (n2w 0) then n2w 1 else n2w 0:word 64)=n2w 0 ->
c=2^32-2^k ->k<=32 ->w2n y<2^32 ->2^k<=w2n y.
Proof.
intros G C K B;apply word_test_not in G;cbn[word_cmp]in G.
destruct(N.le_gt_cases(2^k)(w2n y))as[L|L];[exact L|exfalso].
match type of G with bool_decide ?P=false=>assert(Q:P);[|rewrite(proj2(bool_decide_spec P)Q)in G;discriminate G] end;apply word_eq_w2n.
rewrite(mask_value y c k B K C),N.div_small by exact L;reflexivity.
Qed.
Definition lifts (n s:N):Prop:=2^31<=n*2^s /\n*2^s<2^32 /\s<=31.
Ltac pows:=repeat match goal with
|H:context[2^N.pos ?a] |- _=>let p:=eval vm_compute in(2^N.pos a)in change(2^N.pos a)with p in H
| |- context[2^N.pos ?a]=>let p:=eval vm_compute in(2^N.pos a)in change(2^N.pos a)with p end.
Ltac seen:=match goal with
|B:w2n ?y<2^32,G:(if word_cmp Equal (word_and ?y (word_and (n2w ?c) _)) _ then _ else _)<>_ |- _=>
let k:=eval vm_compute in(N.log2(2^32-c))in let L:=fresh"L"in pose proof(mask_low y c k G ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)B)as L;clear G;
try match goal with H:context[word_lsl y ?s] |- _=>let E:=fresh"E"in let B1:=fresh"B"in pose proof(shift_left_digit y s B ltac:(vm_compute;discriminate))as E;
assert(B1:w2n(word_lsl y s)<2^32)by(rewrite E;clear -L;pows;lia) end
|B:w2n ?y<2^32,G:(if word_cmp Equal (word_and ?y (word_and (n2w ?c) _)) _ then _ else _)=_ |- _=>
let k:=eval vm_compute in(N.log2(2^32-c))in let L:=fresh"L"in pose proof(mask_high y c k G ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)B)as L;clear G end.


Theorem lift_spec F t (P:0<w2n t) (U:w2n t<2^32):
@spec_ok F (strlit "nlz32") (tracked (fun vs _=>vs=[ValWord t]) 200 (fun _ w v w'=>w'=w /\exists s,v=ValWord(n2w s) /\lifts (w2n t) s)).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh (->&Hx&Hr);clear Sh.
unfold guestFn_nlz32;open_step.
all:repeat first[solve[apply Hx;unfold after in *;lia]|progress intros|progress values|
match goal with |- match wordLang.word_sh ast.Lsl ?a (w2n (n2w ?k)) with _=>_ end=>change(wordLang.word_sh ast.Lsl a (w2n(n2w k:word 64)))with(Some(word_lsl a k));cbv iota end|
open_step|match goal with |- _ /\ _=>split end].
all:match goal with |- ?K (panSem.Val(Word ?x)) _ _=>let s:=eval vm_compute in(w2n x)in
apply Hr;[unfold after in *;lia|split;[reflexivity|exists s;split;[vm_compute;reflexivity|]]] end.
all:clear Hx Hr;repeat seen;unfold lifts;pows;repeat match goal with H:w2n(word_lsl _ _)=_ |- _=>rewrite H in * end;split;[|split];lia.
Qed.
End Qa7H.

Module Qbo5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Definition word_pair (vs:list (panSem.v 64)) (_:world):Prop:=match vs with [panSem.Val (Word _);panSem.Val (Word n)]=>w2n n<=512|_=>False end.
Definition count_state (p:word 64) w0 m (l:env) (w:world) (a:N):Prop:=exists i,i<=m /\w=w0 /\
l=[(strlit "p",ValWord p);(strlit "n",ValWord (n2w i))] /\(forall j,i<=j ->j<m ->digit_at w0 p j=n2w 0) /\a+50*i<=25700.
Theorem count_spec F:@spec_ok F (strlit "digits_len") (tracked word_pair 26000 counted).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil len_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite <-(n2w_w2n n) in *;rewrite small_word in * by apply below_wrap;set(m:=w2n n) in *;clearbody m;clear n.
assert(Vm:w2n (n2w m:word 64)=m) by(apply small_word;unfold wrap;lia);cbn [counted] in Hr;rewrite Vm in Hr.
apply(open_loop (count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a (i & Le & -> & -> & Zero & Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(0<i) by(destruct(N.eq_dec i 0) as [->|];[exfalso;apply G;reflexivity|lia]).
rewrite down_word by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
+ apply Hr;[unfold after in *;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[lia|intros _;apply word_test in H1;cbn [word_cmp] in H1;exact(nonzero_seen _ H1)]]]]].
+ exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in *;lia]]]].
intros j A B;destruct(N.eq_dec j (i-1)) as [->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_ |- _=>apply word_test_not in H1;exact(zero_seen _ H1) end.
- assert(i=0) as -> by(destruct(N.eq_dec i 0) as [|D];[assumption|exfalso;apply word_test_not in G;cbn [word_cmp] in G;rewrite lower_iff in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n (n2w 0:word 64)) with 0 in G;lia]).
walk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after in *;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[intros _ j Lt;apply Zero;lia|lia]]]]].
Qed.
End Qbo5.

Module QchV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Definition large (x:word 64):Prop:=2^31<=w2n x /\w2n x<=2^32.
Lemma lifted_top (t b:word 64) s:w2n t<2^32 ->lifts (w2n t) s ->large (masked (word_or (word_lsl t s) (word_or b (n2w 0)))).
Proof.
intros U (A & B & C);unfold large,masked;rewrite low_part.
pose proof(shift_left_digit t s U ltac:(lia))as E.
pose proof(N.mod_lt(w2n(word_or(word_lsl t s)(word_or b(n2w 0))))(2^32)ltac:(discriminate))as Up.
split;[|lia].
set(o:=word_or b(n2w 0));unfold word_or;rewrite E;clearbody o.
assert(V:w2n(n2w(N.lor(w2n t*2^s)(w2n o)):word 64)=N.lor(w2n t*2^s)(w2n o)).
{ apply small_word;unfold wrap;pose proof(below_wrap o)as O;unfold wrap in O.
change 18446744073709551616 with(2^64)in *;apply or_fits;[reflexivity|change(2^64)with 18446744073709551616;change(2^32)with 4294967296 in B;lia|exact O]. }
rewrite V;destruct(N.le_gt_cases(2^31)(N.lor(w2n t*2^s)(w2n o) mod 2^32))as[L|L];[exact L|exfalso].
assert(T:N.testbit(w2n t*2^s)31=true).
{ assert(Q:w2n t*2^s/2^31=1)by(symmetry;apply(N.div_unique _ _ _(w2n t*2^s-2^31));change(2^31)with 2147483648 in *;change(2^32)with 4294967296 in *;lia).
rewrite N.testbit_eqb,Q;reflexivity. }
assert(T2:N.testbit(N.lor(w2n t*2^s)(w2n o) mod 2^32)31=true)by(rewrite N.mod_pow2_bits_low by reflexivity;rewrite N.lor_spec,T;reflexivity).
rewrite N.testbit_eqb,N.div_small in T2 by exact L;discriminate T2.
Qed.
 
Lemma zero_cell p:p=cell p 0.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Definition quick_round:N:=22000.
Definition quick_long:N:=17*quick_round+20000.
Definition top_digit (vs:list (panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with
[panSem.Val (Word _);panSem.Val (Word _);panSem.Val (Word _);panSem.Val (Word m);panSem.Val (Word v);panSem.Val (Word n)]=>
(0<w2n n /\w2n n<=w2n m /\w2n m<=16) /\exists base,wg w (strlit "u256_ws")=Some(ValWord base) /\v=area base 560 /\digit_at w v (w2n n-1)=t|_=>False end.
Definition quick_table t:specs:=[(strlit "div64by32",tracked three_words 4000 (fun _ _ v _=>quotient_low v));
(strlit "nlz32",tracked (fun vs _=>vs=[ValWord t]) 200 (fun _ w v w'=>w'=w /\exists s,v=ValWord(n2w s) /\lifts (w2n t) s))].
Lemma quick_table_ok F t:0<w2n t ->w2n t<2^32 ->@specs_ok F (quick_table t).
Proof. intros P U;apply specs_cons;[apply divide_spec|apply specs_cons;[exact(lift_spec F t P U)|apply specs_nil]]. Qed.
 
Definition shifting (E:env) c top base t n (g:mlstring ->option (panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=n-1 /\l=upd (strlit "i") (ValWord (n2w i)) E /\a+c*i<=top /\wg w=g /\digit_at w (area base 560) (n-1)=t /\(i<n-1 ->large(digit_at w (area base 144) (n-1))).
Definition shifted (E:env) c top m base n (g:mlstring ->option (panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=m /\l=upd (strlit "i") (ValWord (n2w i)) E /\a+c*i<=top /\large(digit_at w (area base 144) (n-1)).
Definition quick_trial (E:env) top (l:env) (_:world) (a:N):Prop:=exists q r (g:bool) c,c<=2 /\c*2^31<=w2n r /\
l=upd (strlit "again") (ValWord (n2w (if g then 1 else 0))) (upd (strlit "rhat") (ValWord r) (upd (strlit "qhat") (ValWord q) E)) /\a+60*((2-c)+(if g then 1 else 0))<=top.
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in *;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in *;lia|reduce;split;intro G].
Ltac next_up i:=match goal with |- up_with _ _ _ _ _ _ _ _ _=>exists (i+1);eexists;split;[lia|split;[rewrite (plus_one i);reflexivity|unfold after in *;lia]] end.
Ltac next_down j:=match goal with |- down_with _ _ _ _ _ _ _ _=>exists (j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in *;lia]] end.
Lemma again_turn (r x:word 64) c:large x ->c<=2 ->c*2^31<=w2n r ->
(if word_cmp Lower r (n2w 4294967296) then n2w 1 else n2w 0:word 64)<>n2w 0 ->c<=1 /\(c+1)*2^31<=w2n (r+x)%w.
Proof.
intros (A & B) C D G;apply word_test in G;cbn[word_cmp]in G;rewrite lower_iff in G;apply N.ltb_lt in G.
change(w2n(n2w 4294967296:word 64))with 4294967296 in G.
rewrite sum_value by(unfold wrap;change(2^32)with 4294967296 in *;lia);change(2^31)with 2147483648 in *;change(2^32)with 4294967296 in *;lia.
Qed.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F (strlit "divmnu") (tracked (fun vs w=>top_digit vs w t) quick_long (fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F (quick_table t) 40 _ _ _ _ _ (quick_table_ok F t Tp Tl) long_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
destruct vs as [|[[q]|?|? ?] [|[[r]|?|? ?] [|[[u]|?|? ?] [|[[m]|?|? ?] [|[[v]|?|? ?] [|[[n]|?|? ?] [|? ?]]]]]]];try discriminate Sh;clear Sh;destruct Few as ((N1 & NM & Mx) & base & Glob & -> & Top).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k) by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite <-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n) in *;set(mm:=w2n m) in *;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_divmnu,quick_table;cbn [function_body body].
one_step;do 2 (one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (down_with l (strlit "j") (strlit "k") 4100 80000)) end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a (j & k' & Le & -> & Pay);enter Hx.
+ apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in *;lia]].
+ lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in *;lia.
- lwalk;fin Hx.
{ change([ValWord(digit_at w (area base 560) (n-1))]=[ValWord t]);rewrite Top;reflexivity. }
rewrite Glob in H,H0;injection H as <-;injection H0 as <-.
match goal with Y:_=w /\exists s,_ |- _=>destruct Y as (->&s&Eq&Lf);injection Eq as -> end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (shifting l 100 3000 base t n (wg w))) end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a (i & Le & -> & Pay & Gu & Tu & Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _ (w2n(n2w s))=Some ?z |- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply left_shift in S1;[subst z|destruct Lf as(_&_&?);lia] end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[exact Gu|split]]]].
- match goal with |- digit_at (stored _ _ ?c) _ _=t=>change(digit_at (stored u1 (cell(area base 144)i)c)(area base 560)(n-1)=t) end;rewrite store_other by(apply cells_distinct;lia);exact Tu.
- intros _;match goal with |- large(digit_at (stored _ _ ?c) _ _)=>change(large(digit_at (stored u1 (cell(area base 144)i)c)(area base 144)(n-1))) end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+ unfold cell;rewrite digit_stored,N.eqb_refl by lia;change(word_at u1(area base 560+n2w(n-1)*n2w 8)%w)with(digit_at u1(area base 560)(n-1));rewrite Tu;exact(lifted_top t _ s Tl Lf).
+ rewrite store_other by(apply cells_distinct;lia);apply Big;lia. }
apply no_more in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (shifted l 100 6000 m base n (wg w))) end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|]]].
match goal with |- large(digit_at (stored (stored _ ?X _) ?Y _) _ _)=>assert(EX:X=cell(area base 144)0)by apply zero_cell;assert(EY:Y=cell(area base 0)m)by reflexivity;rewrite EX,EY end.
rewrite !store_other by(apply cells_distinct;lia);exact Big. }
clear Le a Pay Big;intros l u2 a (i & Le & -> & Pay & Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|]]].
match goal with |- large(digit_at (stored _ _ ?c) _ _)=>change(large(digit_at (stored u2 (cell(area base 0)i)c)(area base 144)(n-1))) end.
rewrite store_other by(apply cells_distinct;lia);exact Big. }
apply no_more in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with |-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv] end.
{ match goal with |- large(word_at (stored _ ?X ?c) _)=>assert(EX:X=cell(area base 0)0)by apply zero_cell;rewrite EX;change(large(digit_at (stored u2 (cell(area base 0)0) c)(area base 144)(n-1))) end.
rewrite store_other by(apply cells_distinct;lia);exact Big. }
rewrite (span_word m n) by(unfold wrap;lia).
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (down_with l (strlit "j") (strlit "i") quick_round (17*quick_round+8000))) end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in *;lia]]. }
clear Pay a;intros l u3 a (j & z & Lej & -> & Pay);enter Hx.
+   apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=17*quick_round+8000) by(unfold quick_round in *;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k) by(intros;apply Hx;unfold quick_long,quick_round in *;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:clear G;match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (quick_trial l (a+6000))) end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b (qh & rh & g & tc & Tc & Low & -> & Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try match goal with
| L:(if word_cmp Lower ?r (n2w 4294967296) then _ else _)<>n2w 0,L2:(if word_cmp Lower _ (?x*_)%w then _ else _)<>n2w 0 |- quick_trial _ _ _ _ _=>
destruct(again_turn r vtop tc Bv Tc Low L)as(T1&T2);
do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in *;lia]]]
| |- quick_trial _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in *;lia]]] end.
 
all:assert(Cost':b<=a+6000) by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_with l (strlit "i") (strlit "k") n 100 (a+9000))) end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c (i1 & k1 & Le1 & -> & Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+9000) by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try(next_down j).
all:match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_with l (strlit "i") (strlit "k") n 100 (a+12000))) end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e (i2 & k2 & Le2 & -> & Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia];try(next_up i2).
all:assert(Cost2':e<=a+12000) by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:next_down j.
+ clear G;lwalk;fin Hx.
rewrite (span_word m n) by(unfold wrap;lia).
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (up_state l (strlit "j") 17 60 (17*quick_round+10000))) end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u4 a (j2 & Lj & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (up_state l (strlit "i") n 100 (17*quick_round+14000))) end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u5 a (i2 & Li & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in *;lia.
Qed.
End QchV.

Module QbjT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QchV.





Lemma own_digit w p i c:digit_at (stored w (cell p i) c) p i=c.
Proof. unfold cell,digit_at,word_at,stored;cbn [wm];destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma other_digit p i j:i<=512 ->j<=512 ->i<>j ->cell p i<>cell p j.
Proof.
intros A B H E;unfold cell in E;rewrite !word_mul_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n) in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Definition quick_round:N:=170000.
Definition quick_long:N:=513*quick_round+250000.
Definition top_digit (vs:list (panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with
[panSem.Val (Word _);panSem.Val (Word _);panSem.Val (Word _);panSem.Val (Word m);panSem.Val (Word v);panSem.Val (Word n);panSem.Val (Word un);panSem.Val (Word vn)]=>
(0<w2n n /\w2n n<=w2n m /\w2n m<=512) /\digit_at w v (w2n n-1)=t /\
(forall i,i<w2n n ->cell vn i<>cell v (w2n n-1)) /\
(forall i,i<=w2n m ->cell un i<>cell vn (w2n n-1))|_=>False end.
 
Definition shifting (E:env) c top v vn t n (g:mlstring ->option (panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=n-1 /\l=upd (strlit "i") (ValWord (n2w i)) E /\a+c*i<=top /\wg w=g /\digit_at w v (n-1)=t /\(i<n-1 ->large(digit_at w vn (n-1))).
Definition shifted (E:env) c top m vn n (g:mlstring ->option (panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=m /\l=upd (strlit "i") (ValWord (n2w i)) E /\a+c*i<=top /\large(digit_at w vn (n-1)).
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in *;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in *;lia|reduce;split;intro G].
Ltac next_up i:=match goal with |- up_with _ _ _ _ _ _ _ _ _=>exists (i+1);eexists;split;[lia|split;[rewrite (plus_one i);reflexivity|unfold after in *;lia]] end.
Ltac next_down j:=match goal with |- QaKX.down_with _ _ _ _ _ _ _ _=>exists (j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in *;lia]] end.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F (strlit "bn_divmnu") (tracked (fun vs w=>top_digit vs w t) quick_long (fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F (quick_table t) 40 _ _ _ _ _ (quick_table_ok F t Tp Tl) QaKX.big_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
(change(List.map snd _) with [One;One;One;One;One;One;One;One] in Sh).
(destruct(QaKX.next_word _ _ Sh) as (q & v1 & -> & S1);destruct(QaKX.next_word _ _ S1) as (r & v2 & -> & S2);destruct(QaKX.next_word _ _ S2) as (u & v3 & -> & S3);
destruct(QaKX.next_word _ _ S3) as (m & v4 & -> & S4);destruct(QaKX.next_word _ _ S4) as (v & v5 & -> & S5);destruct(QaKX.next_word _ _ S5) as (n & v6 & -> & S6);
destruct(QaKX.next_word _ _ S6) as (un & v7 & -> & S7);destruct(QaKX.next_word _ _ S7) as (vn & v8 & -> & S8)).
destruct v8 as [|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as ((N1 & NM & Mx) & Top & ApartV & ApartU).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k) by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite <-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n) in *;set(mm:=w2n m) in *;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,quick_table;cbn [function_body body].
one_step;do 2 (one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (QaKX.down_with l (strlit "j") (strlit "k") 4100 2200000)) end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a (j & k' & Le & -> & Pay);enter Hx.
+ apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in *;lia]].
+ lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in *;lia.
- lwalk;fin Hx.
{ change([ValWord(digit_at w v (n-1))]=[ValWord t]);rewrite Top;reflexivity. }
match goal with Y:_=w /\exists s,_ |- _=>destruct Y as (->&s&Eq&Lf);injection Eq as -> end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (shifting l 100 60000 v vn t n (wg w))) end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a (i & Le & -> & Pay & Gu & Tu & Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _ (w2n(n2w s))=Some ?z |- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply left_shift in S1;[subst z|destruct Lf as(_&_&?);lia] end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[exact Gu|split]]]].
- match goal with |- digit_at (stored _ _ ?c) _ _=t=>change(digit_at (stored u1 (cell vn i)c) v (n-1)=t) end;rewrite store_other by(apply ApartV;lia);exact Tu.
- intros _;match goal with |- large(digit_at (stored _ _ ?c) _ _)=>change(large(digit_at (stored u1 (cell vn i)c) vn (n-1))) end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+ rewrite own_digit;change(word_at u1(v+n2w(n-1)*n2w 8)%w)with(digit_at u1 v (n-1));rewrite Tu;exact(lifted_top t _ s Tl Lf).
+ rewrite store_other by(apply other_digit;lia);apply Big;lia. }
apply no_more in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (shifted l 100 120000 m vn n (wg w))) end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|]]].
match goal with |- large(digit_at (stored (stored _ ?X _) ?Y _) _ _)=>assert(EX:X=cell vn 0)by apply zero_cell;assert(EY:Y=cell un m)by reflexivity;rewrite EX at 1;rewrite EY end.
rewrite store_other by(apply ApartU;lia). rewrite store_other by(apply other_digit;lia). exact Big. }
clear Le a Pay Big;intros l u2 a (i & Le & -> & Pay & Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|]]].
match goal with |- large(digit_at (stored _ _ ?c) _ _)=>change(large(digit_at (stored u2 (cell un i)c) vn (n-1))) end.
rewrite store_other by(apply ApartU;lia);exact Big. }
apply no_more in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with |-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv] end.
{ match goal with |- large(word_at (stored _ ?X ?c) _)=>assert(EX:X=cell un 0)by apply zero_cell;rewrite EX at 1;change(large(digit_at (stored u2 (cell un 0) c) vn (n-1))) end.
rewrite store_other by(apply ApartU;lia);exact Big. }
rewrite ((QaKX.span_word 512 (N.le_refl 512)) m n) by(unfold wrap;lia).
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (QaKX.down_with l (strlit "j") (strlit "i") quick_round (513*quick_round+130000))) end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in *;lia]]. }
clear Pay a;intros l u3 a (j & z & Lej & -> & Pay);enter Hx.
+   apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=513*quick_round+130000) by(unfold quick_round in *;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k) by(intros;apply Hx;unfold quick_long,quick_round in *;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:clear G;match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (quick_trial l (a+6000))) end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b (qh & rh & g & tc & Tc & Low & -> & Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try match goal with
| L:(if word_cmp Lower ?r (n2w 4294967296) then _ else _)<>n2w 0,L2:(if word_cmp Lower _ (?x*_)%w then _ else _)<>n2w 0 |- quick_trial _ _ _ _ _=>
destruct(again_turn r vtop tc Bv Tc Low L)as(T1&T2);
do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in *;lia]]]
| |- quick_trial _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in *;lia]]] end.
 
all:assert(Cost':b<=a+6000) by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_with l (strlit "i") (strlit "k") n 100 (a+70000))) end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c (i1 & k1 & Le1 & -> & Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+70000) by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try(next_down j).
all:match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_with l (strlit "i") (strlit "k") n 100 (a+140000))) end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e (i2 & k2 & Le2 & -> & Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia];try(next_up i2).
all:assert(Cost2':e<=a+140000) by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:next_down j.
+ clear G;lwalk;fin Hx.
rewrite ((QaKX.span_word 512 (N.le_refl 512)) m n) by(unfold wrap;lia).
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (up_state l (strlit "j") 513 60 (513*quick_round+170000))) end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u4 a (j2 & Lj & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (up_state l (strlit "i") n 100 (513*quick_round+230000))) end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u5 a (i2 & Li & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in *;lia.
Qed.
End QbjT.

Module Qbyr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Definition short (vs:list(panSem.v 64)) (_:world):Prop:=last_word vs<=4096.
Definition bounded_move:=tracked short 51000 (fun _ _ _ _=>True).
Lemma move_spec F f b r P:r<=96 -> b<=38 ->
@spec_ok F f (guarded fits (fun vs=>scan_steps b r (last_word vs)) P) ->
@spec_ok F f bounded_move.
Proof.
intros R B H ps p sh D s w vs kx kr M W L S (A & X & Y).
unfold short in A.
assert(C:scan_steps b r (last_word vs)<=51000).
{ unfold scan_steps;pose proof(N.mod_lt (last_word vs) 8 ltac:(discriminate)).
refine(N.le_trans _ (38+96*(last_word vs/8+last_word vs mod 8)) _ _ _);[apply N.add_le_mono;[exact B|apply N.mul_le_mono_r;exact R]|lia]. }
refine(H ps p sh D s w vs kx kr M W L S (conj _ (conj _ _))).
- unfold fits,wrap;lia.
- intros;apply X;lia.
- intros;apply Y;[lia|exact I].
Qed.
Definition fast_table t:specs:=[(strlit "digits_len",tracked word_pair 26000 counted);
(strlit "memcpy",bounded_move);(strlit "memzero",bounded_move);
(strlit "bn_divmnu",tracked (fun vs w=>top_digit vs w t) quick_long (fun _ _ _ _=>True))].
Lemma fast_table_ok F t:0<w2n t ->w2n t<2^32 ->@specs_ok F (fast_table t).
Proof.
intros A B;apply specs_cons;[apply count_spec|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[exact(quick_spec F t A B)|apply specs_nil]]]].
- exact(move_spec F _ 38 96 _ (N.le_refl _) (N.le_refl _) (memcpy_source F)).
- exact(move_spec F _ 36 65 _ ltac:(discriminate) ltac:(discriminate) (memzero_spec F)).
Qed.
End Qbyr.

Module QbKC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Definition mod_ready (vs:list (panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with
[panSem.Val (Word _);panSem.Val (Word m);panSem.Val (Word v);panSem.Val (Word n);panSem.Val (Word _);panSem.Val (Word _);panSem.Val (Word un);panSem.Val (Word vn)]=>
(0<w2n n /\ w2n n<=512 /\ w2n m<=512) /\digit_at w v (w2n n-1)=t /\
(forall i,i<w2n n ->cell vn i<>cell v (w2n n-1)) /\
(forall i,i<=w2n m ->cell un i<>cell vn (w2n n-1))|_=>False end.
Definition fast_price:=quick_long+130000.
Theorem fast_mod F t:0<w2n t ->w2n t<2^32 ->@spec_ok F (strlit "bn_mod") (tracked (fun vs w=>mod_ready vs w t) fast_price (fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F (fast_table t) 40 _ _ _ _ _ (fast_table_ok F t Tp Tl) Qbyk.bn_mod_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).

(change(List.map snd _) with [One;One;One;One;One;One;One;One] in Sh).
(destruct(QaKX.next_word _ _ Sh) as (u & v1 & -> & S1);destruct(QaKX.next_word _ _ S1) as (m & v2 & -> & S2);destruct(QaKX.next_word _ _ S2) as (v & v3 & -> & S3);
destruct(QaKX.next_word _ _ S3) as (n & v4 & -> & S4);destruct(QaKX.next_word _ _ S4) as (r & v5 & -> & S5);destruct(QaKX.next_word _ _ S5) as (q & v6 & -> & S6);
destruct(QaKX.next_word _ _ S6) as (un & v7 & -> & S7);destruct(QaKX.next_word _ _ S7) as (vn & v8 & -> & S8)).
destruct v8 as [|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as ((N1 & NM & Mx) & Top & ApartV & ApartU).

unfold guestFn_bn_mod,fast_table,bounded_move;cbn [function_body body].
Ltac settle Hx Hr:=solve[apply Hx;unfold after,fast_price in *;lia|apply Hr;[unfold after,fast_price in *;lia|exact I]].
lwalk;try (settle Hx Hr).
- exact Mx.
- apply word_test in H1;cbn [word_cmp] in H1;rewrite lower_iff in H1;apply N.ltb_lt in H1.
change(w2n (w0*n2w 8:word 64)%w<=4096).
rewrite <-(n2w_w2n w0),word_mul_n2w,small_word by(unfold wrap;lia);lia.
- apply word_test in H1;cbn [word_cmp] in H1;rewrite lower_iff in H1;apply N.ltb_lt in H1.
change(w2n ((n-w0)*n2w 8:word 64)%w<=4096).
rewrite <-(n2w_w2n (n-w0)%w),word_mul_n2w,sub_value by lia;rewrite small_word by(unfold wrap;lia);lia.
- apply word_test_not in H1;cbn [word_cmp] in H1;rewrite lower_iff in H1;apply N.ltb_ge in H1.
destruct H0 as (-> & j & E & Le & _);injection E as ->.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
Qed.
End QbKC.

Module QbKD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.


Definition rooms (a:word 64) H (vs:list(panSem.v 64)):Prop:=match vs with
[panSem.Val (Word q);panSem.Val (Word r);_;panSem.Val (Word m);_;panSem.Val (Word n);panSem.Val (Word un);panSem.Val (Word vn)]=>
QaC6.apart_span a H q (8*w2n m) /\ QaC6.apart_span a H r (8*w2n n) /\
QaC6.apart_span a H un (8*w2n m+8) /\ QaC6.apart_span a H vn (8*w2n n)
|_=>False end.
Theorem protected_quick F t a H:0<w2n t ->w2n t<2^32 -> H<dimword 64 ->
@spec_ok F (strlit "bn_divmnu") (tracked (fun vs w=>top_digit vs w t /\ rooms a H vs) quick_long (fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd ps p sh D s w vs kx kr M W L Sh ((Few & Space)& Hx & Hr) res u k E Nt K.
pose proof(quick_spec F t Tp Tl ps p sh D s w vs kx
(fun v _ j=>j<=quick_long) M W L Sh (conj Few (conj Hx (fun _ _ _ B _=>B))) res u k E Nt K)as P.
destruct res as [[]|];try exact P.
destruct P as(w' & W' & C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof QaKX.big_decl as B;unfold decl_of in B;rewrite B in D;injection D as <- <- <-.

(change(List.map snd _) with [One;One;One;One;One;One;One;One] in Sh).
(destruct(QaKX.next_word _ _ Sh) as (q & v1 & -> & S1);destruct(QaKX.next_word _ _ S1) as (r & v2 & -> & S2);destruct(QaKX.next_word _ _ S2) as (src & v3 & -> & S3);
destruct(QaKX.next_word _ _ S3) as (m & v4 & -> & S4);destruct(QaKX.next_word _ _ S4) as (divisor & v5 & -> & S5);destruct(QaKX.next_word _ _ S5) as (n & v6 & -> & S6);
destruct(QaKX.next_word _ _ S6) as (un & v7 & -> & S7);destruct(QaKX.next_word _ _ S7) as (vn & v8 & -> & S8)).
destruct v8 as [|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.

destruct Few as ((N1 & NM & Mx)&_);destruct Space as(Q&R&U&V).
rewrite <-(proj1 W'),<-(proj1 W).
refine(QcQ3.division_preserves_apart s u a _ H (proj1 M) Hd _ E).
refine(QcQ4.division_rooms_apart a s H (ValWord q) (ValWord r) m n (ValWord un) (ValWord vn) (proj1 M) Hd _ _ _ _ _ _ NM ltac:(lia) _ _ _ _ _).
all:try (rewrite L;reflexivity).
all:try lia.
all:intros z Eq;injection Eq as <-;assumption.
Qed.
End QbKD.

Module QbKE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.



Definition older_move a H:=tracked (fun vs w=>short vs w /\ match vs with panSem.Val(Word p)::_=>QaC6.apart_span a H p (last_word vs)|_=>False end) 51000 (fun _ w _ w'=>wm w' a=wm w a).
Lemma memcpy_older F a H:H<dimword 64 ->@spec_ok F (strlit "memcpy") (older_move a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh ((Short & Space)& Hx & Hr) res u k E Nt K.
pose proof(move_spec F _ 38 96 _ ltac:(vm_compute;congruence) ltac:(vm_compute;congruence) (memcpy_source F) ps p sh D s w vs kx
(fun v _ j=>j<=51000) M W L Sh (conj Short (conj Hx (fun _ _ _ B _=>B))) res u k E Nt K)as P.
destruct res as [[]|];try exact P.
destruct P as(w' & W' & C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbo.checked_fun_lookup _ _ _ _ D)as Ch.
pose proof Qbyk.copy_decl as B;unfold decl_of in B;rewrite B in D;injection D as <- <- <-.
destruct vs as [|[[dst]|?|? ?] [|[[src]|?|? ?] [|[[len]|?|? ?] [|? ?]]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QaC6.apart_span a H dst (w2n len))in Space;unfold QaC6.apart_span in Space.
rewrite <-(proj1 W'),<-(proj1 W).
refine(Qbo.run_memory_cell _ s a (proj1 M) _ (_,s) ltac:(constructor) Ch _ _ E).
refine(QXP.memcpy_separate_range s dst (w2n len) a _ _ _ _ _).
- unfold has_word;rewrite L;reflexivity.
- unfold has_word;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
Lemma memzero_older F a H:H<dimword 64 ->@spec_ok F (strlit "memzero") (older_move a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh ((Short & Space)& Hx & Hr) res u k E Nt K.
pose proof(move_spec F _ 36 65 _ ltac:(vm_compute;congruence) ltac:(vm_compute;congruence) (memzero_spec F) ps p sh D s w vs kx
(fun v _ j=>j<=51000) M W L Sh (conj Short (conj Hx (fun _ _ _ B _=>B))) res u k E Nt K)as P.
destruct res as [[]|];try exact P.
destruct P as(w' & W' & C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbo.checked_fun_lookup _ _ _ _ D)as Ch.
pose proof Qbyk.clear_decl as B;unfold decl_of in B;rewrite B in D;injection D as <- <- <-.
destruct vs as [|[[dst]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QaC6.apart_span a H dst (w2n len))in Space;unfold QaC6.apart_span in Space.
rewrite <-(proj1 W'),<-(proj1 W).
refine(Qbo.run_memory_cell _ s a (proj1 M) _ (_,s) ltac:(constructor) Ch _ _ E).
refine(QalI.memzero_separate_range s dst (w2n len) a _ _ _ _ _).
- unfold has_word;rewrite L;reflexivity.
- unfold has_word;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
End QbKE.

Module QbPo.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Definition kept_table t a H:specs:=[(strlit "digits_len",tracked word_pair 26000 counted);
(strlit "memcpy",older_move a H);(strlit "memzero",older_move a H);
(strlit "bn_divmnu",tracked (fun vs w=>top_digit vs w t /\ rooms a H vs) quick_long (fun _ w _ w'=>wm w' a=wm w a))].
Lemma kept_table_ok F t a H:0<w2n t ->w2n t<2^32 -> H<dimword 64 ->@specs_ok F (kept_table t a H).
Proof.
intros A B Hd;apply specs_cons;[apply count_spec|apply specs_cons;[exact(memcpy_older F a H Hd)|apply specs_cons;[exact(memzero_older F a H Hd)|apply specs_cons;[exact(protected_quick F t a H A B Hd)|apply specs_nil]]]].
Qed.
Definition mod_rooms a H (vs:list(panSem.v 64)):=match vs with
[u;m;v;n;r;q;un;vn]=>rooms a H [q;r;u;m;v;n;un;vn]|_=>False end.
Theorem kept_mod F t a cap:0<w2n t ->w2n t<2^32 -> cap<dimword 64 ->@spec_ok F (strlit "bn_mod")
(tracked (fun vs w=>mod_ready vs w t /\ mod_rooms a cap vs) fast_price (fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd;apply(body_ok F (kept_table t a cap) 40 _ _ _ _ _ (kept_table_ok F t a cap Tp Tl Hd) Qbyk.bn_mod_decl eq_refl).
intros vs w kx kr Sh ((Few & Space)& Hx & Hr).


(change(List.map snd _) with [One;One;One;One;One;One;One;One] in Sh).
(destruct(QaKX.next_word _ _ Sh) as (u & v1 & -> & S1);destruct(QaKX.next_word _ _ S1) as (m & v2 & -> & S2);destruct(QaKX.next_word _ _ S2) as (v & v3 & -> & S3);
destruct(QaKX.next_word _ _ S3) as (n & v4 & -> & S4);destruct(QaKX.next_word _ _ S4) as (r & v5 & -> & S5);destruct(QaKX.next_word _ _ S5) as (q & v6 & -> & S6);
destruct(QaKX.next_word _ _ S6) as (un & v7 & -> & S7);destruct(QaKX.next_word _ _ S7) as (vn & v8 & -> & S8)).
destruct v8 as [|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as ((N1 & NM & Mx) & Top & ApartV & ApartU).


destruct Space as(Q & R & U & V).
unfold guestFn_bn_mod,kept_table,older_move;cbn [function_body body].
Ltac settle_frame Hx Hr:=solve[apply Hx;unfold after,fast_price in *;lia|apply Hr;[unfold after,fast_price in *;lia|congruence]].
lwalk;try (settle_frame Hx Hr).
all:try exact Mx.
all:destruct H0 as (-> & j & E & Le & _);injection E as ->.
all:try (settle_frame Hx Hr).
1-4:apply word_test in H1;cbn [word_cmp] in H1;rewrite lower_iff in H1;apply N.ltb_lt in H1;
rewrite small_word in H1 by(unfold wrap;lia);
assert(P:w2n(n2w j*n2w 8:word 64)%w=j*8) by(rewrite word_mul_n2w,small_word by(unfold wrap;lia);reflexivity);
assert(T:w2n((n-n2w j)*n2w 8:word 64)%w=(w2n n-j)*8) by
(rewrite <-(n2w_w2n (n-n2w j)%w),word_mul_n2w,sub_value,?small_word;unfold wrap in *;try lia;rewrite ?small_word by(unfold wrap;lia);lia).
- change(w2n(n2w j*n2w 8:word 64)%w<=4096);lia.
- change(QaC6.apart_span a cap r (w2n(n2w j*n2w 8:word 64)%w));unfold QaC6.apart_span in *;lia.
- change(w2n((n-n2w j)*n2w 8:word 64)%w<=4096);lia.
- change(QaC6.apart_span a cap (r+n2w j*n2w 8)%w (w2n((n-n2w j)*n2w 8:word 64)%w)).
unfold QaC6.apart_span in *;rewrite sum_value;unfold wrap in *;change(dimword 64)with 18446744073709551616 in Hd;lia.
- apply word_test_not in H1;cbn [word_cmp] in H1;rewrite lower_iff in H1;apply N.ltb_ge in H1.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
- cbn[rooms];rewrite small_word by(unfold wrap;lia);unfold QaC6.apart_span in *;intuition lia.
Qed.
End QbPo.

Module Qbys.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Local Transparent guest_table guestAst.
Lemma mul_decl:decl_of (strlit "bn_mul") [(strlit "a",One);(strlit "na",One);(strlit "b",One);(strlit "nb",One);(strlit "out",One)] (function_body guestFn_bn_mul) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition mul_inputs x (vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word na);_;panSem.Val(Word nb);panSem.Val(Word dst)]=>w2n na<=256 /\w2n nb<=256 /\
(forall i,i<w2n na+w2n nb ->cell dst i<>x)
|_=>False end.
Definition outer_mul x w E n step cap (l:env) (u:world) k:Prop:=
up_state E (strlit "i") n step cap l u k /\wm u x=wm w x.
Definition inner_mul x w E n step cap (l:env) (u:world) k:Prop:=
up_with E (strlit "j") (strlit "carry") n step cap l u k /\wm u x=wm w x.
Lemma next_cell p i j:(cell p i+n2w j*n2w 8)%w=cell p (i+j).
Proof. unfold cell;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,N.mul_add_distr_r;reflexivity. Qed.
Lemma store_away x w p c:p<>x ->wm (stored w p c) x=wm w x.
Proof. unfold stored;cbn [wm];destruct(decide _);congruence. Qed.
Definition mul_cost:N:=5300000.
Theorem mul_kept F x:@spec_ok F (strlit "bn_mul") (tracked (mul_inputs x) mul_cost (fun _ w _ u=>wm u x=wm w x)).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil mul_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[a]|?|? ?] [|[[na]|?|? ?] [|[[b]|?|? ?] [|[[nb]|?|? ?] [|[[dst]|?|? ?] [|? ?]]]]]];try discriminate Sh;clear Sh;destruct Few as(A & B & Away).
rewrite <-(n2w_w2n na),<-(n2w_w2n nb);set(m:=w2n na) in *;set(n:=w2n nb) in *;clearbody m n;clear na nb.
unfold guestFn_bn_mul;cbn[function_body body];unfold mul_cost in *.
Ltac spend X:=try solve[apply X;unfold after in *;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (outer_mul x w l (m+n) 70 40000)) end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after;lia]]|reflexivity]. }
intros l u k ((i & Le & -> & Pay) & Same);iterate X.
- rewrite word_add_n2w in G;apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X. split.
+ exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
+ rewrite store_away;[exact Same|apply Away;lia].
- clear G;lwalk;spend X.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (outer_mul x w l m 20000 5200000)) end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after in *;lia]]|assumption]. }
clear i Le k Pay Same;intros l u1 k ((i & Le & -> & Pay)&Same);iterate X.
+ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (inner_mul x w l n 70 (k+19000))) end.
{ split;[exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]]|assumption]. }
intros l u2 h ((j & cr & Lj & -> & P)&S);rename G into Less;iterate X.
* apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;spend X. split.
-- exists(j+1);eexists;split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
-- rewrite store_away;[exact S|unfold cell in *;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite <-N.mul_add_distr_r;rewrite <-word_mul_n2w;apply Away;lia].
* lwalk;spend X. split.
-- exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
-- rewrite store_away;[exact S|unfold cell in *;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite <-N.mul_add_distr_r;rewrite <-word_mul_n2w;apply Away;lia].
+ lwalk;spend X;apply R;[unfold after in *;lia|exact Same].
Qed.
End Qbys.

Module QbUY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.

Definition mul_choice:spec:=fun vs w kx kr=>exists a,tracked (mul_inputs a) mul_cost (fun _ w _ u=>wm u a=wm w a) vs w kx kr.
Definition mod_choice cap:spec:=fun vs w kx kr=>exists t a,0<w2n t /\ w2n t<2^32 /\
tracked (fun vs w=>mod_ready vs w t /\ mod_rooms a cap vs) fast_price (fun _ w _ w'=>wm w' a=wm w a) vs w kx kr.
Definition bit_table H:specs:=[(strlit "bn_mul",mul_choice);(strlit "bn_mod",mod_choice H)].
Lemma bit_table_ok F H:H<dimword 64 ->@specs_ok F (bit_table H).
Proof.
intros Hd;apply specs_cons;[|apply specs_cons;[|apply specs_nil]].
- intros ps p sh D s w vs kx kr M W L Sh (a&Spec);exact(mul_kept F a ps p sh D s w vs kx kr M W L Sh Spec).
- intros ps p sh D s w vs kx kr M W L Sh (t&a&Lo&Hi&Spec);exact(kept_mod F t a H Lo Hi Hd ps p sh D s w vs kx kr M W L Sh Spec).
Qed.
Fixpoint loops_of (p:prog 64):list(prog 64):=match p with
|While _ _=>[p]|Seq a b|If _ a b=>List.app (loops_of a) (loops_of b)
|Dec _ _ _ q|DecCall _ _ _ _ q=>loops_of q|_=>[] end.
Definition bit_loop:=List.hd panLang.Skip (loops_of (function_body guestFn_modexp)).
Section Bits.
Variables (vn un q prod r base bd big nbd n md nmd mark bp blen ep elen mp mlen out:word 64).
Definition bit_env i:env:=[(strlit "t",ValWord(n2w i));(strlit "vn",ValWord vn);(strlit "un",ValWord un);(strlit "q",ValWord q);(strlit "prod",ValWord prod);(strlit "r",ValWord r);(strlit "base",ValWord base);(strlit "bd",ValWord bd);(strlit "big",ValWord big);(strlit "nbd",ValWord nbd);(strlit "n",ValWord n);(strlit "md",ValWord md);(strlit "nmd",ValWord nmd);(strlit "mark",ValWord mark);(strlit "bp",ValWord bp);(strlit "blen",ValWord blen);(strlit "ep",ValWord ep);(strlit "elen",ValWord elen);(strlit "mp",ValWord mp);(strlit "mlen",ValWord mlen);(strlit "out",ValWord out)].
Definition x:=cell md (w2n n-1).
Definition args:=[ValWord prod;ValWord (n2w 2*n)%w;ValWord md;ValWord n;ValWord r;ValWord q;ValWord un;ValWord vn].
Variable cap:N.
Variable t:word 64.
Definition bit_inv bound (l:env) (w:world) k:Prop:=exists i,i<=8192 /\l=bit_env i /\word_at w x=t /\k+186000000*i<=bound.
Lemma bit_runs w j k d tail (kx:N->Prop) kb kn kr:
0<w2n t ->w2n t<2^32 ->w2n n<=256 ->(forall i,i<w2n n+w2n n ->cell prod i<>x) ->
mod_ready args w t ->mod_rooms x cap args ->j<=8192 ->
(forall a,a<=k+186000000*j+100 ->kx a) ->
(forall u a,word_at u x=t ->a<=k+186000000*j+100 ->kn (bit_env 0) u a) ->
goes (List.app (bit_table cap) tail) (Datatypes.S d) bit_loop (bit_env j) w k kx kb kn kr.
Proof.
intros Lo Hi Np Dis Ready Rooms J X Done.
destruct Ready as(Sizes & Top & A & B).
change(word_at w x=t)in Top.
unfold bit_loop;cbn [function_body guestFn_modexp body loops_of List.app List.hd bit_table].
apply(open_loop (bit_inv (k+186000000*j))).
{ exists j;repeat split;try assumption;lia. }
intros l u a (i & Li & -> & U & Pay).
unfold bit_env;apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply X;unfold after;lia|reduce;split;intro G].
- rewrite QaYv.small_less in G by lia.
assert(0<i)by(destruct i;[exfalso;apply G;reflexivity|lia]).
repeat first [progress lwalk|match goal with
| |- mul_choice _ _ _ _=>exists x
| |- mod_choice _ _ _ _ _=>exists t,x;split;[exact Lo|split;[exact Hi|]]
end];try solve[apply X;unfold after,fast_price,quick_long,quick_round,mul_cost in *;lia].
all:try exact Rooms.
all:try solve[exact(conj Np (conj Np Dis))].
Ltac reload x U:=unfold word_at;repeat match goal with H:wm ?a x=wm ?b x |- context[wm ?a x]=>rewrite H end;exact U.
all:try solve[refine(conj Sizes (conj _ (conj A B)));match goal with |- digit_at ?u _ _=_=>change(word_at u x=t) end;reload x U].
all:exists(i-1);split;[lia|split;[reflexivity|split;[reload x U|unfold after,fast_price,quick_long,quick_round,mul_cost in *;lia]]].
- rewrite QaYv.small_less in G by lia.
assert(i=0)by(destruct i;[reflexivity|discriminate G]);subst i;apply Done;[exact U|unfold after;lia].
Qed.
End Bits.
End QbUY.

Module QbPp.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.



Import Qae Q71.
Local Transparent guest_table guestAst.
Lemma reserve_decl:decl_of (strlit "alloc") [(strlit "n",One)] (function_body guestFn_alloc) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition heap_at w p:=wg w (strlit "heap_ptr")=Some(ValWord p) /\w2n p<=2952790016.
Definition fresh_result (vs:list(panSem.v 64)) w v u:Prop:=match vs with [panSem.Val(Word n)]=>exists p q,
v=ValWord p /\heap_at w p /\heap_at u q /\w2n p+w2n n<=w2n q /\wm u=wm w
|_=>False end.
Definition fresh_space:=tracked (fun _ w=>exists p,heap_at w p) 100 fresh_result.
Lemma fresh_space_ok F:@spec_ok F (strlit "alloc") fresh_space.
Proof.
intros ps body sh D s w vs kx kr M W L Sh ((ptr & Ptr & Bound)& Hx & Hr) r t k E Nt K.
pose proof(alloc_spec F ps body sh D s w vs kx (fun _ _ k=>k<=100) M W L Sh (conj Hx (fun _ _ _ B _=>B)) r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_ & _ & Le).
pose proof reserve_decl as B;unfold decl_of in B;rewrite B in D;injection D as <- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:has_word s (strlit "n") n)by(unfold has_word;rewrite L;reflexivity).
destruct(heap_alloc_return s t n _ (proj1 M) N0 E)as(p & P & G & Hi & V & Mem & Gt).
destruct W as[Wm Wg];rewrite Wg,Ptr in P;injection P as ->.
exists {|wm:=memory t;wg:=FLOOKUP (globals t)|};split;[apply world_exists|apply Hr;[exact Le|]].
exists p,(heap_next p n);split;[exact V|split;[exact(conj Ptr Bound)|split]].
- split;[cbn[wg];rewrite Gt,FLOOKUP_UPDATE;reflexivity|exact Hi].
- split;[exact(G Bound)|cbn[wm];congruence].
Qed.
Local Transparent guest_table guestAst.
Lemma mark_decl:decl_of (strlit "heap_mark") [] (function_body guestFn_heap_mark) One.
Proof. vm_compute;reflexivity. Qed.
Lemma maximum_decl:decl_of (strlit "max") [(strlit "a",One);(strlit "b",One)] (function_body guestFn_max) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition mark_result :=tracked (fun _ _=>True) 5 (fun _ w _ u=>u=w).
Lemma mark_ok F:@spec_ok F (strlit "heap_mark") mark_result.
Proof.
apply(body_ok F [] 5 _ _ _ _ _ specs_nil mark_decl eq_refl).
intros vs w kx kr Sh (_ & X & R);destruct vs;try discriminate Sh.
unfold guestFn_heap_mark;cbn [function_body body];lwalk;first[apply X;unfold after;lia|apply R;[unfold after;lia|reflexivity]].
Qed.
Definition maximum (vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) u:Prop:=match vs with
[panSem.Val(Word a);panSem.Val(Word b)]=>u=w /\exists z,v=ValWord z /\w2n z=N.max (w2n a)(w2n b)
|_=>False end.
Definition max_result:=tracked (fun _ _=>True) 20 maximum.
Lemma max_ok F:@spec_ok F (strlit "max") max_result.
Proof.
apply(body_ok F [] 10 _ _ _ _ _ specs_nil maximum_decl eq_refl).
intros vs w kx kr Sh (_ & X & R).
destruct vs as [|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;cbn [function_body body];lwalk;try solve[apply X;unfold after;lia].
all:apply R;[unfold after;lia|split;[reflexivity|eexists;split;[reflexivity|]]].
all:match goal with H:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply word_test in H;cbn[word_cmp]in H;rewrite lower_iff in H;apply N.ltb_lt in H;lia
|H:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply word_test_not in H;cbn[word_cmp]in H;rewrite lower_iff in H;apply N.ltb_ge in H;lia end.
Qed.
End QbPp.

Module QbUZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import QsP QKx.


Import QbOZ QKx QaIo QaM Qgw QdD QrC.
Import QLO.

Open Scope N_scope.
Import Qgw Qa2A QaRb Q4m.
Local Opaque evaluate source_work.

 
Definition planbit:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)]].
Definition statebit:state2:=List.fold_left (take trial_text) planbit (modexp_table,[]).

Import Qbl QacH.
Local Transparent guest_table guestAst.
Lemma read_check:arithmetic_read_only (arithmetic_reader 2) (function_body guestFn_be_top_bit)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma read_decl:decl_of (strlit "be_top_bit") [(strlit "p",One);(strlit "nbytes",One)] (function_body guestFn_be_top_bit) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition bit_range:rng:=(18446744073709551615,8191).
Lemma bit_rows:snd statebit=[(strlit "be_top_bit",([top;(0,1024)],(112651,bit_range)));(strlit "bit_length64",([(1,255)],(78,(1,8))))].
Proof. vm_compute;reflexivity. Qed.
Lemma bit_count F:row_ok F (strlit "be_top_bit") [top;(0,1024)] (112651,bit_range).
Proof.
assert(G:good F statebit).
{ unfold statebit;apply(plan_good F trial_text (trial_text_ok F));split;[exact(@modexp_table_sound F)|constructor]. }
destruct G as(_&Rows);rewrite bit_rows in Rows;exact(List.Forall_inv Rows).
Qed.
Definition exponent:=tracked (fun vs _=>List.Forall2 ranged [top;(0,1024)] vs) 112651 (fun _ w v u=>ranged bit_range v /\u=w).
Lemma exponent_ok F:@spec_ok F (strlit "be_top_bit") exponent.
Proof.
intros ps p sh D s w vs kx kr M W L Sh (A&X&R) r u k E Nt K.
destruct(bit_count F ps p sh D s vs M L Sh A r u k E Nt K)as(Le & Out).
destruct r as[[]|];try exact(X k Le).
exists w;split;[|apply R;[exact Le|split;[exact(Out _ eq_refl)|reflexivity]]].
pose proof read_decl as T;unfold decl_of in T;rewrite T in D;injection D as <- <- <-.
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 2) _ read_check s u _ (proj1 M) E)as P.
unfold Qag.memory_globals in P;injection P as U G;unfold world_is;rewrite U,G;exact W.
Qed.
End QbUZ.

Module Qctn.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.



Import QbjT Qbys.
Lemma shr2 a (z:word 64):
wordLang.word_sh ast.Lsr a (w2n (n2w 2:word 64))=Some z ->z=n2w(w2n a/4).
Proof.
intro E;change(Some(word_lsr a 2)=Some z) in E;injection E as <-;rewrite word_lsr_n2w_div;reflexivity.
Qed.
Lemma byte_offset (k:word 64):
w2n (word_and k (word_and (n2w 3)(word_1comp(n2w 0)))*n2w 8)%w<=24.
Proof.
set(u:=word_and k _).
assert(B:w2n u<=3).
{ unfold u,word_and;rewrite w2n_n2w;etransitivity;[apply N.Div0.mod_le|].
etransitivity;[apply N.land_le_r|];vm_compute;discriminate. }
rewrite <-(n2w_w2n u),word_mul_n2w,small_word by(unfold wrap;lia);lia.
Qed.
Lemma digit_join (a k y:word 64) (b:word 8):
w2n a<2^32 ->
wordLang.word_sh ast.Lsl (w2w b:word 64) (w2n (word_and k (word_and (n2w 3)(word_1comp(n2w 0)))*n2w 8)%w)=Some y ->
w2n(word_or a (word_or y (n2w 0)))<2^32.
Proof.
intros A S;pose proof(byte_offset k)as L;apply left_shift in S;[subst y|lia].
pose proof(QaIo.byte_value b)as B.
assert(Y:forall j,j<=24 ->w2n(word_lsl (w2w b:word 64) j)<2^32).
{ intros j J;rewrite shift_left_digit by(unfold radix32;change (2^32) with 4294967296 in *;lia).
pose proof(N.pow_le_mono_r 2 j 24 ltac:(discriminate) J)as P.
change (2^24) with 16777216 in P;change(2^32)with 4294967296;nia. }
unfold word_or;rewrite w2n_n2w;apply(N.le_lt_trans _ _ _ (N.Div0.mod_le _ _)).
apply or_fits;[reflexivity|exact A|].
rewrite w2n_n2w;apply(N.le_lt_trans _ _ _ (N.Div0.mod_le _ _)).
apply or_fits;[reflexivity|apply Y;exact L|reflexivity].
Qed.
Definition small_digits w d n:=forall j,j<n ->w2n(digit_at w d j)<2^32.
Lemma smaller_store w d n i y:i<n ->n<=256 ->small_digits w d n ->w2n y<2^32 ->
small_digits (stored w (cell d i) y) d n.
Proof.
intros I Np S Y j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite own_digit;exact Y|].
rewrite store_other by(apply other_digit;lia);apply S;exact J.
Qed.
End Qctn.

Module QbU0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.



Import QbjT Qbys.

Import Qctn.
Local Transparent guest_table guestAst.
Lemma from_decl:decl_of (strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (function_body guestFn_bn_from_be) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition decode_args (vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded (vs:list(panSem.v 64)) w (_:panSem.v 64) u:Prop:=match vs with
[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in
small_digits u d m /\same_away d m w u /\wg u=wg w|_=>False end.
Definition reading_digits E d w n cnt c cap (first:bool) (l:env) (u:world) k:Prop:=
exists i,i<=cnt /\l=upd (strlit "i") (ValWord(n2w i)) E /\k+c*(cnt-i)<=cap /\
small_digits u d (if first then i else n) /\same_away d n w u /\wg u=wg w.
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w (stored u (cell d i) y).
Proof. intros K L x P;rewrite store_away by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->small_digits w d i ->small_digits(stored w(cell d i)(n2w 0))d (i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite own_digit;reflexivity|].
rewrite store_other by(apply other_digit;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F (strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite <-(n2w_w2n nb);set(n:=w2n nb) in *;clearbody n;clear nb.
set(m:=(n+3)/4) in *;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[function_body body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z |- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (reading_digits l d w m m 70 20000 true)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|reflexivity]]]]]. }
intros l u k (i & Le & -> & Pay & Small & Same & Globals);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|exact Globals]].
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply word_test_not in G;cbn[word_cmp]in G;rewrite lower_iff,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (reading_digits l d w m n 120 150000 false)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|auto]]]. }
clear k Pay;intros l u1 k (i & Li & -> & Pay & Ready & Out & Wg);iterate X.
+ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m) by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|]]].
split;[apply smaller_store;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|exact Wg]].
+ lwalk;spend X;apply R;[unfold after in *;lia|auto].
Qed.
End QbU0.

Module Qcto.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.


Import QbUY QbPp QbUZ QbU0 Q71.
Local Transparent guest_table guestAst.
Lemma to_decl:decl_of (strlit "bn_to_be") [(strlit "d",One);(strlit "nd",One);(strlit "out",One);(strlit "nbytes",One)] (function_body guestFn_bn_to_be) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition encode_args (vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;_;_;panSem.Val(Word n)]=>w2n n<=1024|_=>False end.
Lemma encoded_ok F:@spec_ok F (strlit "bn_to_be") (tracked encode_args 160000 (fun _ _ _ _=>True)).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil to_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[p]|?|? ?] [|[[nd]|?|? ?] [|[[out]|?|? ?] [|[[nb]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
rewrite <-(n2w_w2n nb);set(n:=w2n nb) in *;clearbody n;clear nb.
unfold guestFn_bn_to_be;cbn[function_body body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
lwalk;spend X.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_state l (strlit "i") n 120 150000)) end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u k (i & Le & -> & Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
all:exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
- lwalk;spend X;apply R;[unfold after in *;lia|exact I].
Qed.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,older_move a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",max_result);
(strlit "alloc",fresh_space);(strlit "bn_from_be",tracked decode_args 160000 decoded);
(strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent);
(strlit "memcpy",copy_choice);(strlit "memzero",bounded_move);
(strlit "bn_to_be",tracked encode_args 160000 (fun _ _ _ _=>True));(strlit "heap_release",cost_only 100)].
Definition mod_specs:=List.app (bit_table 2952790016) mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[bit_table List.app].
apply specs_cons;[|apply specs_cons].
{ exact(bit_table_ok F 2952790016 ltac:(reflexivity) (strlit "bn_mul") mul_choice eq_refl). }
{ exact(bit_table_ok F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (mod_choice 2952790016) eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply mark_ok.
- apply max_ok.
- apply fresh_space_ok.
- apply from_spec.
- apply Qbo5.count_spec.
- apply exponent_ok.
- intros ps p sh D s w vs kx kr M W L Sh (a&Spec);exact(memcpy_older F a 2952790016 ltac:(reflexivity) ps p sh D s w vs kx kr M W L Sh Spec).
- exact(move_spec F _ 36 65 _ ltac:(discriminate) ltac:(discriminate) (memzero_spec F)).
- apply encoded_ok.
- apply release_spec.
- apply specs_nil.
Qed.
End Qcto.

Module Qc7p.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.


Import QbUY QbPp QbUZ QbU0 Q71.

Import Qcto.

Lemma cell_offset p i:w2n p+8*i<=2952790016 ->w2n(cell p i)=w2n p+8*i.
Proof. intro H;unfold cell;rewrite word_mul_n2w,sum_value,?small_word;unfold wrap;try lia;rewrite ?small_word by(unfold wrap;lia);lia. Qed.
Lemma by_position p q i j:w2n p+8*i<w2n q+8*j ->w2n q+8*j<=2952790016 ->cell q j<>cell p i.
Proof. intros A B E;apply(f_equal w2n)in E;rewrite !cell_offset in E by lia;lia. Qed.
Section Layout.
Variables (vn un q prod r base bd big nbd n md nmd:word 64).
Definition arranged:Prop:=
0<w2n n /\ w2n n<=w2n nmd /\ w2n nmd<=256 /\w2n nbd<=256 /\
w2n big=N.max (w2n nbd) (2*w2n n) /\
w2n md+8*w2n nmd+8<=w2n bd /\ w2n bd+8*w2n big+8<=w2n base /\
w2n base+8*w2n n<=w2n r /\ w2n r+8*w2n n<=w2n prod /\
w2n prod+16*w2n n<=w2n q /\ w2n q+8*w2n big+8<=w2n un /\
w2n un+8*w2n big+16<=w2n vn /\ w2n vn+8*w2n n<=2952790016.

Hypothesis A:arranged.
Ltac layout:=unfold arranged in A;destruct A as (N1 & N2 & N3 & N4 & N5 & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
Lemma watch_before: w2n (cell md (w2n n-1))+8<=w2n bd.
Proof. layout;rewrite cell_offset by lia;lia. Qed.
Lemma prod_clear i:i<w2n n+w2n n ->cell prod i<>(cell md (w2n n-1)).
Proof. layout;intro;apply by_position;lia. Qed.
Lemma bd_clear i:i<w2n nbd ->cell bd i<>(cell md (w2n n-1)).
Proof. layout;intro;apply by_position;lia. Qed.
Lemma r_clear:QaC6.apart_span (cell md (w2n n-1)) 2952790016 r (8*w2n n).
Proof. pose proof watch_before;layout;unfold QaC6.apart_span;lia. Qed.
Definition reduce_args p m dst:=[ValWord p;ValWord m;ValWord md;ValWord n;ValWord dst;ValWord q;ValWord un;ValWord vn].
Lemma reduce_ready p m dst w t:w2n m<=w2n big ->word_at w (cell md (w2n n-1))=t ->
mod_ready (reduce_args p m dst) w t.
Proof.
intros M T;layout;split;[lia|split;[exact T|split]].
- intros i I;apply by_position;lia.
- intros i I;intro E;symmetry in E;refine(by_position un vn i (w2n n-1) _ _ E);lia.
Qed.
Lemma reduce_rooms p m dst:w2n m<=w2n big ->w2n bd<=w2n dst ->w2n dst+8*w2n n<=w2n prod ->
mod_rooms (cell md (w2n n-1)) 2952790016 (reduce_args p m dst).
Proof.
pose proof watch_before;layout;intros;cbn [mod_rooms reduce_args rooms];unfold QaC6.apart_span;repeat split;try right;lia.
Qed.
End Layout.
End Qc7p.

Module Qc7q.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.


Import QbUY QbPp QbUZ QbU0 Q71.

Import Qcto.

Import Qc7p Qctn.
Definition cursor w:=match wg w (strlit "heap_ptr") with Some(panSem.Val(Word p))=>w2n p|_=>0 end.


Lemma limb_count b (v:word 64):w2n b<=1024 ->
wordLang.word_sh ast.Lsr (b+n2w 3)%w (w2n(n2w 2:word 64))=Some v ->
w2n v=(w2n b+3)/4 /\w2n v<=256.
Proof. intros B G;apply shr2 in G;subst v;rewrite sum_value,?small_word;unfold wrap;try lia;change(w2n(n2w 3:word 64))with 3;lia. Qed.
Lemma times_two (n:word 64):w2n n<=256 ->w2n(n2w 2*n)%w=2*w2n n.
Proof. intro Np;rewrite <-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);reflexivity. Qed.
Lemma times_eight (n:word 64):w2n n<=512 ->w2n(n*n2w 8)%w=8*w2n n.
Proof. intro Np;rewrite <-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);lia. Qed.
Lemma plus_eight (n:word 64) i:w2n n<=512 ->i<=16 ->w2n(n*n2w 8+n2w i)%w=8*w2n n+i.
Proof. intros B C;rewrite sum_value,times_eight,?small_word;unfold wrap;try lia;rewrite ?times_eight,?small_word by(unfold wrap;lia);lia. Qed.
Lemma choose_digit d n w m:small_digits w d m ->0<n ->n<=m ->digit_at w d (n-1)<>n2w 0 ->
0<w2n(digit_at w d (n-1)) /\w2n(digit_at w d (n-1))<2^32.
Proof.
intros S A B C;split;[|apply S;lia].
destruct(N.eq_dec (w2n(digit_at w d (n-1))) 0) as[E|];[exfalso;apply C;rewrite <-E,n2w_w2n;reflexivity|lia].
Qed.
End Qc7q.

Module Qc7r.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.



Import QbjT Qbys.

Import Qctn QchV.
Local Transparent guest_table guestAst.
Lemma from_decl:decl_of (strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (function_body guestFn_bn_from_be) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition decode_args (vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded (vs:list(panSem.v 64)) w (_:panSem.v 64) u:Prop:=match vs with
[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in
small_digits u d m /\same_away d m w u /\wg u=wg w /\(0<m ->ordinaryDomain d)|_=>False end.
Definition reading_digits E d w n cnt c cap (first:bool) (l:env) (u:world) k:Prop:=
exists i,i<=cnt /\l=upd (strlit "i") (ValWord(n2w i)) E /\k+c*(cnt-i)<=cap /\
small_digits u d (if first then i else n) /\same_away d n w u /\wg u=wg w /\ (0<(if first then i else n) -> ordinaryDomain d).
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w (stored u (cell d i) y).
Proof. intros K L x P;rewrite store_away by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->small_digits w d i ->small_digits(stored w(cell d i)(n2w 0))d (i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite own_digit;reflexivity|].
rewrite store_other by(apply other_digit;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F (strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite <-(n2w_w2n nb);set(n:=w2n nb) in *;clearbody n;clear nb.
set(m:=(n+3)/4) in *;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[function_body body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z |- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (reading_digits l d w m m 70 20000 true)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|split;[reflexivity|change(0<0 ->ordinaryDomain d);lia]]]]]]. }
intros l u k (i & Le & -> & Pay & Small & Same & Globals & First);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|split;[exact Globals|]]].
destruct(N.eq_dec i 0) as [->|];[|intros;apply First;lia].
intros;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in H;exact H.
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply word_test_not in G;cbn[word_cmp]in G;rewrite lower_iff,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (reading_digits l d w m n 120 150000 false)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|auto]]]. }
clear k Pay;intros l u1 k (i & Li & -> & Pay & Ready & Out & Wg & Ok);iterate X.
+ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m) by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|]]].
split;[apply smaller_store;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|split;[exact Wg|exact Ok]]].
+ lwalk;spend X;apply R;[unfold after in *;lia|auto].
Qed.
End Qc7r.

Module Qc7s.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.



Import Qae Q71.
Local Transparent guest_table guestAst.
Lemma reserve_decl:decl_of (strlit "alloc") [(strlit "n",One)] (function_body guestFn_alloc) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.

Import QbPp Qc7q.
Lemma observed_room p b:ordinaryDomain p ->w2n b<=4096 ->
w2n p+w2n b<=w2n(heap_next p b).
Proof.
intros O B;destruct(cell_in p O)as[_ A];unfold domain_top in A.
unfold heap_next;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change (w2n(n2w 7:word 64)) with 7;change (dimword 64) with 18446744073709551616.
rewrite !N.mod_small by lia;change (2^3) with 8;pose proof (N.div_mod (w2n p+(w2n b+7)) 8 ltac:(discriminate));pose proof (N.mod_lt (w2n p+(w2n b+7)) 8 ltac:(discriminate));lia.
Qed.
Definition free_result (vs:list(panSem.v 64)) w v u:Prop:=match vs with [panSem.Val(Word n)]=>exists p,
v=ValWord p /\cursor w=w2n p /\cursor u<=2952790016 /\wm u=wm w /\
(cursor w<=2952790016 \/ ordinaryDomain p /\ w2n n<=4096 ->w2n p+w2n n<=cursor u)
|_=>False end.
Definition free_space:=tracked (fun _ _=>True) 100 free_result.
Lemma free_ok F:@spec_ok F (strlit "alloc") free_space.
Proof.
intros ps body sh D s w vs kx kr M W L Sh (_ & Hx & Hr) r t k E Nt K.
pose proof(alloc_spec F ps body sh D s w vs kx (fun _ _ k=>k<=100) M W L Sh (conj Hx (fun _ _ _ B _=>B)) r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_ & _ & Le).
pose proof reserve_decl as B;unfold decl_of in B;rewrite B in D;injection D as <- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:has_word s (strlit "n") n)by(unfold has_word;rewrite L;reflexivity).
destruct(heap_alloc_return s t n _ (proj1 M) N0 E)as(p & P & G & Hi & V & Mem & Gt).
destruct W as[Wm Wg];rewrite Wg in P.
exists {|wm:=memory t;wg:=FLOOKUP (globals t)|};split;[apply world_exists|apply Hr;[exact Le|]].
exists p;split;[exact V|].
unfold cursor;cbn [wg wm];rewrite Gt,FLOOKUP_UPDATE,P;cbn [fst snd].
split;[reflexivity|split;[exact Hi|split;[congruence|]]].
intros[C|(O&Bn)];[exact(G C)|exact(observed_room p n O Bn)].
Qed.
Lemma free_bounds p u v bytes:free_result [ValWord bytes] u (ValWord p) v ->
cursor u=w2n p /\ (cursor u<=2952790016 \/ ordinaryDomain p /\ w2n bytes<=4096 -> w2n p+w2n bytes<=cursor v) /\cursor v<=2952790016 /\wm v=wm u.
Proof. intros(q & E & U & C & M & B);injection E as <-;auto. Qed.
End Qc7s.

Module QdLD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.


Import QbUY QbPp QbUZ QbU0 Q71.
Import Qcto Qc7r Qc7s.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,older_move a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",max_result);
(strlit "alloc",free_space);(strlit "bn_from_be",tracked decode_args 160000 decoded);
(strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent);
(strlit "memcpy",copy_choice);(strlit "memzero",bounded_move);
(strlit "bn_to_be",tracked encode_args 160000 (fun _ _ _ _=>True));(strlit "heap_release",cost_only 100)].
Definition mod_specs:=List.app (bit_table 2952790016) mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[bit_table List.app].
apply specs_cons;[|apply specs_cons].
{ exact(bit_table_ok F 2952790016 ltac:(reflexivity) (strlit "bn_mul") mul_choice eq_refl). }
{ exact(bit_table_ok F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (mod_choice 2952790016) eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply mark_ok.
- apply max_ok.
- apply free_ok.
- apply from_spec.
- apply Qbo5.count_spec.
- apply exponent_ok.
- intros ps p sh D s w vs kx kr M W L Sh (a&Spec);exact(memcpy_older F a 2952790016 ltac:(reflexivity) ps p sh D s w vs kx kr M W L Sh Spec).
- exact(move_spec F _ 36 65 _ ltac:(discriminate) ltac:(discriminate) (memzero_spec F)).
- apply encoded_ok.
- apply release_spec.
- apply specs_nil.
Qed.
End QdLD.

Module QdLE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.


Import QbUY QbPp QbUZ QbU0 Q71.

Import Qcto Qc7p Qc7q.
Import QdLD Qc7r Qc7s.
Local Transparent guest_table guestAst.
Lemma mod_decl:decl_of (strlit "modexp") [(strlit "bp",One);(strlit "blen",One);(strlit "ep",One);(strlit "elen",One);(strlit "mp",One);(strlit "mlen",One);(strlit "out",One)] (function_body guestFn_modexp) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition power_args (vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word blen);_;panSem.Val(Word elen);_;panSem.Val(Word mlen);_]=>
w2n blen<=1024 /\ w2n elen<=1024 /\w2n mlen<=1024|_=>False end.
Definition power_cost:N:=1530000000000.
Theorem power_ok F:@spec_ok F (strlit "modexp") (tracked power_args power_cost (fun _ _ _ _=>True)).
Proof.
apply(body_ok F mod_specs 60 _ _ _ _ _ (helpers_ok F) mod_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
change(List.map snd _) with [One;One;One;One;One;One;One] in Sh.
destruct(QaKX.next_word _ _ Sh) as (bp & vs1 & -> & Sh1).
destruct(QaKX.next_word _ _ Sh1) as (blen & vs2 & -> & Sh2).
destruct(QaKX.next_word _ _ Sh2) as (ep & vs3 & -> & Sh3).
destruct(QaKX.next_word _ _ Sh3) as (elen & vs4 & -> & Sh4).
destruct(QaKX.next_word _ _ Sh4) as (mp & vs5 & -> & Sh5).
destruct(QaKX.next_word _ _ Sh5) as (mlen & vs6 & -> & Sh6).
destruct(QaKX.next_word _ _ Sh6) as (out & vs7 & -> & Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct Few as(Bl & El & Ml).
unfold guestFn_modexp,mod_specs,mod_helpers,mark_result,max_result,free_space,bounded_move,exponent,power_cost in *;cbn [function_body body List.app bit_table].
Ltac pay X R:=solve[apply X;unfold after in *;lia|apply R;[unfold after in *;lia|exact I]].
lwalk;try (pay X R).


- exact Ml.
- change(w2n w1<=512);pose proof(limb_count _ _ Ml Sh);lia.
- change(w2n mlen<=4096);lia.
- exact Bl.
- destruct(limb_count _ _ Ml Sh)as(Me & Mlim);destruct(limb_count _ _ Bl Sh0)as(Be & Blim).
destruct H9 as (E9 & maxw & Eq9 & Max);injection Eq9 as <-;subst w'3.
destruct H6 as (E6 & j & Eq6 & J & _ & Nz);subst w'2.
assert(Cn:w2n w3=j)by(injection Eq6 as ->;apply small_word;unfold wrap;lia).
assert(N1:0<j)by(destruct j;[injection Eq6 as ->;vm_compute in H7;discriminate H7|lia]).
rewrite times_two in Max by lia.
destruct H4 as(Sm & _ & G & Ordinary);rewrite <-Me in Sm,Ordinary.
assert(Cur:cursor w'1=cursor w'0)by(unfold cursor;rewrite G;reflexivity).
destruct H25 as(_ & Frame & _);rewrite <-Be in Frame.
apply free_bounds in H2;destruct H2 as(P2 & L2 & B2 & W2).
apply free_bounds in H11;destruct H11 as(P11 & L11 & B11 & W11).
apply free_bounds in H13;destruct H13 as(P13 & L13 & B13 & W13).
apply free_bounds in H15;destruct H15 as(P15 & L15 & B15 & W15).
apply free_bounds in H17;destruct H17 as(P17 & L17 & B17 & W17).
apply free_bounds in H19;destruct H19 as(P19 & L19 & B19 & W19).
apply free_bounds in H21;destruct H21 as(P21 & L21 & B21 & W21).
apply free_bounds in H23;destruct H23 as(P23 & L23 & B23 & W23).
rewrite !plus_eight in L2,L11,L19,L21 by lia.
rewrite times_eight in L13,L15,L23 by lia.
rewrite times_eight, times_two in L17 by (rewrite ?times_two by lia;lia).
match type of L2 with ?P -> _ =>assert(Init:P)by(right;split;[apply Ordinary;lia|lia]);specialize(L2 Init) end.
match type of L11 with ?P -> _ =>assert(Next:P)by(left;lia);specialize(L11 Next) end.
specialize(L13 (or_introl B11)).
specialize(L15 (or_introl B13)).
specialize(L17 (or_introl B15)).
specialize(L19 (or_introl B17)).
specialize(L21 (or_introl B19)).
specialize(L23 (or_introl B21)).
assert(A:arranged w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1)by(unfold arranged;repeat split;lia).
set(dig:=digit_at w'1 w2 (w2n w3-1)).
assert(Good:0<w2n dig /\w2n dig<2^32)by(unfold dig;rewrite Cn;apply(choose_digit _ _ _ _ Sm N1 J (Nz N1))).
set(addr:=cell w2(w2n w3-1)).
assert(Top:word_at w'11 addr=dig).
{ unfold word_at;rewrite Frame by(exact(bd_clear _ _ _ _ _ _ _ _ _ _ _ _ A)).
rewrite W23,W21,W19,W17,W15,W13,W11;reflexivity. }
exists dig,addr;split;[exact(proj1 Good)|split;[exact(proj2 Good)|]].
apply conj;[split|].
+ exact(reduce_ready _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 _ _ ltac:(lia) Top).
+ exact(reduce_rooms _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 ltac:(lia) ltac:(lia) ltac:(lia)).
+ split;intros;[apply X;unfold after,fast_price,quick_long,quick_round in *;lia|].

assert(Ns:w2n w3<=256)by lia.
assert(Rclear:QaC6.apart_span addr 2952790016 w8 (8*w2n w3)) by exact(r_clear _ _ _ _ _ _ _ _ _ _ _ _ A).
assert(Lt:2*w2n w3<=w2n w5)by lia.
clear P2 L2 B2 W2 P11 L11 B11 W11 P13 L13 B13 W13 P15 L15 B15 W15 P17 L17 B17 W17 P19 L19 B19 W19 P21 L21 B21 W21 P23 L23 B23 W23.
unfold fast_price,quick_long,quick_round in H2.
lwalk;try (pay X R).
* constructor;[apply QLO.top_all|constructor;[apply QLO.inside_of;cbn[fst snd];lia|constructor]].
* change(w2n(w3*n2w 8)%w<=4096);rewrite times_eight by lia;lia.
* exact Ml.
* exact Ml.
* exists addr;unfold older_move;open_tracked.
-- split;[change(w2n(w3*n2w 8)%w<=4096);rewrite times_eight by lia;lia|].
change(QaC6.apart_span addr 2952790016 w8 (w2n(w3*n2w 8)%w));rewrite times_eight by lia;exact Rclear.
-- intros;pay X R.
-- intros;lwalk;try (pay X R).

destruct H9 as(Bits & Eq);subst w'3.
change(18446744073709551615<=w2n w13 \/w2n w13<=8191)in Bits.
assert(Steps:w2n w13<=8192).
{ destruct Bits;[|lia].
pose proof(below_wrap w13)as Hi;unfold wrap in Hi.
assert(E:w13=n2w 18446744073709551615)by(rewrite <-(n2w_w2n w13);f_equal;lia).
rewrite E in H11;vm_compute in H11;discriminate. }
assert(T12:word_at w'12 addr=dig) by(unfold word_at;rewrite H15,H4;exact Top).
rewrite <-(n2w_w2n w13).
refine(bit_runs w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 bp blen ep elen mp mlen out 2952790016 dig w'12 (w2n w13) _ 46 mod_helpers _ _ _ _ (proj1 Good) (proj2 Good) Ns (prod_clear _ _ _ _ _ _ _ _ _ _ _ _ A) _ _ Steps _ _).
++ exact(reduce_ready _ _ _ _ _ _ _ _ _ _ _ _ A w9 (n2w 2*w3)%w w8 _ _ ltac:(rewrite times_two by lia;lia) T12).
++ exact(reduce_rooms _ _ _ _ _ _ _ _ _ _ _ _ A w9 (n2w 2*w3)%w w8 ltac:(rewrite times_two by lia;lia) ltac:(unfold arranged in A;lia) ltac:(unfold arranged in A;lia)).
++ intros;pay X R.
++ intros;unfold bit_env;lwalk;try (pay X R);exact Ml.
Qed.
End QdLE.

Module Qb07.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7.
Import QdD Qgw Qa2A QLO QaRb Q4m Qb0E Qbyk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work modexp_table normal_lookup length_state.

Import QbdU QbKB.
Import QdLE.
Definition sizes:list rng:=[top;(0,1024);top;(0,1024);top;(0,1024);top].
Definition power_row:row:=(strlit "modexp",(sizes,(power_cost,top))).
Lemma power_fine F:row_fine F power_row.
Proof.
refine(row_from_spec F (strlit "modexp") sizes power_cost top _).
intros ps p sh D s w vs kx kr M W L Sh (A & X & R).
refine(power_ok F ps p sh D s w vs kx kr M W L Sh (conj _ (conj X (fun v u k B _=>R v u k B (top_all v))))).
pose proof mod_decl as B;unfold decl_of in B;cbn [fst snd] in D;rewrite B in D;injection D as <- <- <-.
unfold sizes in A.

change(List.map snd _) with [One;One;One;One;One;One;One] in Sh.
destruct(QbKB.next_word _ _ Sh) as (bp & vs1 & -> & Sh1).
destruct(QbKB.next_word _ _ Sh1) as (blen & vs2 & -> & Sh2).
destruct(QbKB.next_word _ _ Sh2) as (ep & vs3 & -> & Sh3).
destruct(QbKB.next_word _ _ Sh3) as (elen & vs4 & -> & Sh4).
destruct(QbKB.next_word _ _ Sh4) as (mp & vs5 & -> & Sh5).
destruct(QbKB.next_word _ _ Sh5) as (mlen & vs6 & -> & Sh6).
destruct(QbKB.next_word _ _ Sh6) as (out & vs7 & -> & Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.

destruct(next_range _ _ _ _ A)as(_&A1);destruct(next_range _ _ _ _ A1)as(B1&A2).
destruct(next_range _ _ _ _ A2)as(_&A3);destruct(next_range _ _ _ _ A3)as(E1&A4).
destruct(next_range _ _ _ _ A4)as(_&A5);destruct(next_range _ _ _ _ A5)as(M1&A6).
apply inside_flat in B1,E1,M1;cbn [power_args];lia.
Qed.
Definition fast_plan:state2:=List.fold_left (take trial_text) (List.firstn 11 sharp_plan) (modexp_table,[power_row]).
Lemma fast_plan_ok F:good F fast_plan.
Proof.
unfold fast_plan;apply(plan_good F trial_text (trial_text_ok F)).
split;[exact(@Qa2A.modexp_table_sound F)|constructor;[apply power_fine|constructor]].
Qed.
End Qb07.

Module QbU1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN.
Import QXj QaM QaBy QdD.
Import QtR QD9 QLO Qabp Qgw QrC.
Import Qkv QaHI QaDx Q4m.
Import QaHJ.
Import QdQ QcE QQ Qamc QW9.
Import Qxa Qvr Qau1 QJ Qaa QcC Qcv QbR Qax QbW Qah QaP.
Import alist.
Import Q61.

Import Qat0 QawK Q91.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Definition widths:list rng:=[(0,8);(9,16);(17,32);(33,64);(65,128);(129,256);(257,512);(513,18446744073709551615)].
Lemma width_cover {F}(en:state 64 F)x l:knows en l ->exists a,List.In a widths /\knows en ((x,a)::l).
Proof.
intro K;destruct(known_case en x widths eq_refl)as(a & I & R);exists a;split;[exact I|].
intros y b u;cbn[rassoc];destruct(name_eqb y x)eqn:E.
- intros B U;apply(R y b u);[cbn[rassoc];rewrite E;exact B|exact U].
- exact(K y b u).
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option (N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(flat_part T X).
Definition call_part f args (l:renv):option N:=option_map fst (T f (List.map (range l) args)).
 
Definition behind (p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone (refine e true l) a then refine e false l else stay p l|_=>stay p l end.
Fixpoint tier fuel (l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with
| Dec x _ e q=>plus (Some (statement_steps p)) (tier fuel (setr x (range l e) l) q)
| Seq a b=>plus (Some 1) (plus (flat_at l a) (tier fuel (behind a l) b))
| DecCall x sh f args q=>if floor_ok (DecCall x sh f args panLang.Skip) then plus (Some (statement_steps p)) (plus (call_part f args l)
(if name_eqb x (strlit "mlen") then most_of (fun i=>grow C T X fuel ((x,i)::rdrop x l) q) widths else match args with [e]=>if andb (name_eqb f alloc_name) (1<=?fst (flat (range l e))) then option_map (fun n=>n-C*fst(flat(range l e))) (flat_at (rdrop x l) q) else tier fuel (rdrop x l) q
|_=>tier fuel (rdrop x l) q end)) else None
| _=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->reached_row root start f args out.
Hypothesis Xs:loops_reached root start X.
Lemma knows_behind p l (s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t (behind p l).
Proof.
intros K E;pose proof(knows_stay p l s t K E) as St;unfold behind.
destruct p as [| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a) eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|] eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V) as R.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E,R.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as <-;exact R.
- destruct(gone_leaves a _ s t G R E).
Qed.
Lemma other_locals l x (s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en (rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(name_eqb_spec x z) as [->|Dz];[discriminate A|].
rewrite (Oth z ltac:(congruence)) in V;exact(K z c u A V).
Qed.
Theorem tier_ok fuel:forall p l n (s:state 64 F),tier fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->paid_at C s p n.
Proof.
induction fuel as [|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->paid_at C s q m).
{ intros q m Qm Rq;destruct(flat_paid T X root start Ts Xs l q m s Qm Rq M K) as [B Ok];exact(at_flat C s q m Ok M H B). }
destruct p;cbn [tier] in Q;try exact(Fl _ _ Q Re).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H _);exact(knows_set s l _ _ v K (range_sound s l K _ v V)).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
apply at_seq;[exact(Fl _ _ Qa (reached_child _ _ _ _ _ _ Re (seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re (seq_right_run _ _ s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0) eqn:Fo;[|discriminate Q] end.
apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with |-paid_at C s (DecCall y sh f args ?q) _=>
assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qfz.work_at (set_locals ls (dec_clock s)) body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _) as [[a1 ret]|] eqn:Tq;[|discriminate Qa];cbn [option_map fst] in Qa;injection Qa as <-;
pose proof En as (vs & V & L & _);rewrite (proj1 M) in L;
exact(proj1 (reached_paid root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq (reached_child _ _ _ _ _ _ Re (bound_run _ _ _ _ _ s body ls rt En)) M K eq_refl V L E Nt W))|];
assert(Pl:tier fuel (rdrop y l) q=Some b ->paid_at C s (DecCall y sh f args q) (statement_steps (DecCall y sh f args q)+(a+b)));
[intro Qp;apply at_bind_flat;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp (reached_child _ _ _ _ _ _ Re Step) Me He (other_locals l y s en K Oth))|] end end.
match type of Qb with (if name_eqb ?y _ then _ else _)=_=>destruct(name_eqb y (strlit "mlen")) eqn:Sp end.
{ apply at_bind_flat;[exact M|exact H|exact Cal|exact Fo|].
intros en Step Me He Oth.
match type of Oth with forall z,z<>?y ->_=>destruct(width_cover en y _ (other_locals l y s en K Oth)) as(i & I & R) end.
destruct(most_paid _ _ _ _ Qb I)as(c & Qc & Le).
intros r t k E Nt W.
destruct(grow_ok C T X root start Ts Xs fuel _ _ _ en Qc (reached_child _ _ _ _ _ _ Re Step) Me He R r t k E Nt W)as[B A].
split;[lia|exact A]. }
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as [|e [|? ?]];try exact(Pl Qb) end.
match type of Qb with (if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)] end;clear Pl.
apply andb_true_iff in G as [Nm G];apply N.leb_le in G.
match type of Nm with name_eqb ?f _=_=>destruct(name_eqb_spec f alloc_name) as [->|];[|discriminate Nm] end.
destruct(flat_at (rdrop _ l) _) as [c|] eqn:Qc;[|discriminate Qb];cbn [option_map] in Qb;injection Qb as <-.
apply (at_grow C (fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+ intros body ls rt v z En E;pose proof En as (vs & V & L & _);rewrite(proj1 M) in L.
cbn [extra.OPT_MMAP] in V;destruct(eval s e) as [x|] eqn:Ex;[|discriminate V];injection V as <-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _) eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh;inversion Sh as [|? ? ? ? Hs _];subst.
destruct x as [[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as (w & ->);pose proof(flat_inside _ _ (range_sound s l K _ _ Ex)) as I1.
refine(alloc_less (fst(flat(range l e))) s e w body ls rt v z M H Ex _ En E);lia.
+ intros en Step Me He Oth;destruct(flat_paid T X root start Ts Xs _ _ c en Qc (reached_child _ _ _ _ _ _ Re Step) Me (other_locals l _ s en K Oth)) as [B Ok].
exact(at_flat C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QbU1.

Module QbU2.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QajV Qxa Qaog Q19 Q8V QajB Qacq Q1q QJ Qaa.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.

Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.


Import QeN.

Import words.

Import QawK.
Import Qat0 QbKy QbB5 Q4m QaRb QaLQ QaM9.
Import Qb07 QbU1.
 
Definition lean_rate:N:=3200000000000000.
Definition rows_fun:=mlstring ->list rng ->option (N*rng).
Definition least (A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some (if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root (start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->reached_row root start f args out.
Lemma least_holds {F} root (start:state 64 F) A B:holds root start A ->holds root start B ->holds root start (least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args) as [x|] eqn:X;destruct(B f args) as [y|] eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root (start:state 64 F) T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root (start:state 64 F):loops_reached root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known (upper_map round_given) sharp_rows.
Definition curves:rows_fun:=known bls_base curve_rows.
Definition digits:rows_fun:=least base_rows (known (fst fast_plan) (snd fast_plan)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100 [] p).
Definition run_body:prog 64:=function_body guestFn_run_precompile.
Lemma grown_paid {F} root (start:state 64 F) T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->paid_at lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(tier_ok lean_rate T no_loops root start H (no_loops_hold root start) 100%nat p [] n s Q Re M Hp (knows_none F s)).
Qed.
Definition body_of (o:option (list (mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root (start:state 64 F) f p n:FLOOKUP guest_table f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->paid_at lean_rate s p n) ->rate_holds lean_rate root start (f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p) by exact(f_equal body_of (eq_trans (eq_sym D') D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root (start:state 64 F) T f p n:FLOOKUP guest_table f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->rate_holds lean_rate root start (f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D (grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list (mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list rate_row:=List.map (fun a=>(fst a,([],snd a))) grown_names.
Definition pair_row:rate_row:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:is_some (grown base_rows (function_body guestFn_pre_ecrecover)) 127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:is_some (grown base_rows (function_body guestFn_pre_sha256)) 175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:is_some (grown base_rows (function_body guestFn_pre_ripemd160)) 175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:is_some (grown base_rows (function_body guestFn_pre_p256verify)) 127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:is_some (grown curves (function_body guestFn_pre_bls_g1_msm)) 4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:is_some (grown curves (function_body guestFn_pre_bls_g2_msm)) 4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:is_some (grown curves (function_body guestFn_pre_bls_pairing)) 2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:is_some (grown digits (function_body guestFn_pre_modexp)) modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490317.


Lemma new_computed:is_some (walk lean_rate base_rows no_loops (pair_row::grown_rows) 200 [] run_body) pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP guest_table (strlit "pre_alt_bn128_pairing_check")=Some([],(function_body guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok (function_body guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP guest_table (strlit "pre_ecrecover")=Some([],(function_body guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP guest_table (strlit "pre_sha256")=Some([],(function_body guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP guest_table (strlit "pre_ripemd160")=Some([],(function_body guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP guest_table (strlit "pre_p256verify")=Some([],(function_body guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP guest_table (strlit "pre_bls_g1_msm")=Some([],(function_body guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP guest_table (strlit "pre_bls_g2_msm")=Some([],(function_body guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP guest_table (strlit "pre_bls_pairing")=Some([],(function_body guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP guest_table (strlit "pre_modexp")=Some([],(function_body guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) round_given.
Lemma base_hold:holds root start base_rows.
Proof. exact(rows_hold root start round_given Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves (known_ok F bls_base curve_rows bls_base_sound curve_rows_sound)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold (fine_rows root start _ _)).
assert(G:good F fast_plan).
{ exact(fast_plan_ok F). }
exact(known_ok F _ _ (proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall (rate_holds lean_rate root start) grown_rows.
Proof.
unfold grown_rows,grown_names;cbn [List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold (is_some_eq _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold (is_some_eq _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold (is_some_eq _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold (is_some_eq _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold (is_some_eq _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold (is_some_eq _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold (is_some_eq _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold (is_some_eq _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall (rate_holds lean_rate root start) R ->walk lean_rate base_rows no_loops R 200 [] run_body=Some n ->returns_paid lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold (no_loops_hold root start) Rs 200 run_body [] n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start pre_pair s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->returns_paid lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _ (List.Forall_cons _ _ grown_hold) (is_some_eq _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(at_flat lean_rate s _ _ pair_floor M H (few_pairs_work root start s Re M (V s Re M))).
Qed.
End Prices.
End QbU2.

Module Qctp.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.
Import QeN.
Import words.
Import QawK.
Import Qat0 QbB5 Q4m QaRb QaLQ QaM9.
Import Qb07 QbU1.
Import QbU2 QaQu Qb06.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst source_work.
 
Definition few_row:rate_row:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Definition few_pre:N:=38104495843993.
Eval vm_compute in walk lean_rate base_rows no_loops (few_row::grown_rows) 200 [] run_body.
Lemma few_computed:is_some (walk lean_rate base_rows no_loops (few_row::grown_rows) 200 [] run_body) few_pre=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) round_given.
Definition pairs_funded:Prop:=forall s,reached root start pre_pair s ->mapped s ->frame_values s.
Theorem few_precompile_paid:pairs_funded ->returns_paid lean_rate root start run_body few_pre.
Proof.
intro V;refine(run_from root start Given _ _ (List.Forall_cons _ _ (grown_hold root start Given)) (is_some_eq _ _ few_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(at_flat lean_rate s _ _ pair_floor M H (few_pairs_work root start s Re M (V s Re M))).
Qed.
End Prices.
End Qctp.

Module Qbo6.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qbz Qdc QeM Qex QNq QxN QaEy QaQ Qam.
Import Qaz Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qqk Qbk QQ3 Qgk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qave QasZ Qavf Qay5 Q8L QLQ Qas Qd7 Qor.
Import QbM QaE QbS QPT Qc9 Qate QafQ QaCz QuX.
Import QaCB QaCC QaCb QaCD Qrl QaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY QfE.
Import QY QT QU Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import QZ Qaq Qbg QaK Qak QHp Qq1 Qom QQ Qab Qaf7 Qai.
Import QJ Qac Qaf8 Qaa Qqy QN QpO Qha QG Qad Qbs Qae Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qc1.
Import Qak5 Qaf Qhb QNC QnD Qany QaW QnJ Qan QkA QlH Qaj.
Import QaI QaC Qa7 QEF QUO Q2V QYQ Qay Qqj QcP.

Import QauJ QaRh QaQt QKy Q49.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QJ QN Qao.

Import QaDz QaLQ QaM9 QaoV Qbvk QhS QaqN Qbt Qbc Qbq.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
 
 
Definition pair_mark (p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark pre_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(excluded_entry pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s pre_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=guest_table ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->calls_here c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(first_named_call pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F) name:evaluate(nullary_leaf name,s)=(None,t) ->False.
Proof.
unfold nullary_leaf;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s)) as [[o|] u];[discriminate|].
rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name (s u:state 64 F):evaluate(If(pre_guard i)(nullary_leaf name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s (pre_guard i)) as [[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn [evaluate_body];congruence].
Qed.
Fixpoint last_free p (plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name (s x:state 64 F) c a:lreach(nullary_leaf name)s c x ->calls_here c check_name a ->x=s.
Proof.
intros L Here;unfold nullary_leaf in L;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(first_lchild _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p (plan:pre_plan p):last_free p plan=true ->forall (s x:state 64 F) c a,lreach p s c x ->calls_here c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn [last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(no_call_reach _ _ _ _ _ _ L Here Free).
- unfold pre_arm in L;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(first_lchild _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(no_call_reach _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ pre_route=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match pre_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=guest_table ->reached pre_pair s pre_pair e ->e=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(child_code _ _ _ _ C Edge)as Cu.
destruct pre_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(excluded_reach pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=guest_table ->frame_values s ->pairs_ok pre_body s.
Proof.
intros C V;refine(pairs_lexical [check_name] pre_body s C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ pre_route route_free _ _ _ _ L Here)as ->.
assert(b=pre_pair)as -> by(rewrite(Qc8.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _ (C:code(set_locals ls(dec_clock s))=guest_table) In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End Qbo6.

Module Qb8t.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qbz Qdc QeM Qex QNq QxN QaEy QaQ Qam.
Import Qaz Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qqk Qbk QQ3 Qgk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qave QasZ Qavf Qay5 Q8L QLQ Qas Qd7 Qor.
Import QbM QaE QbS QPT Qc9 Qate QafQ QaCz QuX.
Import QaCB QaCC QaCb QaCD Qrl QaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY QfE.
Import QY QT QU Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import QZ Qaq Qbg QaK Qak QHp Qq1 Qom QQ Qab Qaf7 Qai.
Import QJ Qac Qaf8 Qaa Qqy QN QpO Qha QG Qad Qbs Qae Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qc1.
Import Qak5 Qaf Qhb QNC QnD Qany QaW QnJ Qan QkA QlH Qaj.
Import QaI QaC Qa7 QEF QUO Q2V QYQ Qay Qqj QcP.

Import QauJ QaRh QaQt QKy Q49.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QJ QN Qao.

Import QaDz QaLQ QaM9 QaoV Qbvk QhS QaqN Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbo6 Qrc QoT Qa4 QaqN Qbt Qbl Qag.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->calls_here site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->finish_or_error o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f ||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f ||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example entry_checked:forallb(excluded_entry run_site below)(functions guestAst)=true /\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=guest_table ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->calls_here site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true) by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct entry_checked as(Closed & Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a) _ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t r (path_code _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(path_code _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(arithmetic_reader_sound 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=guest_table ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->gas_cell en msg 96=panSem.Word n ->
gas_cell en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical [strlit "run_precompile"] prologue en C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(lreach_reached _ _ _ _ L)as At;pose proof(path_code _ _ C _ _ At)as Cx.
assert(b=pre_body)as -> by(rewrite(Qc8.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold gas_cell in *;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=guest_table ->
(forall p,reached start_body entry prologue p ->state_frame p=state_frame entry ->pairs_ok prologue p) ->pairs_ok start_body entry.
Proof.
intros C All.
refine(pairs_lexical [strlit "frame_prologue"] start_body entry C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qc8.entry_body x _ _ _ _ _(path_code _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qb8t.

Module Qctq.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qbz Qdc QeM Qex QNq QxN QaEy QaQ Qam.
Import Qaz Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qqk Qbk QQ3 Qgk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qave QasZ Qavf Qay5 Q8L QLQ Qas Qd7 Qor.
Import QbM QaE QbS QPT Qc9 Qate QafQ QaCz QuX.
Import QaCB QaCC QaCb QaCD Qrl QaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY QfE.
Import QY QT QU Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import QZ Qaq Qbg QaK Qak QHp Qq1 Qom QQ Qab Qaf7 Qai.
Import QJ Qac Qaf8 Qaa Qqy QN QpO Qha QG Qad Qbs Qae Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qc1.
Import Qak5 Qaf Qhb QNC QnD Qany QaW QnJ Qan QkA QlH Qaj.
Import QaI QaC Qa7 QEF QUO Q2V QYQ Qay Qqj QcP.

Import QauJ QaRh QaQt QKy Q49.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QJ QN Qao.

Import QaDz QaLQ QaM9 QaoV Qbvk QhS QaqN Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbo6 Qrc QoT Qa4 QaqN Qbt Qbl Qag.
Local Opaque evaluate guest_table guestAst.
Import Qb8t QJI Qaq0 QazF QqN QVv QS8 QiY.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
 
Theorem transfer_cells input ctxt s0 k lower (entry en:S) cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start start_body entry ->late_run lower start_body entry ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->readable_start_mode entry child cr msg ->
reached start_body entry prologue en ->state_frame en=state_frame entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(start_body,entry)))).
{ destruct(evaluate(start_body,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(readable_paid_prologue_word input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:active_child en child)by(change(active_child(state_frame en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:fresh_logs_above en child(cr+n2w 103)%w).
{ apply(fresh_log_fields_memory_frame entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->calls_here site(strlit "emit_transfer_log")args ->fresh_logs_above x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(fresh_log_fields_memory_frame en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(returning_prologue_prefix_cell input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(creation_emitter_record input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia) High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more (z p:S)m child:=exists entry cr,reached open_target z start_body entry /\reached start_body entry prologue p /\state_frame p=state_frame entry /\
scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child(cr+n2w 103)%w /\
gas_cell p child 64=gas_cell z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached open_target z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical [strlit "frame_start"] open_target z (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Em) Fr
ltac:(rewrite Ge;exact Ev) ltac:(rewrite Ge;exact Cur) ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & Lo & Gap & Cut & Link & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=start_body)by(rewrite(Qc8.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(state_frame p=state_frame x)in Ep.
 
assert(Gas:gas_cell x child 64=gas_cell z m 40).
{ pose proof Ar as(hp0 & fp & sp & (_ & Fp & Sp) & Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & _ & Low0 & _).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:continuation_word op)by(exists rec;rewrite Ge;exact Cur).
pose proof(returned_frame_open_length op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(load_cell_word op m 120)Open)as Length.
destruct(frame_open_message_memory op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(load_cell_word op m 120)Length(load_cell_word op m 40)(load_cell_word op m 48)Open)as(c1 & _ & Same & _ & _ & _ & G64 & _).
injection Same as <-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
unfold gas_cell at 1;rewrite Keep.
- change(gas_cell opened child 64=gas_cell z m 40);rewrite G64,<-(load_cell_word op m 40);unfold gas_cell;now rewrite Me.
- intros(i & I & Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp) _ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(state_frame p));rewrite Ep;exact Mx|].
split;[unfold active_child;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold gas_cell;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold heap_ptr_at;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+ apply(fresh_log_fields_memory_frame x _ _ _ Fc Fresh);intros cell _;reflexivity.
+ unfold gas_cell at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context (cacheTag:storage_pin).
Theorem open_site_pairs ws kb X input ctxt s0 k lower (z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start open_target z ->late_run lower open_target z ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
gas_cell z m 16=panSem.Word sender ->gas_cell z m 32=panSem.Word recipient ->
readable_key bs tx msg fence first z sender ->readable_key bs tx msg fence first z recipient ->
gas_cell z m 96=panSem.Word size ->gas_cell z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok open_target z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R (Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G) (entry & cr & Re & Rp & Ep & Lo & Gap & Cut & Order & Fresh & G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:indexed_transfer_tables op bs pl rows n bo arr tx log builder msg fence first).
{ refine(indexed_transfer_tables_same_data z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold memory_globals;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop)) Open G ltac:(rewrite Me;exact Lower) Top)as(Switch & Te & J).
assert(Pass:preserves_reservations z p bs tx msg fence first).
{ exact(preserve_reservations_trans z op p _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:pinned_bundle cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(world_bundle cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(indexed_transfer_tables_same_data p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@memory_globals _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite <-Eg,J,Ge;exact Journal|].
split;[unfold gas_cell;rewrite <-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold gas_cell;rewrite <-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,readable_key bs tx msg fence first z key ->readable_key bs tx msg fence first entry key).
{ intros key K0;apply(readable_key_keep p entry);[intros Ow;apply owning_state_frame;exact(eq_sym Ep)|exact(readable_key_keep z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold active_child;rewrite <-Eg;exact Act) Fc ltac:(unfold gas_cell;rewrite <-Eme;exact Link) Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a [->|[->| ->]];apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616 in *;lia);lia.
Qed.
End Pins.
End Qctq.

Module Qctr.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qdc QeM Qex QNq QxN QaEy QaQ Qam Qaz.
Import Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qbk QQ3 Qgk Qave QasZ Qavf Qay5 Q8L QLQ.
Import Qas Qd7 Qor QbM QaE QbS QPT Qc9 Qate QafQ.
Import QaCz QuX QaCB QaCC QaCb QaCD Qrl QaS Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qak5.
Import Qaf QnD QaW QnJ Qan QaI QaC Qa7 QEF QUO Q2V QYQ.
Import Qay QauJ QaQt QKy Q49 Qa0w Qti Qk3 Qab2 Qa33.
Import Qte QaL Qcz MessageFields Qat Qbz Qa5 QeC Qa8 QaF QaN Qqs Qg1.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY Qc1.
Import QfE QY Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import Qbg QaK Qak QHp Qq1 Qom QcP Qab Qaf7 Qai QJ Qac.
Import Qaf8 Qaa Qqy QpO Qha QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ QaRh Qo5 QmY Qlm QaM QlS Qu5 Qqg.
Import QlH QkA QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE.
Import Qqk Qahh Qany Qp6 Qqj QaDz.

Import QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE Qqk Qahh Qany Qp6 Qqj.
Import QbhP.
Import QbPk QbIN QbAx QbCu QaDz QaYw Qbo6 Qb8t Qctq.
Import QaQu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(function_body guestFn_start_child).
Local Abbreviation message_site:=Qte.child_msg_site.
Theorem generic_slots (s x:S)c a ev empty:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach begin_generic s c x ->calls_here c(strlit "start_child")a ->
exists v,reached begin_generic s message_site v /\lreach message_site v c x /\same_slots call_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off [144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in L;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N2)|].
assert(Local:has_word y0(strlit "empty")empty) by(unfold y0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame y0 y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(lreach_dec_inv _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qhj.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as Du.
change(lreach(Seq depth_test (snd depth_parts))u c x)in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N1)|].
destruct(success_depth_test _ _ Guard) as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du (seq_right_run _ _ _ _ Guard))as Dr.
change(reached begin_generic s(snd depth_parts)u)in Dr;rewrite S1 in L4,Dr.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr (dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=guest_table)by exact(path_code _ _ Code _ _ Dt).
destruct(lexical_marker w0 x (strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr") _ c a (strlit "start_child") C0 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=guest_table)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x (strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr") _ c a (strlit "start_child") C1 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key clear_at_call=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(framed_sound key clear_at_call Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes (v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->frame_record ev ->
lreach message_site v c x ->calls_here c(strlit "start_child")a ->
forall g0 n0,has_word v(strlit "gas")g0 ->has_word v(strlit "in_size")n0 ->
exists m,has_word x(strlit "cm")m /\gas_cell x m 40=panSem.Word g0 /\gas_cell x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(lreach_reached _ _ _ _ L)as Visit.
unfold Qte.child_msg_site,begin_generic in L;rewrite actual_child_binding in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(child_message_globals en t fp sp val (proj1 M) Sp Fp Ord Body)as(m & -> & Low & High & Globals).
unfold launch_tail in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(forwarded_argument v vs ls rt g0 G0 Args Fn)as G1.
pose proof(size_argument v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold has_word in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as <-.
destruct(constructed_child_endowment en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1 & [= <-] & C40 & _).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(child_payload_fields en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2 & [= <-] & C96 & _).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=guest_table ->has_word e(strlit "kind")(n2w 1) ->
(reached child_body e open_target(ordinary_entry e) ->pairs_ok open_target(ordinary_entry e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical [strlit "frame_start"] child_body e C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(calls_one_here _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(skip_create_prelude e K))in Run;injection Run as <-.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ In) Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs (g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->
(forall z m,reached begin_generic g open_target z ->generic_open g z m ev rec ->gas_cell z m 40=panSem.Word gas ->gas_cell z m 96=panSem.Word size ->pairs_ok open_target z) ->
pairs_ok begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical [strlit "start_child"] begin_generic g (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2 & Rv2 & Lv2 & Slots2 & Gv2 & _).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2) ltac:(rewrite Gv2;exact Ev) ltac:(rewrite Gv2;exact Sp) ltac:(rewrite Gv2;exact Fp) ltac:(exact(proj1(proj2(proj2(proj2 Ord))))) Side Fr Lv2 Here gas size
ltac:(unfold has_word;rewrite Slots2 by(left;reflexivity);exact Gas) ltac:(unfold has_word;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' & Cm' & C40 & C96).
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev) ltac:(rewrite Gv;exact Sp) ltac:(rewrite Gv;exact Fp) Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
unfold has_word in Cm',Cm;rewrite Cm in Cm';injection Cm' as <-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rv(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz) _ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(ordinary_entry e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(ordinary_entry e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(ordinary_entry e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ce|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold has_word,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold has_word;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply ordinary_aligned_cell;rewrite <-(proj2 Mx);exact Dm0. }
unfold ordered_arenas;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(quiet_arguments_at_binding g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold has_word;rewrite Slots by(unfold transfer_keys;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context (cacheTag:storage_pin).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower (g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start begin_generic g ->late_run lower begin_generic g ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
pinned_bundle cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok begin_generic g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep) C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(reached_domain _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal) Cs Cr
(readable_key_keep g z _ _ _ _ _ sender Pass Sender)(readable_key_keep g z _ _ _ _ _ recipient Pass Recipient) C96 C40 Fit Cap).
Qed.
End Pins.
End Qctr.

Module Qb8u.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QUZ QaCw Qc5 QaT7 QaJC Qqy Qbs QoK.
Import Qbhn.
Import QbPg.

Import QmO QKV QaLj QaoB Qa8.

Import QVW.
Import QQ3.
Import Qahj Qade QCJ QiZ Qb5 Qbg Qjf QmN Qer QbJo QavF QUO Qks Qlm Qad Qae.
Import Qdy Q4V QaeG QaB QkS.
Import Qqo QyW Qjr QlS Qti Qkz Qav QIN QfH Qa8C QYm Qqg.
Import QaYb QaiA Qaw.
Import Q1W QaL4 QaAp QaFE QavE Qpy Qi5 QaWL Qa2b Qa58 Qa7j QYd QpO.

Import Qa0S.
Import QbP Q98 QUj QfE QaqC QaWJ QwW QcP QeT Qa2c QaRZ QaPl QlY Qar Qa59.
Import Qbyo Qbu2 QbuY QbuZ QbuX QbuW Qbu1 Qbu0 QaAq QaoL QaEt QxE Qbb1 QaT4 QaWK QaND QaB7 QaBd Qadf QbKu QbFU.
Import QacC Qjw Q8M QUC Q5O QY QU QaE5 Q17 QFt Qa4 Qlo QWo QbC QuN QNH QKd Qc9 QaLv QaOy QaWO Qam0 Qa4I QuX QatV.
Import QapB.
Import Qm9 QEf QQJ QmQ QBA Qh3 Qdm Qap Qyb QbF Qaq QaK QaE Qb1 QbA QaR Qab QsZ QFz Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QoC QmD Qnh QtK Qaa.
Import QFm Qvf Qqa Qrz QMx.
Import QT.
Import QaH.
Import QatG.
Import Q8y.
Import Qdp.
Import Qit.
Import QhL.

Import QgM.
Import QaRe.
Import QaxT.
Import Qmi QUi QhY QiY Qc1 Qas Qiy QaT Qbf QcY Qdl Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C.
Import Qgo Qaf Qan QOU QafQ Qgk Qxt QaS Qtk Q2f Qs5 Qbhh Qom Qm6 QUL Qaf8 Qan8 Qaz Q3E Qax Qa7 QdM QbuT QbuU QbuV QbCb QatZ Qac0 Qakl QKy Q49.
Import QbM QbjP QbrH QbKv QbKw Qha Qa7k QFN QaqX Qay3 QY1 QPL QkA QdS QJ9 QaTb QaZQ QbrI.
Import QaDz QZ QbE QiK QjC Qao QhG QdP Qrc QaqN Qbt Qbl Qag QPs Qct QqL Qea QbgU QyP Qel Qbu Qkp QdR Qe5 Qlk Qmb QaKx QwA QaRt QaRL QlH QbbI Qb6 QN3 QJb QaAm Qcct Qccs QbIr QaaW QaL Qcq Qay QbD QhV QlG QauJ QbdY Qctd Qb8o.
Open Scope N_scope.
Import ListNotations.
Import QaAm QUZ QpU QcD3 Qbaj QmK Qaab QbJr Qbq7 Qbdw QbTm QaRL QbwQ Qa8T Qc67 Qc68.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition bounded_inputs(g:S):=exists size gas,has_word g(strlit "gas")gas /\has_word g(strlit "in_size")size /\w2n size<=2^32 /\w2n gas<=30002500.
Lemma start_view(s h:S)ev rec:state_frame h=state_frame s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->access_view s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(access_view_data s s h ev rec(f_equal(@memory_globals _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:state_frame h=state_frame s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->
spendable s ev<=30000002 ->light_value_writes h(opcode_decl op)ev rec ->
(forall o node a0,calls_here node(strlit "get_account")a0 ->above_continuation(funds_setup op)h o ev rec node(strlit "get_account")a0) ->
lreach(function_body(opcode_decl op))h c x ->calls_here c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(size_cut op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(site_size op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(pay_inputs pay v c x args b ls rt i j m n Shape(path_code _ _(proj1 Mh)_ _ (cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & Fv & _ & Gas & Len).
assert(Path':caller_path funds_mark tgt v(function_body(opcode_decl op))h).
{ replace funds_mark with(size_mark op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(light_value_funds s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_ & a0 & b0 & c0 & d0 & gas' & _ & Fv' & Paid).
rewrite Fv in Fv';injection Fv' as <-.
exists(saturated_operand i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(function_body(opcode_decl op))h ->
mapped s ->state_frame h=state_frame s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->
spendable s ev<=30000002 ->light_pricing_writes h(opcode_decl op)ev rec ->
lreach(function_body(opcode_decl op))h c x ->calls_here c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(size_cut op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(site_size op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(pay_inputs pay v c x args b ls rt i j m n Shape(path_code _ _(proj1 Mh)_ _ (cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & _ & Fx & Gas & Len).
assert(Start:caller_path started_mark(started_site(function_body(opcode_decl op)))x(function_body(opcode_decl op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d & ->).
destruct(quiet_shape d)as(Cut & N1 & Free & _).
destruct(cut_state(calls_one[strlit "generic_call"])started_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(function_body(opcode_decl(quiet_op d)))_ h c x Cut Free
(calls_one_here[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w & pre & In & Cp & _).
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0 & l0 & r0 & val & t & _ & _ & _ & _ & Tail)].
- destruct d;exact Cp.
- exfalso;exact(no_call_reach _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path request_mark(request_site(reserve_tail(function_body(opcode_decl op))))y(function_body(opcode_decl op))h ->access_view s ev rec y /\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(light_priced_request s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V & P);split;[exact V|lia]. }
pose proof(quiet_call_gas start s h x op ev rec gas Op M At Fr Gap
Before Start Fx)as Paid.
exists(saturated_operand i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End Qb8u.

Module Qc7t.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QUZ QaCw Qc5 QaT7 QaJC Qqy Qbs QoK.
Import Qbhn.
Import QbPg.

Import QmO QKV QaLj QaoB Qa8.

Import QVW.
Import QQ3.
Import Qahj Qade QCJ QiZ Qb5 Qbg Qjf QmN Qer Qbt QbJo QavF QUO Qks Qlm Qad Qae.
Import Qdy Q4V QaeG QaRt QaB QkS.
Import Qb6 Qqo QyW Qjr QlG QlS Qti Qkz Qav QIN QaL QfH Qa8C QYm Qqg.
Import QaYb QaiA Qaw.
Import Q1W QaL4 QaAp QaFE QavE Qpy Qi5 QaWL Qa2b Qa58 Qa7j QYd QpO.

Import Qa0S.
Import QbP Q98 QUj QfE QaqC QaWJ QwW QcP QeT Qa2c QaRZ QaPl QlY Qar Qa59.
Import Qbyo Qbu2 QbuY QbuZ QbuX QbuW Qbu1 Qbu0 QyP QaAq QaoL QaEt QxE Qbu Qbb1 QaT4 QaWK QaND QaB7 QaBd Qadf QbKu QbFU.
Import QacC Qjw Q8M QUC Q5O QY QU QaE5 Q17 QFt Qa4 Qlo QWo QbC QuN QNH QKd Qct Qc9 QaLv QaOy QaWO Qam0 Qa4I QuX QatV.
Import QapB.
Import Qm9 QEf QQJ QmQ QBA Qh3 Qdm Qap Qyb QbF Qaq QaK QaE Qb1 QbA QaR Qab QsZ QFz Qag Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QoC QmD Qnh QtK Qaa.
Import QFm Qvf Qqa Qrz QMx.
Import QT.
Import QaH.
Import QatG.
Import Q8y.
Import Qdp.
Import Qit.
Import QhL.

Import QgM.
Import QaRe.
Import QaxT.
Import Qmi QUi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import Qgo Qaf Qan QOU QafQ Qgk Qxt QaS Qtk Q2f Qs5 Qbhh Qom Qm6 QUL Qaf8 Qan8 Qaz Q3E Qax Qa7 QdM QbuT QbuU QbuV QbCb QatZ Qac0 Qakl QKy Q49.
Import QbM QbjP QbrH QbKv QbKw Qha Qa7k QFN QaqX Qay3 QY1 QPL QlH QkA QdS Qbl QJ9 QauJ QaTb QaZQ QbrI.
Open Scope N_scope.
Import ListNotations.
Import QaST QbBd Qbdw QaAm QUZ Qkp QhV QbdY Qbo6 Qb8u.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem paid_pairs input ctxt s0 k lower(s u h:S) op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body(opcode_decl op))h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->state_frame h=state_frame s ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let builder:=BuilderKeyBuffer buf in
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->tx_links s tx ->
len_aligned s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start begin_generic g ->(forall r t,evaluate(begin_generic,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok begin_generic g) ->
pairs_ok(function_body(opcode_decl op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals s)as MG.
pose proof(pin_tables cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=opcode_decl op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical [strlit "generic_call"](function_body f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(value_writer_sites input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>paid_record_writers o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl)) ltac:(discriminate 1) Here0)
L Here Enter)as(size & gas & Gas & Size & Fit & Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(function_body f0)h begin_generic en)by exact(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached frame_dispatch_call s(function_body f0)h1 ->state_frame h1=state_frame s ->evaluate(before_mark funds_mark(function_body f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\indexed_transfer_tables pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq1:memory_globals h1=memory_globals s)as MG1.
assert(Ah:guest_arenas h1)by(unfold guest_arenas,arena_pointers;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1) Fr Gap (executing_stack_data s h1 ev rec MG1 Ex) Before After
(buffer_data_transfer s h1 ev MG1 Buf) Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr (tx_links_frame s h1 tx Lk MG1(f_equal (@memaddrs 64 _)Eq1)(f_equal (@be 64 _)Eq1)) Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(paid_sender_result_cut input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op (path_mapped _ _ _ _ Ms Hit1) Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(pin_transfer cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables_cut input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):memory_globals en=memory_globals pre)as Same.

assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(paid_keys_from_path h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(reached_domain _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,readable_key bs tx msg fence first pre addr ->readable_key bs tx msg fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx msg fence first addr _ K).
intros owns R.
refine(runtime_tables_heap_frame pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(executing_stack_data pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At) _ Aev Cur Em _ Sp Top _
(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables) _ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Rn)).
- unfold guest_arenas,arena_pointers;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(pinned_operand cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qc7t.

Module QcJJ.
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
Import QapB Qgk.
Import QEf QQJ QiY Qc1 QBA Qh3 Qdm Qiy Qyb Qaq Qdl Qcq QcQ QsZ QxZ QFz Qkf Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QtK Qrl QQ2.
Import QFm Qvf QMx.


Import QatG.
Import Q8y.

Import Qit.
Import QhL.
Import Qha.
Import QgM.
Import Q49 QKy QatZ QaRe.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.




Import Qae Qaq.
Import QpQ Qih QZc QG7.
Import QuZ QrR.


Import Qa7.
Import QiS Qj2.
Import QaZ Qgz QcX QgU QaB QpV QbJ.
Import Qa0 QqB QbH QyB Qqb.
Import QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu.
Import Q6X Q7g Qaev QatE Qas5 QTQ QAH.
Import QWe Qabc QaqD QaBg Q4g QGf Q4C.
Import QHQ QQd QCj QWh QVa.
Import QUQ QU0 Qah7.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QGe QSZ.

Import QTD.

Import QU.



Import QbO.

Import QbF.
Import Qx6 Qdv Qeq.
Import QFo QEO QtC Qqd.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 Qfm QbA Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM.
Import Qy1 QqJ.

Import QMD QY QT Qah Qca Qd7 Qc8 QeV Qfc QfD Qcm Qor QZ Qsp Qpr QaK QwE QKM Qmn QAy QK6 QbS Qa4 QcP QaR Qxd Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC Qcn Qua QeB Qaa QaF Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI Qgu Qav Qdm QO8 QUl QtQ Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 Q4R Q4S.
Import QabH Qaud Q5E Q57 Q4D QI8 QzD QLX QQt QBn QC8 Qs3.
Import Qaoc.
Import Qdg.
Import QMx.
Import Q8x.
Import Qty.
Import Qy2.
Import QwS.
Import Qax.
Import QdM.
Import QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP.
Import QkO.
Import QeN QGb QdF.
Import QaQs QaM6 QaTa QaKW QaMj.
Import QaRf QatH QKy Q49.
Import QaxT Qgk.
Import Qmi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import QFN Qar.
Import QacE Qgo Qxt Qtk Q2f QgM Qef QxE QaY QaLL QaTb.
Import Qjf QUi Qc5 QoK QbM Qha QaZQ QbdY QaYw.
Open Scope N_scope.
Import Qkp QhV QbfQ Qbo6 Qctr Qc7t.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->fst(evaluate(frame_dispatch_call,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached frame_dispatch_call s(function_body(opcode_decl op))h ->state_frame h=state_frame s ->pairs_ok(function_body(opcode_decl op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(chain_regions s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After (path_mapped _ _ _ _ M Site) Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(tx_links_of s _ _ _ _ _ _ _ _ _ _ _ _ Indexed) Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(chain_regions s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga (proj1(proj1(nested_frame_geometry _ _ _ Nest))) Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QcJJ.

Module QdLF.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qdc QeM Qex QNq QxN QaEy QaQ Qam Qaz.
Import Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qbk QQ3 Qgk Qave QasZ Qavf Qay5 Q8L QLQ.
Import Qas Qd7 Qor QbM QaE QbS QPT Qc9 Qate QafQ.
Import QaCz QuX QaCB QaCC QaCb QaCD Qrl QaS Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qak5.
Import Qaf QnD QaW QnJ Qan QaI QaC Qa7 QEF QUO Q2V QYQ.
Import Qay QauJ QaQt QKy Q49 Qa0w Qti Qk3 Qab2 Qa33.
Import Qte QaL Qcz MessageFields Qat Qbz Qa5 QeC Qa8 QaF QaN Qqs Qg1.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY Qc1.
Import QfE QY Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import Qbg QaK Qak QHp Qq1 Qom QcP Qab Qaf7 Qai QJ Qac.
Import Qaf8 Qaa Qqy QpO Qha QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ QaRh Qo5 QmY Qlm QaM QlS Qu5 Qqg.
Import QlH QkA QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE.
Import Qqk Qahh Qany Qp6 Qqj QaDz.

Import QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE Qqk Qahh Qany Qp6 Qqj.
Import QbhP.
Import QcJv Qctr QbPk QbIN QbAx QbCu QaDz QaYw Qbo6 Qb8t Qctq.
Import QaQu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->quiet_transfer en msg ->
gas_cell en msg 96=panSem.Word n ->gas_cell en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(quiet_excludes_move_ether en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(quiet_excludes_emit_transfer_log en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->quiet_transfer z m ->
gas_cell z m 96=panSem.Word size ->gas_cell z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm (flag & Flag & Q) Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R (Mp & Act & Fc & Link & Upper & _) (entry & cr & _ & _ & _ & _ & _ & _ & _ & _ & G64).
assert(D:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm) _(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(frame_record_slot_domain p child Mp Fc 112 ltac:(lia) ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->quiet_generic_arguments g ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _ (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _) C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdLF.

Module QdLG.
Import byte.
Import Qpu QaC9 QaBB QjU QazZ Qacl Qaym QlY QuT QeR.
Import QbC Qbl Q2U QacD Qaxp Qafi Qh4 QKm Qcb.
Import Qa6 Qdc QeM QNq QxN QaEy Qam Qbv Qs0 Qawm.
Import Qar1 QaOH QaJa QaEb Qc6 Qi7 Qhe Qqu Qjl.
Import Qkl QGd QIh Qayg Qbk Qave QasZ Qavf Qay5 Q8L.
Import QLQ QbM QPT Qate QafQ QaCz QuX QaCB QaCC.
Import QaCb QaCD QaS Q3E Qarx Qav3 Qbx QaEX QaAn.
Import QIc Qak5 QnD QaW QnJ Qan QaI QaC QEF QUO Q2V.
Import QYQ QaQt Qa0w Qti Qk3 Qab2 Qa33 Qte Qcz MessageFields.
Import Qat Qa5 QeC Qa8 Qqs Qg1 Qa1 QanG QUj Qayh Q8M.
Import QaCv QawE Qasz Qadf QfE Qm6 QaDj QaaD QaqC QaCy QaGD QUL.
Import QHp Qq1 Qom Qaf7 Qaf8 QbQ Qatm Qxv QatI Qauy QatJ QatK QaRh.
Import Qo5 QmY QaM QlS Qu5 QkA QtV Qrr QrZ QVi QDW.
Import QNC Qhb QkE Qqk Qahh Qany Qp6 QbhP QbW QiE QagS.
Import QdT QgY Q7S Qafq QaL Qbu Qb5 Qf8 Qbo QgX QaU.
Import QvY QbE Qe5 Qaab QU2 QhF Q69 Qqg QQ3 Qjw QUZ QaCw.
Import Qay3 QlG Qbg Qjf QKd QaT7 QJ9 QavF QaJC Qqy.
Import Qlm Qbs QoK.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QapB QEf QQJ Qh3 Qyb QsZ QFz Qask Q9u Q6Z Q48.
Import Q47 Q28 Q5o QaJF QtK QFm Qvf QatG Q8y.
Import Qit QhL Qha QaRe Q4T Qr1 QMO Qii Qv8.
Import QMf QY3 QNp QWg QMX Qim Qaw Qc5 QjH.
Import Qd5 QAR Qag QSd QWY QLb QBa QtJ QGF QoC.
Import QmD QNY QJJ QW3 QYT QQD Qqa Qrz Qqt QjX.
Import QSp QOu QLs QLZ QYo QMl QaH.
Import QMA QLl Q0u QZd Q0m QI3 QYV QNh.
Import QOb Q0G Qra Qae Qaq QpQ Qih QZc QG7 QuZ.
Import QrR Qa7 QiS Qj2 QaZ Qgz QcX QgU QaB QpV QbJ Qa0.
Import QqB QbH QyB Qqb QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu Q6X Q7g Qaev QatE Qas5 QTQ.
Import QAH QWe Qabc QaqD QaBg Q4g QGf Q4C QHQ QQd.
Import QCj QWh QVa QUQ QU0 Qah7 QaO Qaz QMv.
Import QTm QQB QSR QaE QTl QTE QRU QP1 QS0 QGe QSZ.
Import QTD QU QbO QbF Qx6 Qdv Qeq QFo QEO QtC Qqd.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH Qxe QHk Qad QuW QMQ.
Import Qbh QFr QHr Qap QOT Qr8 QsA QmQ QbD QIH QjA.
Import QPZ Qer QzI Qb1 Qfm QbA Qaj QrS Qvd QME Qdo.
Import Qc9 QcL Qbr Qbb QaA Qvw Qc0 QdU QaV.
Import QBA QiM QSM Qy1 QqJ QMD QY QT Qah Qca Qd7 Qc8.
Import QeV Qfc QfD Qor QZ Qsp Qpr QaK QwE QKM.
Import Qmn QAy QK6 QbS Qa4 QcP QaR Qxd.
Import Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT.
Import Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC.
Import Qcn Qua QeB Qaa QaF Qrc QGE QsB Qjt Qos QKf.
Import Qao Qau Qox Qm9 Qyz QsF QQI Qgu Qav QO8 QUl QtQ.
Import Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q QNy.
Import QNd Qnh QRW QCD Qzh.
Import QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7.
Import Q4R Q4S QabH Qaud Q5E Q57 Q4D QI8 QzD QLX.
Import QQt QBn QC8 Qs3 Qaoc Qdg QMx Q8x Qty Qy2.
Import QwS Qax QdM QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP QkO.
Import QeN QGb QdF QaQs QaM6 QaTa QaMj QaRf QatH.
Import QKy Q49 QaxT Qgk Qmi QUi QhY QiY Qc1 Qas.
Import Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai.
Import QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf.
Import QzQ QaQ QN QG QgD QQ2 Q2C Qay QFN Qar QacE Qgo.
Import Qxt Qtk Q2f QgM Qef QxE QaY QaTb Qawj QaRt QmK.
Import QmN Qcm Q4V QpO Qdm QauJ QlH QaKW QaLL.

Import QaDz QaYw.
Open Scope N_scope.
Import ListNotations.
Import Qa8T Qbo6 QdLF Qb8u.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(function_body(opcode_decl(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(quiet_body b)h ->state_frame h=state_frame s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->calls_here c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:state_frame h=state_frame x)by(rewrite Eq;exact Begin).
assert(Dh:memory_globals h=memory_globals x)by exact(f_equal(@memory_globals _)Eh).
pose proof(executing_stack_data x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(executing_scratch_ptr h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(quiet_shape b)as(_ & _ & _ & Ok & Kc).
refine(pairs_lexical [strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0 & gas0 & Gas0 & Size0 & Fit0 & Few0).
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(lreach_reached _ _ _ _ L)as Ry.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=begin_generic)as ->.
{ rewrite(Qc8.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower begin_generic g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(begin_generic,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(generic_arenas input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:opcode_decl(quiet_op b)=guestFn_op_staticcall \/opcode_decl(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(opcode_decl(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(run_keeps_key _ _ (proj2 active_writer_table)(started_prefix(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:quiet_generic_arguments g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(handler_generic_arguments(quiet_op b)y vs begin_generic ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(installed_frame_words input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdLG.

Module QcJK.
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
Import QapB Qgk.
Import QEf QQJ QiY Qc1 QBA Qh3 Qdm Qiy Qyb Qaq Qdl Qcq QcQ QsZ QxZ QFz Qkf Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QtK Qrl QQ2.
Import QFm Qvf QMx.


Import QatG.
Import Q8y.

Import Qit.
Import QhL.
Import Qha.
Import QgM.
Import Q49 QKy QatZ QaRe.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.




Import Qae Qaq.
Import QpQ Qih QZc QG7.
Import QuZ QrR.


Import Qa7.
Import QiS Qj2.
Import QaZ Qgz QcX QgU QaB QpV QbJ.
Import Qa0 QqB QbH QyB Qqb.
Import QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu.
Import Q6X Q7g Qaev QatE Qas5 QTQ QAH.
Import QWe Qabc QaqD QaBg Q4g QGf Q4C.
Import QHQ QQd QCj QWh QVa.
Import QUQ QU0 Qah7.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QGe QSZ.

Import QTD.

Import QU.



Import QbO.

Import QbF.
Import Qx6 Qdv Qeq.
Import QFo QEO QtC Qqd.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 Qfm QbA Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM.
Import Qy1 QqJ.

Import QMD QY QT Qah Qca Qd7 Qc8 QeV Qfc QfD Qcm Qor QZ Qsp Qpr QaK QwE QKM Qmn QAy QK6 QbS Qa4 QcP QaR Qxd Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC Qcn Qua QeB Qaa QaF Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI Qgu Qav Qdm QO8 QUl QtQ Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 Q4R Q4S.
Import QabH Qaud Q5E Q57 Q4D QI8 QzD QLX QQt QBn QC8 Qs3.
Import Qaoc.
Import Qdg.
Import QMx.
Import Q8x.
Import Qty.
Import Qy2.
Import QwS.
Import Qax.
Import QdM.
Import QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP.
Import QkO.
Import QeN QGb QdF.
Import QaQs QaM6 QaTa QaKW QaMj.
Import QaRf QatH QKy Q49.
Import QaxT Qgk.
Import Qmi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import QFN Qar.
Import QacE Qgo Qxt Qtk Q2f QgM Qef QxE QaY QaLL QaTb.
Import Qjf QUi Qc5 QoK QbM Qha QaZQ QbdY QaYw.
Open Scope N_scope.
Import Qkp QhV QbfQ Qbo6 Qctr Qc7t.
Import QaT QbBc Qa8T Qb8u QdLG.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->fst(evaluate(frame_dispatch_call,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002) ->eval s frame_opcode_fetch=Some(ValWord(n2w(quiet_op b))) ->
reached frame_dispatch_call s(function_body(opcode_decl(quiet_op b)))h ->state_frame h=state_frame s ->pairs_ok(function_body(opcode_decl(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(executing_stack_data x s ev rec(f_equal(@memory_globals _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(quiet_pricing_writes input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QcJK.

Module QdLH.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qdc QeM Qex QNq QxN QaEy QaQ Qam Qaz.
Import Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qbk QQ3 Qgk Qave QasZ Qavf Qay5 Q8L QLQ.
Import Qas Qd7 Qor QbM QaE QbS QPT Qc9 Qate QafQ.
Import QaCz QuX QaCB QaCC QaCb QaCD Qrl QaS Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qak5.
Import Qaf QnD QaW QnJ Qan QaI QaC Qa7 QEF QUO Q2V QYQ.
Import Qay QauJ QaQt QKy Q49 Qa0w Qti Qk3 Qab2 Qa33.
Import Qte QaL Qcz MessageFields Qat Qbz Qa5 QeC Qa8 QaF QaN Qqs Qg1.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY Qc1.
Import QfE QY Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import Qbg QaK Qak QHp Qq1 Qom QcP Qab Qaf7 Qai QJ Qac.
Import Qaf8 Qaa Qqy QpO Qha QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ QaRh Qo5 QmY Qlm QaM QlS Qu5 Qqg.
Import QlH QkA QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE.
Import Qqk Qahh Qany Qp6 Qqj QaDz.

Import QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE Qqk Qahh Qany Qp6 Qqj.
Import QbhP.
Import QbPk QbIN QbAx QbCu QaDz QaYw Qbo6 Qb8t Qctq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaO QiE Qav QgY Qis Qbu Qax Qdv Qawj QAh Qm6 QUL Q8M QaCv QauJ QbjP Qctr QcJw.
Import QaQu.
 
Local Abbreviation creation_calls:=(calls_one[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]gc_rest2=Some creation_message /\
excludes_site(calls_one[strlit "start_child"])(fun _=>true)(before_mark message_mark gc_rest2)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(excluded_entry message_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry message_mark init_only)(functions guestAst)=true /\excludes_site message_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach gc_body g c x ->calls_here c(strlit "start_child")args ->
exists m,reached gc_body g gc_rest2 m /\lreach gc_rest2 m c x.
Proof.
intros L Here.
pose proof(calls_one_here[strlit "increment_nonce";strlit "start_child"] _ _ _ Here eq_refl)as Want.
pose proof(calls_one_here[strlit "start_child"] _ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1 & Rej & F2 & Fc & _ & _ & _ & _ & End1 & End2 & _).
destruct gc_cut1 as(C1 & S1);destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_body gc_t1 g c x C1 F1 Want L)as(v & pre & In & _ & Rv & _).
rewrite S1 in In,Rv.
destruct(lreach_seq_inv _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
{ discriminate Want. }
{ exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest1 gc_t2 v c x C2 F2 Want Tail)as(w & pre2 & In2 & _ & Rw & _).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(lreach_seq_inv _ _ _ _ _ In2)as[(-> & _)|[Bad|(z & Test2 & Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & y & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)creation_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn [creation_actuals extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start gc_body g0 ->lower<=clock x ->
lreach gc_body g0 c x ->calls_here c(strlit "start_child")args ->
exists m,has_word x(strlit "cm")m /\gas_cell x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g & Rg & L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut & Free).
destruct(cut_state(calls_one[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest2 _ g c x Cut Free
(calls_one_here[strlit "start_child"]_ _ _ Here eq_refl)L)as(v & pre & Lv & Path & Rv & _).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold creation_message in Lv.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Lv)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 Mv)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in *.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1 & T2 & T3).
assert(Ar:guest_arenas v).
{ refine(paired_source_arena message_mark start v creation_message lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Ord & _)).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(child_code_field en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m & -> & C104 & _).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold creation_begin in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(_ & E);first[exact E|exact(eq_sym E)].
- exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdLH.

Module QdLI.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qbz Qdc QeM Qex QNq QxN QaEy QaQ Qam.
Import Qaz Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qqk Qbk QQ3 Qgk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qave QasZ Qavf Qay5 Q8L QLQ Qas Qd7 Qor.
Import QbM QaE QbS QPT Qc9 Qate QafQ QaCz QuX.
Import QaCB QaCC QaCb QaCD Qrl QaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY QfE.
Import QY QT QU Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import QZ Qaq Qbg QaK Qak QHp Qq1 Qom QQ Qab Qaf7 Qai.
Import QJ Qac Qaf8 Qaa Qqy QN QpO Qha QG Qad Qbs Qae Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qc1.
Import Qak5 Qaf Qhb QNC QnD Qany QaW QnJ Qan QkA QlH Qaj.
Import QaI QaC Qa7 QEF QUO Q2V QYQ Qay Qqj QcP.

Import QauJ QaRh QaQt QKy Q49.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QJ QN Qao.

Import QaDz QaLQ QaM9 QaoV Qbvk QhS QaqN Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbo6 Qrc QoT Qa4 QaqN Qbt Qbl Qag.
Local Opaque evaluate guest_table guestAst.
Import Qb8t QU Qaj QauJ QKy Qb8o QaL Qbu Q3M QrZ QaM Qat.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq prologue_prefix prologue_dispatch.
Definition ca_body:=match prologue_dispatch with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(calls_one[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)after_msg) /\
prologue_dispatch=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body /\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest /\hasc(strlit "run_precompile")ca_rest=false /\
prefix_target dispatch_site[strlit "msg"]after_msg=Some prologue_dispatch /\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true /\
forallb(excluded_entry dispatch_site below)(functions guestAst)=true /\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=guest_table ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_ & _ & _ & _ & _ & _ & Closed & Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a) _ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t r (path_code _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(path_code _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(arithmetic_reader_sound 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E] end.
rewrite W in E;injection E as <-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical [strlit "run_precompile"] prologue en C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1 & S2 & S3 & No & Cut & Free & _ & _).
rewrite S1 in L.
destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(y & Skip & L1)]].
{ contradiction Here. }
{ exact(no_call_reach _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L1)as[(-> & _)|(v0 & Got & Sh & L2)];[contradiction Here|].
pose proof(gas_address_eval en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
pose proof(calls_one_here[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg prologue_dispatch s c x
ltac:(vm_compute;reflexivity) Free Q L2)as(v & pre & Lv & Path & Rv & _).
destruct(path_slots _ _ _ _ _ _ Path _ Cut)as(_ & Slots).
assert(Mv:has_word v(strlit "msg")msg).
{ unfold has_word;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v prologue_dispatch(eq(msg+n2w 104)%w)C _ (reached_trans _ _ _ _ _ _ R2 Rv) ltac:(vm_compute;reflexivity) _ eq_refl);intros a <-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(lreach_dec_inv _ _ _ _ _ _ _ Lv)as[(-> & _)|(ca & Lca & _ & L3)];[contradiction Here|].
pose proof(increment_eval v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(lreach_if_inv _ _ _ _ _ _ In)as[(-> & _)|(w & Guard & In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as <-.
exact(no_call_reach _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(no_call_reach _ _ _ _ _ _ In Here No).
Qed.
End QdLI.

Module QdLJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qaj QaU.
Import QaKI QkE Qdm QbNJ QVi QDW Qag Qbx.
Import Qbab.

Import QYQ Qave QasZ Qavf Qay5 Q8L QiY Qc1 QLQ QT Qah Qd7 Qc8 Qor Qap QbM Qbg QaK QbS QcP QPT Qaf QaCz QuX QaCB QaCC QaCb QaCD Qrl QUO Qha Qad Qbs QaS.

Import Qgk QQ3.
Import Qjw QUj QaDb QOU QfE Qas QY Qhb QU Qal6 QaaD QaFX QUL QaT QZ Qaq Qak QaE QuN QNH QQ QaQc Qab Qai QNC QJ Qc9 Qac Qate Qaqk QaMR QafQ Qam0 Qa0T QaOu Qaf8 Qaa QN QpO QG Qany Qaz Qay QFN QxE Qar Qbjo.
Import Qa4p Qa9R Qa7 QkA QlH Qax Qan Qex QwW QauJ QbjP QaRh Qcs4 Qb8b QaQt Qb8c Qb8d Qb8e Qb8f Qchz Qac0 Qakl QKy Q49 Q3E Qak5 QdM Q2V QEF QaAn.
Open Scope N_scope.
Import ListNotations.
Import Qaq0 QbrH Qbo6 Qb8t Qctq QdLI.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation root:=(function_body guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower (a u w e:S) ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->QJ.entry_call w(strlit "start_child")sc_args p ls rt ->
(exists m,has_word w(strlit "cm")m /\gas_cell w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal ((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Entry (mz & Cmz0 & Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached sc_call w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(start_scalar_inputs w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QaKI.create_args=Some vs)in A.
cbn[QaKI.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(function_body guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:has_word en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:has_word en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:has_word en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:has_word en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=ordinary_entry en0).
assert(Frame:state_frame s=state_frame w)by reflexivity.
assert(Seed:launch_index s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(prelude_frame_tables w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(created_key_keep w s _ _ _ _ _ _(preserve_reservations_frame w s b1 t1 msg f1 i1 Frame)R)].
- unfold has_word;rewrite Loc by discriminate;exact Mse.
- unfold has_word;rewrite Loc by discriminate;exact Fse. }
assert(Kind:has_word s(strlit "kind")(n2w 2)).
{ unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical [strlit "frame_start"](function_body guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(calls_one_here _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached frame_dispatch_call a child_prelude s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:creation_locals en0 z).
{ apply creation_init_locals;[exact Kie|].
pose proof Pre as Step1;change(evaluate(child_prelude,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:scalar_locals z(strlit "csnap"::resume_args)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold has_word;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent_cut input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
pose proof(creation_prelude_packet_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(creation_prelude_bundle_cut cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
pose proof(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:has_word z(strlit "cm")m)by(unfold has_word;rewrite NamesS by auto;exact Cm).
assert(Kz0:has_word z(strlit "kind")(n2w 2))by(unfold has_word;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ Lz))as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lz)Here En)as AtB.
assert(b=function_body guestFn_frame_start)as ->.
{ rewrite(Qc8.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell)) Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ Lz)).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit (proj1 journal_globals_fixed));exact Journal. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite frame_slot_offset by lia;lia]. }
assert(ReadZ:readable_key bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:pinned_bundle cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(world_bundle cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:has_word s(strlit "cm")m0)by(unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:gas_cell entry m 104=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold gas_cell;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,gas_cell en1 q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(function_body guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite frame_slot_offset by lia;lia.
Qed.
End TrackCache.
End QdLJ.

Module QdLK.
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
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QQ3.
Import QacC Qjw Q8M QUC Q5O QY QU QaE5 Q17 QFt Qa4 Qlo QWo QbC QuN QNH QKd Qct Qc9 QaLv QaOy QaWO Qam0 Qa4I QuX QatV.
Import QxE Qar.
Import QapB.
Import Qm9 QEf QQJ QmQ QBA Qh3 Qdm Qap Qyb QbF Qaq QaK QaE Qb1 QbA QaR Qab QsZ QFz Qag Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QoC QmD Qnh QtK Qaa.
Import QFm Qvf Qqa Qrz QMx.
Import QT.
Import QaH.
Import QatG.
Import Q8y.
Import Qdp.
Import Qit.
Import QhL.
Import Qha.
Import QgM.
Import QaRe.
Import QaxT.
Import Qmi QUi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import Qgo Qaf Qan QOU QafQ Qgk QFN Qxt QaS Qtk Q2f Qs5 Qbhh Qom Qm6 QUL Qaf8 Qan8 Qaz Q3E Qax Qa7 QdM QbuT QbuU QbuV QauJ QbCb QbrH QatZ Qac0 Qakl QKy Q49.
Open Scope N_scope.
Import ListNotations.
Import QcP QaTb Qbo6 QdLH QdLJ Qav.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(creation_handler d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
refine(pairs_lexical [strlit "generic_create"](creation_handler d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(lreach_reached _ _ _ _ L)as Rc.
assert(b=gc_body)as ->.
{ rewrite(Qc8.entry_body caller _ _ _ _ _(path_code _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(creation_packet_prefix_at_cut root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(receipt_handler_sender_cut input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(creation_bundle_prefix_at_cut cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(account_snapshot_frame a pre en bs tx Eq Spre))].
refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(packet_reservations_trans a pre en _ _ _ _ _ _ Pass(packet_reservations_frame pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@memory_globals HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical [strlit "start_child"]gc_body en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(lreach_reached _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qav.declaration_base _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=sc_args)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdLK.

Module QcJL.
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
Import QapB Qgk.
Import QEf QQJ QiY Qc1 QBA Qh3 Qdm Qiy Qyb Qaq Qdl Qcq QcQ QsZ QxZ QFz Qkf Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QtK Qrl QQ2.
Import QFm Qvf QMx.


Import QatG.
Import Q8y.

Import Qit.
Import QhL.
Import Qha.
Import QgM.
Import Q49 QKy QatZ QaRe.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.




Import Qae Qaq.
Import QpQ Qih QZc QG7.
Import QuZ QrR.


Import Qa7.
Import QiS Qj2.
Import QaZ Qgz QcX QgU QaB QpV QbJ.
Import Qa0 QqB QbH QyB Qqb.
Import QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu.
Import Q6X Q7g Qaev QatE Qas5 QTQ QAH.
Import QWe Qabc QaqD QaBg Q4g QGf Q4C.
Import QHQ QQd QCj QWh QVa.
Import QUQ QU0 Qah7.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QGe QSZ.

Import QTD.

Import QU.



Import QbO.

Import QbF.
Import Qx6 Qdv Qeq.
Import QFo QEO QtC Qqd.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 Qfm QbA Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM.
Import Qy1 QqJ.

Import QMD QY QT Qah Qca Qd7 Qc8 QeV Qfc QfD Qcm Qor QZ Qsp Qpr QaK QwE QKM Qmn QAy QK6 QbS Qa4 QcP QaR Qxd Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC Qcn Qua QeB Qaa QaF Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI Qgu Qav Qdm QO8 QUl QtQ Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 Q4R Q4S.
Import QabH Qaud Q5E Q57 Q4D QI8 QzD QLX QQt QBn QC8 Qs3.
Import Qaoc.
Import Qdg.
Import QMx.
Import Q8x.
Import Qty.
Import Qy2.
Import QwS.
Import Qax.
Import QdM.
Import QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP.
Import QkO.
Import QeN QGb QdF.
Import QaQs QaM6 QaTa QaKW QaMj.
Import QaRf QatH QKy Q49.
Import QaxT Qgk.
Import Qmi QUi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import QFN Qar.
Import QacE Qgo Qxt Qtk Q2f QgM Qef QxE QaY QaLL QaTb.
Open Scope N_scope.
Import Qbo6 QdLK.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(creation_handler d)h ->state_frame h=state_frame s ->pairs_ok(creation_handler d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
assert(Same:gas_cell s ev 168=gas_cell s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:linked_slot s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(rebase_child_rows_to_runtime s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(chain_regions s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QcJL.

Module QbfS.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qbz Qdc QeM Qex QNq QxN QaEy QaQ Qam.
Import Qaz Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qqk Qbk QQ3 Qgk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qave QasZ Qavf Qay5 Q8L QLQ Qas Qd7 Qor.
Import QbM QaE QbS QPT Qc9 Qate QafQ QaCz QuX.
Import QaCB QaCC QaCb QaCD Qrl QaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY QfE.
Import QY QT QU Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import QZ Qaq Qbg QaK Qak QHp Qq1 Qom QQ Qab Qaf7 Qai.
Import QJ Qac Qaf8 Qaa Qqy QN QpO Qha QG Qad Qbs Qae Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qc1.
Import Qak5 Qaf Qhb QNC QnD Qany QaW QnJ Qan QkA QlH Qaj.
Import QaI QaC Qa7 QEF QUO Q2V QYQ Qay Qqj QcP.

Import QauJ QaRh QaQt QKy Q49.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QJ QN Qao.

Import QaDz QaLQ QaM9 QaoV Qbvk QhS QaqN Qbt Qbc Qbq.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
 
 
Definition blue_pair:=function_body guestFn_pre_bls_pairing.
Definition pair_mark (p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_pairing_exec")p|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_pairing"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(excluded_entry pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=guest_table ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->calls_here c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(first_named_call pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_bls_pairing").
Lemma leaf_never_falls {F}(s t:state 64 F) name:evaluate(nullary_leaf name,s)=(None,t) ->False.
Proof.
unfold nullary_leaf;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s)) as [[o|] u];[discriminate|].
rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name (s u:state 64 F):evaluate(If(pre_guard i)(nullary_leaf name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s (pre_guard i)) as [[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn [evaluate_body];congruence].
Qed.
Fixpoint last_free p (plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name (s x:state 64 F) c a:lreach(nullary_leaf name)s c x ->calls_here c check_name a ->x=s.
Proof.
intros L Here;unfold nullary_leaf in L;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(first_lchild _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p (plan:pre_plan p):last_free p plan=true ->forall (s x:state 64 F) c a,lreach p s c x ->calls_here c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn [last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(no_call_reach _ _ _ _ _ _ L Here Free).
- unfold pre_arm in L;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(first_lchild _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(no_call_reach _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ pre_route=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match blue_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=guest_table ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(child_code _ _ _ _ C Edge)as Cu.
destruct blue_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(excluded_reach pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=guest_table ->frame_values s ->pairs_ok pre_body s.
Proof.
intros C V;refine(pairs_lexical [check_name] pre_body s C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ pre_route route_free _ _ _ _ L Here)as ->.
assert(b=blue_pair)as -> by(rewrite(Qc8.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _ (C:code(set_locals ls(dec_clock s))=guest_table) In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QbfS.

Module Qb8v.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qbz Qdc QeM Qex QNq QxN QaEy QaQ Qam.
Import Qaz Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qqk Qbk QQ3 Qgk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qave QasZ Qavf Qay5 Q8L QLQ Qas Qd7 Qor.
Import QbM QaE QbS QPT Qc9 Qate QafQ QaCz QuX.
Import QaCB QaCC QaCb QaCD Qrl QaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY QfE.
Import QY QT QU Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import QZ Qaq Qbg QaK Qak QHp Qq1 Qom QQ Qab Qaf7 Qai.
Import QJ Qac Qaf8 Qaa Qqy QN QpO Qha QG Qad Qbs Qae Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qc1.
Import Qak5 Qaf Qhb QNC QnD Qany QaW QnJ Qan QkA QlH Qaj.
Import QaI QaC Qa7 QEF QUO Q2V QYQ Qay Qqj QcP.

Import QauJ QaRh QaQt QKy Q49.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QJ QN Qao.

Import QaDz QaLQ QaM9 QaoV Qbvk QhS QaqN Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import QbfS Qrc QoT Qa4 QaqN Qbt Qbl Qag.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->calls_here site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->finish_or_error o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f ||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f ||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_bls_pairing").
Example entry_checked:forallb(excluded_entry run_site below)(functions guestAst)=true /\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=guest_table ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->calls_here site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true) by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct entry_checked as(Closed & Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a) _ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t r (path_code _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(path_code _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(arithmetic_reader_sound 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=guest_table ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->gas_cell en msg 96=panSem.Word n ->
gas_cell en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical [strlit "run_precompile"] prologue en C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(lreach_reached _ _ _ _ L)as At;pose proof(path_code _ _ C _ _ At)as Cx.
assert(b=pre_body)as -> by(rewrite(Qc8.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold gas_cell in *;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=guest_table ->
(forall p,reached start_body entry prologue p ->state_frame p=state_frame entry ->pairs_ok prologue p) ->pairs_ok start_body entry.
Proof.
intros C All.
refine(pairs_lexical [strlit "frame_prologue"] start_body entry C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qc8.entry_body x _ _ _ _ _(path_code _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qb8v.

Module Qcts.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qbz Qdc QeM Qex QNq QxN QaEy QaQ Qam.
Import Qaz Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qqk Qbk QQ3 Qgk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qave QasZ Qavf Qay5 Q8L QLQ Qas Qd7 Qor.
Import QbM QaE QbS QPT Qc9 Qate QafQ QaCz QuX.
Import QaCB QaCC QaCb QaCD Qrl QaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY QfE.
Import QY QT QU Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import QZ Qaq Qbg QaK Qak QHp Qq1 Qom QQ Qab Qaf7 Qai.
Import QJ Qac Qaf8 Qaa Qqy QN QpO Qha QG Qad Qbs Qae Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qc1.
Import Qak5 Qaf Qhb QNC QnD Qany QaW QnJ Qan QkA QlH Qaj.
Import QaI QaC Qa7 QEF QUO Q2V QYQ Qay Qqj QcP.

Import QauJ QaRh QaQt QKy Q49.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QJ QN Qao.

Import QaDz QaLQ QaM9 QaoV Qbvk QhS QaqN Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import QbfS Qrc QoT Qa4 QaqN Qbt Qbl Qag.
Local Opaque evaluate guest_table guestAst.
Import Qb8v QJI Qaq0 QazF QqN QVv QS8 QiY.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
 
Theorem transfer_cells input ctxt s0 k lower (entry en:S) cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start start_body entry ->late_run lower start_body entry ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->readable_start_mode entry child cr msg ->
reached start_body entry prologue en ->state_frame en=state_frame entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(start_body,entry)))).
{ destruct(evaluate(start_body,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(readable_paid_prologue_word input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:active_child en child)by(change(active_child(state_frame en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:fresh_logs_above en child(cr+n2w 103)%w).
{ apply(fresh_log_fields_memory_frame entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->calls_here site(strlit "emit_transfer_log")args ->fresh_logs_above x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(fresh_log_fields_memory_frame en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(returning_prologue_prefix_cell input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(creation_emitter_record input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia) High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more (z p:S)m child:=exists entry cr,reached open_target z start_body entry /\reached start_body entry prologue p /\state_frame p=state_frame entry /\
scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child(cr+n2w 103)%w /\
gas_cell p child 64=gas_cell z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached open_target z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical [strlit "frame_start"] open_target z (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Em) Fr
ltac:(rewrite Ge;exact Ev) ltac:(rewrite Ge;exact Cur) ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & Lo & Gap & Cut & Link & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=start_body)by(rewrite(Qc8.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(state_frame p=state_frame x)in Ep.
 
assert(Gas:gas_cell x child 64=gas_cell z m 40).
{ pose proof Ar as(hp0 & fp & sp & (_ & Fp & Sp) & Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & _ & Low0 & _).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:continuation_word op)by(exists rec;rewrite Ge;exact Cur).
pose proof(returned_frame_open_length op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(load_cell_word op m 120)Open)as Length.
destruct(frame_open_message_memory op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(load_cell_word op m 120)Length(load_cell_word op m 40)(load_cell_word op m 48)Open)as(c1 & _ & Same & _ & _ & _ & G64 & _).
injection Same as <-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
unfold gas_cell at 1;rewrite Keep.
- change(gas_cell opened child 64=gas_cell z m 40);rewrite G64,<-(load_cell_word op m 40);unfold gas_cell;now rewrite Me.
- intros(i & I & Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp) _ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(state_frame p));rewrite Ep;exact Mx|].
split;[unfold active_child;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold gas_cell;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold heap_ptr_at;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+ apply(fresh_log_fields_memory_frame x _ _ _ Fc Fresh);intros cell _;reflexivity.
+ unfold gas_cell at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context (cacheTag:storage_pin).
Theorem open_site_pairs ws kb X input ctxt s0 k lower (z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start open_target z ->late_run lower open_target z ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
gas_cell z m 16=panSem.Word sender ->gas_cell z m 32=panSem.Word recipient ->
readable_key bs tx msg fence first z sender ->readable_key bs tx msg fence first z recipient ->
gas_cell z m 96=panSem.Word size ->gas_cell z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok open_target z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R (Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G) (entry & cr & Re & Rp & Ep & Lo & Gap & Cut & Order & Fresh & G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:indexed_transfer_tables op bs pl rows n bo arr tx log builder msg fence first).
{ refine(indexed_transfer_tables_same_data z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold memory_globals;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop)) Open G ltac:(rewrite Me;exact Lower) Top)as(Switch & Te & J).
assert(Pass:preserves_reservations z p bs tx msg fence first).
{ exact(preserve_reservations_trans z op p _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:pinned_bundle cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(world_bundle cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(indexed_transfer_tables_same_data p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@memory_globals _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite <-Eg,J,Ge;exact Journal|].
split;[unfold gas_cell;rewrite <-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold gas_cell;rewrite <-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,readable_key bs tx msg fence first z key ->readable_key bs tx msg fence first entry key).
{ intros key K0;apply(readable_key_keep p entry);[intros Ow;apply owning_state_frame;exact(eq_sym Ep)|exact(readable_key_keep z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold active_child;rewrite <-Eg;exact Act) Fc ltac:(unfold gas_cell;rewrite <-Eme;exact Link) Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a [->|[->| ->]];apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616 in *;lia);lia.
Qed.
End Pins.
End Qcts.

Module Qctt.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qdc QeM Qex QNq QxN QaEy QaQ Qam Qaz.
Import Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qbk QQ3 Qgk Qave QasZ Qavf Qay5 Q8L QLQ.
Import Qas Qd7 Qor QbM QaE QbS QPT Qc9 Qate QafQ.
Import QaCz QuX QaCB QaCC QaCb QaCD Qrl QaS Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qak5.
Import Qaf QnD QaW QnJ Qan QaI QaC Qa7 QEF QUO Q2V QYQ.
Import Qay QauJ QaQt QKy Q49 Qa0w Qti Qk3 Qab2 Qa33.
Import Qte QaL Qcz MessageFields Qat Qbz Qa5 QeC Qa8 QaF QaN Qqs Qg1.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY Qc1.
Import QfE QY Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import Qbg QaK Qak QHp Qq1 Qom QcP Qab Qaf7 Qai QJ Qac.
Import Qaf8 Qaa Qqy QpO Qha QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ QaRh Qo5 QmY Qlm QaM QlS Qu5 Qqg.
Import QlH QkA QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE.
Import Qqk Qahh Qany Qp6 Qqj QaDz.

Import QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE Qqk Qahh Qany Qp6 Qqj.
Import QbhP.
Import QbPk QbIN QbAx QbCu QaDz QaYw QbfS Qb8v Qcts.
Import QaQu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(function_body guestFn_start_child).
Local Abbreviation message_site:=Qte.child_msg_site.
Theorem generic_slots (s x:S)c a ev empty:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach begin_generic s c x ->calls_here c(strlit "start_child")a ->
exists v,reached begin_generic s message_site v /\lreach message_site v c x /\same_slots call_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off [144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in L;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N2)|].
assert(Local:has_word y0(strlit "empty")empty) by(unfold y0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame y0 y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(lreach_dec_inv _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qhj.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as Du.
change(lreach(Seq depth_test (snd depth_parts))u c x)in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N1)|].
destruct(success_depth_test _ _ Guard) as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du (seq_right_run _ _ _ _ Guard))as Dr.
change(reached begin_generic s(snd depth_parts)u)in Dr;rewrite S1 in L4,Dr.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr (dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=guest_table)by exact(path_code _ _ Code _ _ Dt).
destruct(lexical_marker w0 x (strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr") _ c a (strlit "start_child") C0 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=guest_table)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x (strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr") _ c a (strlit "start_child") C1 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key clear_at_call=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(framed_sound key clear_at_call Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes (v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->frame_record ev ->
lreach message_site v c x ->calls_here c(strlit "start_child")a ->
forall g0 n0,has_word v(strlit "gas")g0 ->has_word v(strlit "in_size")n0 ->
exists m,has_word x(strlit "cm")m /\gas_cell x m 40=panSem.Word g0 /\gas_cell x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(lreach_reached _ _ _ _ L)as Visit.
unfold Qte.child_msg_site,begin_generic in L;rewrite actual_child_binding in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(child_message_globals en t fp sp val (proj1 M) Sp Fp Ord Body)as(m & -> & Low & High & Globals).
unfold launch_tail in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(forwarded_argument v vs ls rt g0 G0 Args Fn)as G1.
pose proof(size_argument v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold has_word in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as <-.
destruct(constructed_child_endowment en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1 & [= <-] & C40 & _).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(child_payload_fields en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2 & [= <-] & C96 & _).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=guest_table ->has_word e(strlit "kind")(n2w 1) ->
(reached child_body e open_target(ordinary_entry e) ->pairs_ok open_target(ordinary_entry e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical [strlit "frame_start"] child_body e C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(calls_one_here _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(skip_create_prelude e K))in Run;injection Run as <-.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ In) Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs (g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->
(forall z m,reached begin_generic g open_target z ->generic_open g z m ev rec ->gas_cell z m 40=panSem.Word gas ->gas_cell z m 96=panSem.Word size ->pairs_ok open_target z) ->
pairs_ok begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical [strlit "start_child"] begin_generic g (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2 & Rv2 & Lv2 & Slots2 & Gv2 & _).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2) ltac:(rewrite Gv2;exact Ev) ltac:(rewrite Gv2;exact Sp) ltac:(rewrite Gv2;exact Fp) ltac:(exact(proj1(proj2(proj2(proj2 Ord))))) Side Fr Lv2 Here gas size
ltac:(unfold has_word;rewrite Slots2 by(left;reflexivity);exact Gas) ltac:(unfold has_word;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' & Cm' & C40 & C96).
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev) ltac:(rewrite Gv;exact Sp) ltac:(rewrite Gv;exact Fp) Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
unfold has_word in Cm',Cm;rewrite Cm in Cm';injection Cm' as <-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rv(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz) _ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(ordinary_entry e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(ordinary_entry e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(ordinary_entry e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ce|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold has_word,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold has_word;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply ordinary_aligned_cell;rewrite <-(proj2 Mx);exact Dm0. }
unfold ordered_arenas;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(quiet_arguments_at_binding g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold has_word;rewrite Slots by(unfold transfer_keys;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context (cacheTag:storage_pin).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower (g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start begin_generic g ->late_run lower begin_generic g ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
pinned_bundle cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok begin_generic g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep) C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(reached_domain _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal) Cs Cr
(readable_key_keep g z _ _ _ _ _ sender Pass Sender)(readable_key_keep g z _ _ _ _ _ recipient Pass Recipient) C96 C40 Fit Cap).
Qed.
End Pins.
End Qctt.

Module Qc7u.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QUZ QaCw Qc5 QaT7 QaJC Qqy Qbs QoK.
Import Qbhn.
Import QbPg.

Import QmO QKV QaLj QaoB Qa8.

Import QVW.
Import QQ3.
Import Qahj Qade QCJ QiZ Qb5 Qbg Qjf QmN Qer Qbt QbJo QavF QUO Qks Qlm Qad Qae.
Import Qdy Q4V QaeG QaRt QaB QkS.
Import Qb6 Qqo QyW Qjr QlG QlS Qti Qkz Qav QIN QaL QfH Qa8C QYm Qqg.
Import QaYb QaiA Qaw.
Import Q1W QaL4 QaAp QaFE QavE Qpy Qi5 QaWL Qa2b Qa58 Qa7j QYd QpO.

Import Qa0S.
Import QbP Q98 QUj QfE QaqC QaWJ QwW QcP QeT Qa2c QaRZ QaPl QlY Qar Qa59.
Import Qbyo Qbu2 QbuY QbuZ QbuX QbuW Qbu1 Qbu0 QyP QaAq QaoL QaEt QxE Qbu Qbb1 QaT4 QaWK QaND QaB7 QaBd Qadf QbKu QbFU.
Import QacC Qjw Q8M QUC Q5O QY QU QaE5 Q17 QFt Qa4 Qlo QWo QbC QuN QNH QKd Qct Qc9 QaLv QaOy QaWO Qam0 Qa4I QuX QatV.
Import QapB.
Import Qm9 QEf QQJ QmQ QBA Qh3 Qdm Qap Qyb QbF Qaq QaK QaE Qb1 QbA QaR Qab QsZ QFz Qag Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QoC QmD Qnh QtK Qaa.
Import QFm Qvf Qqa Qrz QMx.
Import QT.
Import QaH.
Import QatG.
Import Q8y.
Import Qdp.
Import Qit.
Import QhL.

Import QgM.
Import QaRe.
Import QaxT.
Import Qmi QUi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import Qgo Qaf Qan QOU QafQ Qgk Qxt QaS Qtk Q2f Qs5 Qbhh Qom Qm6 QUL Qaf8 Qan8 Qaz Q3E Qax Qa7 QdM QbuT QbuU QbuV QbCb QatZ Qac0 Qakl QKy Q49.
Import QbM QbjP QbrH QbKv QbKw Qha Qa7k QFN QaqX Qay3 QY1 QPL QlH QkA QdS Qbl QJ9 QauJ QaTb QaZQ QbrI.
Open Scope N_scope.
Import ListNotations.
Import QaST QbBd Qbdw QaAm QUZ Qkp QhV QbdY QbfS Qb8u.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem paid_pairs input ctxt s0 k lower(s u h:S) op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body(opcode_decl op))h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->state_frame h=state_frame s ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let builder:=BuilderKeyBuffer buf in
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->tx_links s tx ->
len_aligned s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start begin_generic g ->(forall r t,evaluate(begin_generic,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok begin_generic g) ->
pairs_ok(function_body(opcode_decl op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals s)as MG.
pose proof(pin_tables cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=opcode_decl op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical [strlit "generic_call"](function_body f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(value_writer_sites input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>paid_record_writers o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl)) ltac:(discriminate 1) Here0)
L Here Enter)as(size & gas & Gas & Size & Fit & Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(function_body f0)h begin_generic en)by exact(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached frame_dispatch_call s(function_body f0)h1 ->state_frame h1=state_frame s ->evaluate(before_mark funds_mark(function_body f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\indexed_transfer_tables pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq1:memory_globals h1=memory_globals s)as MG1.
assert(Ah:guest_arenas h1)by(unfold guest_arenas,arena_pointers;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1) Fr Gap (executing_stack_data s h1 ev rec MG1 Ex) Before After
(buffer_data_transfer s h1 ev MG1 Buf) Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr (tx_links_frame s h1 tx Lk MG1(f_equal (@memaddrs 64 _)Eq1)(f_equal (@be 64 _)Eq1)) Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(paid_sender_result_cut input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op (path_mapped _ _ _ _ Ms Hit1) Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(pin_transfer cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables_cut input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):memory_globals en=memory_globals pre)as Same.

assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(paid_keys_from_path h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(reached_domain _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,readable_key bs tx msg fence first pre addr ->readable_key bs tx msg fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx msg fence first addr _ K).
intros owns R.
refine(runtime_tables_heap_frame pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(executing_stack_data pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At) _ Aev Cur Em _ Sp Top _
(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables) _ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Rn)).
- unfold guest_arenas,arena_pointers;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(pinned_operand cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qc7u.

Module QdLL.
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
Import QapB Qgk.
Import QEf QQJ QiY Qc1 QBA Qh3 Qdm Qiy Qyb Qaq Qdl Qcq QcQ QsZ QxZ QFz Qkf Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QtK Qrl QQ2.
Import QFm Qvf QMx.


Import QatG.
Import Q8y.

Import Qit.
Import QhL.
Import Qha.
Import QgM.
Import Q49 QKy QatZ QaRe.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.




Import Qae Qaq.
Import QpQ Qih QZc QG7.
Import QuZ QrR.


Import Qa7.
Import QiS Qj2.
Import QaZ Qgz QcX QgU QaB QpV QbJ.
Import Qa0 QqB QbH QyB Qqb.
Import QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu.
Import Q6X Q7g Qaev QatE Qas5 QTQ QAH.
Import QWe Qabc QaqD QaBg Q4g QGf Q4C.
Import QHQ QQd QCj QWh QVa.
Import QUQ QU0 Qah7.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QGe QSZ.

Import QTD.

Import QU.



Import QbO.

Import QbF.
Import Qx6 Qdv Qeq.
Import QFo QEO QtC Qqd.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 Qfm QbA Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM.
Import Qy1 QqJ.

Import QMD QY QT Qah Qca Qd7 Qc8 QeV Qfc QfD Qcm Qor QZ Qsp Qpr QaK QwE QKM Qmn QAy QK6 QbS Qa4 QcP QaR Qxd Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC Qcn Qua QeB Qaa QaF Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI Qgu Qav Qdm QO8 QUl QtQ Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 Q4R Q4S.
Import QabH Qaud Q5E Q57 Q4D QI8 QzD QLX QQt QBn QC8 Qs3.
Import Qaoc.
Import Qdg.
Import QMx.
Import Q8x.
Import Qty.
Import Qy2.
Import QwS.
Import Qax.
Import QdM.
Import QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP.
Import QkO.
Import QeN QGb QdF.
Import QaQs QaM6 QaTa QaKW QaMj.
Import QaRf QatH QKy Q49.
Import QaxT Qgk.
Import Qmi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import QFN Qar.
Import QacE Qgo Qxt Qtk Q2f QgM Qef QxE QaY QaLL QaTb.
Import Qjf QUi Qc5 QoK QbM Qha QaZQ QbdY QaYw.
Open Scope N_scope.
Import Qkp QhV QbfQ QbfS Qctt Qc7u.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->fst(evaluate(frame_dispatch_call,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached frame_dispatch_call s(function_body(opcode_decl op))h ->state_frame h=state_frame s ->pairs_ok(function_body(opcode_decl op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(chain_regions s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After (path_mapped _ _ _ _ M Site) Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(tx_links_of s _ _ _ _ _ _ _ _ _ _ _ _ Indexed) Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(chain_regions s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga (proj1(proj1(nested_frame_geometry _ _ _ Nest))) Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdLL.

Module QdLM.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qdc QeM Qex QNq QxN QaEy QaQ Qam Qaz.
Import Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qbk QQ3 Qgk Qave QasZ Qavf Qay5 Q8L QLQ.
Import Qas Qd7 Qor QbM QaE QbS QPT Qc9 Qate QafQ.
Import QaCz QuX QaCB QaCC QaCb QaCD Qrl QaS Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qak5.
Import Qaf QnD QaW QnJ Qan QaI QaC Qa7 QEF QUO Q2V QYQ.
Import Qay QauJ QaQt QKy Q49 Qa0w Qti Qk3 Qab2 Qa33.
Import Qte QaL Qcz MessageFields Qat Qbz Qa5 QeC Qa8 QaF QaN Qqs Qg1.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY Qc1.
Import QfE QY Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import Qbg QaK Qak QHp Qq1 Qom QcP Qab Qaf7 Qai QJ Qac.
Import Qaf8 Qaa Qqy QpO Qha QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ QaRh Qo5 QmY Qlm QaM QlS Qu5 Qqg.
Import QlH QkA QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE.
Import Qqk Qahh Qany Qp6 Qqj QaDz.

Import QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE Qqk Qahh Qany Qp6 Qqj.
Import QbhP.
Import QcJv Qctt QbPk QbIN QbAx QbCu QaDz QaYw QbfS Qb8v Qcts.
Import QaQu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->quiet_transfer en msg ->
gas_cell en msg 96=panSem.Word n ->gas_cell en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(quiet_excludes_move_ether en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(quiet_excludes_emit_transfer_log en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->quiet_transfer z m ->
gas_cell z m 96=panSem.Word size ->gas_cell z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm (flag & Flag & Q) Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R (Mp & Act & Fc & Link & Upper & _) (entry & cr & _ & _ & _ & _ & _ & _ & _ & _ & G64).
assert(D:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm) _(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(frame_record_slot_domain p child Mp Fc 112 ltac:(lia) ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->quiet_generic_arguments g ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _ (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _) C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdLM.

Module QdLN.
Import byte.
Import Qpu QaC9 QaBB QjU QazZ Qacl Qaym QlY QuT QeR.
Import QbC Qbl Q2U QacD Qaxp Qafi Qh4 QKm Qcb.
Import Qa6 Qdc QeM QNq QxN QaEy Qam Qbv Qs0 Qawm.
Import Qar1 QaOH QaJa QaEb Qc6 Qi7 Qhe Qqu Qjl.
Import Qkl QGd QIh Qayg Qbk Qave QasZ Qavf Qay5 Q8L.
Import QLQ QbM QPT Qate QafQ QaCz QuX QaCB QaCC.
Import QaCb QaCD QaS Q3E Qarx Qav3 Qbx QaEX QaAn.
Import QIc Qak5 QnD QaW QnJ Qan QaI QaC QEF QUO Q2V.
Import QYQ QaQt Qa0w Qti Qk3 Qab2 Qa33 Qte Qcz MessageFields.
Import Qat Qa5 QeC Qa8 Qqs Qg1 Qa1 QanG QUj Qayh Q8M.
Import QaCv QawE Qasz Qadf QfE Qm6 QaDj QaaD QaqC QaCy QaGD QUL.
Import QHp Qq1 Qom Qaf7 Qaf8 QbQ Qatm Qxv QatI Qauy QatJ QatK QaRh.
Import Qo5 QmY QaM QlS Qu5 QkA QtV Qrr QrZ QVi QDW.
Import QNC Qhb QkE Qqk Qahh Qany Qp6 QbhP QbW QiE QagS.
Import QdT QgY Q7S Qafq QaL Qbu Qb5 Qf8 Qbo QgX QaU.
Import QvY QbE Qe5 Qaab QU2 QhF Q69 Qqg QQ3 Qjw QUZ QaCw.
Import Qay3 QlG Qbg Qjf QKd QaT7 QJ9 QavF QaJC Qqy.
Import Qlm Qbs QoK.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QapB QEf QQJ Qh3 Qyb QsZ QFz Qask Q9u Q6Z Q48.
Import Q47 Q28 Q5o QaJF QtK QFm Qvf QatG Q8y.
Import Qit QhL Qha QaRe Q4T Qr1 QMO Qii Qv8.
Import QMf QY3 QNp QWg QMX Qim Qaw Qc5 QjH.
Import Qd5 QAR Qag QSd QWY QLb QBa QtJ QGF QoC.
Import QmD QNY QJJ QW3 QYT QQD Qqa Qrz Qqt QjX.
Import QSp QOu QLs QLZ QYo QMl QaH.
Import QMA QLl Q0u QZd Q0m QI3 QYV QNh.
Import QOb Q0G Qra Qae Qaq QpQ Qih QZc QG7 QuZ.
Import QrR Qa7 QiS Qj2 QaZ Qgz QcX QgU QaB QpV QbJ Qa0.
Import QqB QbH QyB Qqb QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu Q6X Q7g Qaev QatE Qas5 QTQ.
Import QAH QWe Qabc QaqD QaBg Q4g QGf Q4C QHQ QQd.
Import QCj QWh QVa QUQ QU0 Qah7 QaO Qaz QMv.
Import QTm QQB QSR QaE QTl QTE QRU QP1 QS0 QGe QSZ.
Import QTD QU QbO QbF Qx6 Qdv Qeq QFo QEO QtC Qqd.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH Qxe QHk Qad QuW QMQ.
Import Qbh QFr QHr Qap QOT Qr8 QsA QmQ QbD QIH QjA.
Import QPZ Qer QzI Qb1 Qfm QbA Qaj QrS Qvd QME Qdo.
Import Qc9 QcL Qbr Qbb QaA Qvw Qc0 QdU QaV.
Import QBA QiM QSM Qy1 QqJ QMD QY QT Qah Qca Qd7 Qc8.
Import QeV Qfc QfD Qor QZ Qsp Qpr QaK QwE QKM.
Import Qmn QAy QK6 QbS Qa4 QcP QaR Qxd.
Import Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT.
Import Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC.
Import Qcn Qua QeB Qaa QaF Qrc QGE QsB Qjt Qos QKf.
Import Qao Qau Qox Qm9 Qyz QsF QQI Qgu Qav QO8 QUl QtQ.
Import Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q QNy.
Import QNd Qnh QRW QCD Qzh.
Import QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7.
Import Q4R Q4S QabH Qaud Q5E Q57 Q4D QI8 QzD QLX.
Import QQt QBn QC8 Qs3 Qaoc Qdg QMx Q8x Qty Qy2.
Import QwS Qax QdM QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP QkO.
Import QeN QGb QdF QaQs QaM6 QaTa QaMj QaRf QatH.
Import QKy Q49 QaxT Qgk Qmi QUi QhY QiY Qc1 Qas.
Import Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai.
Import QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf.
Import QzQ QaQ QN QG QgD QQ2 Q2C Qay QFN Qar QacE Qgo.
Import Qxt Qtk Q2f QgM Qef QxE QaY QaTb Qawj QaRt QmK.
Import QmN Qcm Q4V QpO Qdm QauJ QlH QaKW QaLL.

Import QaDz QaYw.
Open Scope N_scope.
Import ListNotations.
Import Qa8T QbfS QdLM Qb8u.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(function_body(opcode_decl(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(quiet_body b)h ->state_frame h=state_frame s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->calls_here c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:state_frame h=state_frame x)by(rewrite Eq;exact Begin).
assert(Dh:memory_globals h=memory_globals x)by exact(f_equal(@memory_globals _)Eh).
pose proof(executing_stack_data x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(executing_scratch_ptr h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(quiet_shape b)as(_ & _ & _ & Ok & Kc).
refine(pairs_lexical [strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0 & gas0 & Gas0 & Size0 & Fit0 & Few0).
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(lreach_reached _ _ _ _ L)as Ry.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=begin_generic)as ->.
{ rewrite(Qc8.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower begin_generic g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(begin_generic,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(generic_arenas input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:opcode_decl(quiet_op b)=guestFn_op_staticcall \/opcode_decl(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(opcode_decl(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(run_keeps_key _ _ (proj2 active_writer_table)(started_prefix(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:quiet_generic_arguments g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(handler_generic_arguments(quiet_op b)y vs begin_generic ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(installed_frame_words input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdLN.

Module QdLO.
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
Import QapB Qgk.
Import QEf QQJ QiY Qc1 QBA Qh3 Qdm Qiy Qyb Qaq Qdl Qcq QcQ QsZ QxZ QFz Qkf Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QtK Qrl QQ2.
Import QFm Qvf QMx.


Import QatG.
Import Q8y.

Import Qit.
Import QhL.
Import Qha.
Import QgM.
Import Q49 QKy QatZ QaRe.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.




Import Qae Qaq.
Import QpQ Qih QZc QG7.
Import QuZ QrR.


Import Qa7.
Import QiS Qj2.
Import QaZ Qgz QcX QgU QaB QpV QbJ.
Import Qa0 QqB QbH QyB Qqb.
Import QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu.
Import Q6X Q7g Qaev QatE Qas5 QTQ QAH.
Import QWe Qabc QaqD QaBg Q4g QGf Q4C.
Import QHQ QQd QCj QWh QVa.
Import QUQ QU0 Qah7.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QGe QSZ.

Import QTD.

Import QU.



Import QbO.

Import QbF.
Import Qx6 Qdv Qeq.
Import QFo QEO QtC Qqd.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 Qfm QbA Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM.
Import Qy1 QqJ.

Import QMD QY QT Qah Qca Qd7 Qc8 QeV Qfc QfD Qcm Qor QZ Qsp Qpr QaK QwE QKM Qmn QAy QK6 QbS Qa4 QcP QaR Qxd Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC Qcn Qua QeB Qaa QaF Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI Qgu Qav Qdm QO8 QUl QtQ Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 Q4R Q4S.
Import QabH Qaud Q5E Q57 Q4D QI8 QzD QLX QQt QBn QC8 Qs3.
Import Qaoc.
Import Qdg.
Import QMx.
Import Q8x.
Import Qty.
Import Qy2.
Import QwS.
Import Qax.
Import QdM.
Import QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP.
Import QkO.
Import QeN QGb QdF.
Import QaQs QaM6 QaTa QaKW QaMj.
Import QaRf QatH QKy Q49.
Import QaxT Qgk.
Import Qmi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import QFN Qar.
Import QacE Qgo Qxt Qtk Q2f QgM Qef QxE QaY QaLL QaTb.
Import Qjf QUi Qc5 QoK QbM Qha QaZQ QbdY QaYw.
Open Scope N_scope.
Import Qkp QhV QbfQ QbfS Qctt Qc7u.
Import QaT QbBc Qa8T Qb8u QdLN.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->fst(evaluate(frame_dispatch_call,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002) ->eval s frame_opcode_fetch=Some(ValWord(n2w(quiet_op b))) ->
reached frame_dispatch_call s(function_body(opcode_decl(quiet_op b)))h ->state_frame h=state_frame s ->pairs_ok(function_body(opcode_decl(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(executing_stack_data x s ev rec(f_equal(@memory_globals _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(quiet_pricing_writes input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdLO.

Module QdLP.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qdc QeM Qex QNq QxN QaEy QaQ Qam Qaz.
Import Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qbk QQ3 Qgk Qave QasZ Qavf Qay5 Q8L QLQ.
Import Qas Qd7 Qor QbM QaE QbS QPT Qc9 Qate QafQ.
Import QaCz QuX QaCB QaCC QaCb QaCD Qrl QaS Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qak5.
Import Qaf QnD QaW QnJ Qan QaI QaC Qa7 QEF QUO Q2V QYQ.
Import Qay QauJ QaQt QKy Q49 Qa0w Qti Qk3 Qab2 Qa33.
Import Qte QaL Qcz MessageFields Qat Qbz Qa5 QeC Qa8 QaF QaN Qqs Qg1.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY Qc1.
Import QfE QY Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import Qbg QaK Qak QHp Qq1 Qom QcP Qab Qaf7 Qai QJ Qac.
Import Qaf8 Qaa Qqy QpO Qha QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ QaRh Qo5 QmY Qlm QaM QlS Qu5 Qqg.
Import QlH QkA QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE.
Import Qqk Qahh Qany Qp6 Qqj QaDz.

Import QtV Qrr Q69 QrZ QVi QDW QNC Qhb QkE Qqk Qahh Qany Qp6 Qqj.
Import QbhP.
Import QbPk QbIN QbAx QbCu QaDz QaYw QbfS Qb8v Qcts.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaO QiE Qav QgY Qis Qbu Qax Qdv Qawj QAh Qm6 QUL Q8M QaCv QauJ QbjP Qctt QcJw.
Import QaQu.
 
Local Abbreviation creation_calls:=(calls_one[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]gc_rest2=Some creation_message /\
excludes_site(calls_one[strlit "start_child"])(fun _=>true)(before_mark message_mark gc_rest2)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(excluded_entry message_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry message_mark init_only)(functions guestAst)=true /\excludes_site message_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach gc_body g c x ->calls_here c(strlit "start_child")args ->
exists m,reached gc_body g gc_rest2 m /\lreach gc_rest2 m c x.
Proof.
intros L Here.
pose proof(calls_one_here[strlit "increment_nonce";strlit "start_child"] _ _ _ Here eq_refl)as Want.
pose proof(calls_one_here[strlit "start_child"] _ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1 & Rej & F2 & Fc & _ & _ & _ & _ & End1 & End2 & _).
destruct gc_cut1 as(C1 & S1);destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_body gc_t1 g c x C1 F1 Want L)as(v & pre & In & _ & Rv & _).
rewrite S1 in In,Rv.
destruct(lreach_seq_inv _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
{ discriminate Want. }
{ exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest1 gc_t2 v c x C2 F2 Want Tail)as(w & pre2 & In2 & _ & Rw & _).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(lreach_seq_inv _ _ _ _ _ In2)as[(-> & _)|[Bad|(z & Test2 & Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & y & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)creation_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn [creation_actuals extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start gc_body g0 ->lower<=clock x ->
lreach gc_body g0 c x ->calls_here c(strlit "start_child")args ->
exists m,has_word x(strlit "cm")m /\gas_cell x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g & Rg & L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut & Free).
destruct(cut_state(calls_one[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest2 _ g c x Cut Free
(calls_one_here[strlit "start_child"]_ _ _ Here eq_refl)L)as(v & pre & Lv & Path & Rv & _).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold creation_message in Lv.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Lv)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 Mv)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in *.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1 & T2 & T3).
assert(Ar:guest_arenas v).
{ refine(paired_source_arena message_mark start v creation_message lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Ord & _)).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(child_code_field en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m & -> & C104 & _).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold creation_begin in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(_ & E);first[exact E|exact(eq_sym E)].
- exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdLP.

Module QdLQ.
Import byte.
Import Qpu QaC9 QaBB QjU Qag Q9u QazZ Qacl QapB Qask Qaym.
Import QlY QaY QuT QeR Qax QbC Qbl Q2U Qj2 QacD.
Import Qaxp Qafi Qh4 Qav QaV Qbb QKm Qcb Qbr Qa4.
Import Qa6 Qbz Qdc QeM Qex QNq QxN QaEy QaQ Qam.
Import Qaz Qbv QFN QxE Qar Qs0 Qawm Qar1 QaOH QaJa.
Import QaEb QdR Qc6 Qi7 Qhe Qqu Qjl Qkl QGd Qpr QIh.
Import Qayg Qqk Qbk QQ3 Qgk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qave QasZ Qavf Qay5 Q8L QLQ Qas Qd7 Qor.
Import QbM QaE QbS QPT Qc9 Qate QafQ QaCz QuX.
Import QaCB QaCC QaCb QaCD Qrl QaS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanG Qjw QUj Qayh Q8M QaCv QawE Qasz Qadf QiY QfE.
Import QY QT QU Qm6 QaDj QaaD QaqC QaCy QaGD QUL Qdm Qap QaT.
Import QZ Qaq Qbg QaK Qak QHp Qq1 Qom QQ Qab Qaf7 Qai.
Import QJ Qac Qaf8 Qaa Qqy QN QpO Qha QG Qad Qbs Qae Q3E.
Import Qarx Qav3 Qbx QaEX QaAn Qah Qc8 QdM QIc Qc1.
Import Qak5 Qaf Qhb QNC QnD Qany QaW QnJ Qan QkA QlH Qaj.
Import QaI QaC Qa7 QEF QUO Q2V QYQ Qay Qqj QcP.

Import QauJ QaRh QaQt QKy Q49.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbl QT QU Qax QcO Qex Qag Qaf Qan QJ QN Qao.

Import QaDz QaLQ QaM9 QaoV Qbvk QhS QaqN Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import QbfS Qrc QoT Qa4 QaqN Qbt Qbl Qag.
Local Opaque evaluate guest_table guestAst.
Import Qb8v QU Qaj QauJ QKy Qb8o QaL Qbu Q3M QrZ QaM Qat.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq prologue_prefix prologue_dispatch.
Definition ca_body:=match prologue_dispatch with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(calls_one[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)after_msg) /\
prologue_dispatch=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body /\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest /\hasc(strlit "run_precompile")ca_rest=false /\
prefix_target dispatch_site[strlit "msg"]after_msg=Some prologue_dispatch /\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true /\
forallb(excluded_entry dispatch_site below)(functions guestAst)=true /\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=guest_table ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_ & _ & _ & _ & _ & _ & Closed & Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a) _ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t r (path_code _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(path_code _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(arithmetic_reader_sound 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E] end.
rewrite W in E;injection E as <-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical [strlit "run_precompile"] prologue en C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1 & S2 & S3 & No & Cut & Free & _ & _).
rewrite S1 in L.
destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(y & Skip & L1)]].
{ contradiction Here. }
{ exact(no_call_reach _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L1)as[(-> & _)|(v0 & Got & Sh & L2)];[contradiction Here|].
pose proof(gas_address_eval en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
pose proof(calls_one_here[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg prologue_dispatch s c x
ltac:(vm_compute;reflexivity) Free Q L2)as(v & pre & Lv & Path & Rv & _).
destruct(path_slots _ _ _ _ _ _ Path _ Cut)as(_ & Slots).
assert(Mv:has_word v(strlit "msg")msg).
{ unfold has_word;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v prologue_dispatch(eq(msg+n2w 104)%w)C _ (reached_trans _ _ _ _ _ _ R2 Rv) ltac:(vm_compute;reflexivity) _ eq_refl);intros a <-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(lreach_dec_inv _ _ _ _ _ _ _ Lv)as[(-> & _)|(ca & Lca & _ & L3)];[contradiction Here|].
pose proof(increment_eval v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(lreach_if_inv _ _ _ _ _ _ In)as[(-> & _)|(w & Guard & In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as <-.
exact(no_call_reach _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(no_call_reach _ _ _ _ _ _ In Here No).
Qed.
End QdLQ.

Module QdLR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qaj QaU.
Import QaKI QkE Qdm QbNJ QVi QDW Qag Qbx.
Import Qbab.

Import QYQ Qave QasZ Qavf Qay5 Q8L QiY Qc1 QLQ QT Qah Qd7 Qc8 Qor Qap QbM Qbg QaK QbS QcP QPT Qaf QaCz QuX QaCB QaCC QaCb QaCD Qrl QUO Qha Qad Qbs QaS.

Import Qgk QQ3.
Import Qjw QUj QaDb QOU QfE Qas QY Qhb QU Qal6 QaaD QaFX QUL QaT QZ Qaq Qak QaE QuN QNH QQ QaQc Qab Qai QNC QJ Qc9 Qac Qate Qaqk QaMR QafQ Qam0 Qa0T QaOu Qaf8 Qaa QN QpO QG Qany Qaz Qay QFN QxE Qar Qbjo.
Import Qa4p Qa9R Qa7 QkA QlH Qax Qan Qex QwW QauJ QbjP QaRh Qcs4 Qb8b QaQt Qb8c Qb8d Qb8e Qb8f Qchz Qac0 Qakl QKy Q49 Q3E Qak5 QdM Q2V QEF QaAn.
Open Scope N_scope.
Import ListNotations.
Import Qaq0 QbrH QbfS Qb8v Qcts QdLQ.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation root:=(function_body guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower (a u w e:S) ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->QJ.entry_call w(strlit "start_child")sc_args p ls rt ->
(exists m,has_word w(strlit "cm")m /\gas_cell w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal ((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Entry (mz & Cmz0 & Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached sc_call w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(start_scalar_inputs w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QaKI.create_args=Some vs)in A.
cbn[QaKI.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(function_body guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:has_word en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:has_word en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:has_word en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:has_word en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=ordinary_entry en0).
assert(Frame:state_frame s=state_frame w)by reflexivity.
assert(Seed:launch_index s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(prelude_frame_tables w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(created_key_keep w s _ _ _ _ _ _(preserve_reservations_frame w s b1 t1 msg f1 i1 Frame)R)].
- unfold has_word;rewrite Loc by discriminate;exact Mse.
- unfold has_word;rewrite Loc by discriminate;exact Fse. }
assert(Kind:has_word s(strlit "kind")(n2w 2)).
{ unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical [strlit "frame_start"](function_body guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(calls_one_here _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached frame_dispatch_call a child_prelude s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:creation_locals en0 z).
{ apply creation_init_locals;[exact Kie|].
pose proof Pre as Step1;change(evaluate(child_prelude,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:scalar_locals z(strlit "csnap"::resume_args)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold has_word;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent_cut input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
pose proof(creation_prelude_packet_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(creation_prelude_bundle_cut cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
pose proof(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:has_word z(strlit "cm")m)by(unfold has_word;rewrite NamesS by auto;exact Cm).
assert(Kz0:has_word z(strlit "kind")(n2w 2))by(unfold has_word;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ Lz))as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lz)Here En)as AtB.
assert(b=function_body guestFn_frame_start)as ->.
{ rewrite(Qc8.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell)) Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ Lz)).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit (proj1 journal_globals_fixed));exact Journal. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite frame_slot_offset by lia;lia]. }
assert(ReadZ:readable_key bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:pinned_bundle cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(world_bundle cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:has_word s(strlit "cm")m0)by(unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:gas_cell entry m 104=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold gas_cell;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,gas_cell en1 q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(function_body guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite frame_slot_offset by lia;lia.
Qed.
End TrackCache.
End QdLR.

Module QdLS.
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
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QQ3.
Import QacC Qjw Q8M QUC Q5O QY QU QaE5 Q17 QFt Qa4 Qlo QWo QbC QuN QNH QKd Qct Qc9 QaLv QaOy QaWO Qam0 Qa4I QuX QatV.
Import QxE Qar.
Import QapB.
Import Qm9 QEf QQJ QmQ QBA Qh3 Qdm Qap Qyb QbF Qaq QaK QaE Qb1 QbA QaR Qab QsZ QFz Qag Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QoC QmD Qnh QtK Qaa.
Import QFm Qvf Qqa Qrz QMx.
Import QT.
Import QaH.
Import QatG.
Import Q8y.
Import Qdp.
Import Qit.
Import QhL.
Import Qha.
Import QgM.
Import QaRe.
Import QaxT.
Import Qmi QUi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import Qgo Qaf Qan QOU QafQ Qgk QFN Qxt QaS Qtk Q2f Qs5 Qbhh Qom Qm6 QUL Qaf8 Qan8 Qaz Q3E Qax Qa7 QdM QbuT QbuU QbuV QauJ QbCb QbrH QatZ Qac0 Qakl QKy Q49.
Open Scope N_scope.
Import ListNotations.
Import QcP QaTb QbfS QdLP QdLR Qav.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(creation_handler d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
refine(pairs_lexical [strlit "generic_create"](creation_handler d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(lreach_reached _ _ _ _ L)as Rc.
assert(b=gc_body)as ->.
{ rewrite(Qc8.entry_body caller _ _ _ _ _(path_code _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(creation_packet_prefix_at_cut root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(receipt_handler_sender_cut input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(creation_bundle_prefix_at_cut cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(account_snapshot_frame a pre en bs tx Eq Spre))].
refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(packet_reservations_trans a pre en _ _ _ _ _ _ Pass(packet_reservations_frame pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@memory_globals HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical [strlit "start_child"]gc_body en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(lreach_reached _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qav.declaration_base _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=sc_args)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdLS.

Module QdLT.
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
Import QapB Qgk.
Import QEf QQJ QiY Qc1 QBA Qh3 Qdm Qiy Qyb Qaq Qdl Qcq QcQ QsZ QxZ QFz Qkf Qask Q9u Q6Z Q48 Q47 Q28 Q5o QaJF QtK Qrl QQ2.
Import QFm Qvf QMx.


Import QatG.
Import Q8y.

Import Qit.
Import QhL.
Import Qha.
Import QgM.
Import Q49 QKy QatZ QaRe.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.




Import Qae Qaq.
Import QpQ Qih QZc QG7.
Import QuZ QrR.


Import Qa7.
Import QiS Qj2.
Import QaZ Qgz QcX QgU QaB QpV QbJ.
Import Qa0 QqB QbH QyB Qqb.
Import QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu.
Import Q6X Q7g Qaev QatE Qas5 QTQ QAH.
Import QWe Qabc QaqD QaBg Q4g QGf Q4C.
Import QHQ QQd QCj QWh QVa.
Import QUQ QU0 Qah7.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QGe QSZ.

Import QTD.

Import QU.



Import QbO.

Import QbF.
Import Qx6 Qdv Qeq.
Import QFo QEO QtC Qqd.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 Qfm QbA Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM.
Import Qy1 QqJ.

Import QMD QY QT Qah Qca Qd7 Qc8 QeV Qfc QfD Qcm Qor QZ Qsp Qpr QaK QwE QKM Qmn QAy QK6 QbS Qa4 QcP QaR Qxd Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QmC Qcn Qua QeB Qaa QaF Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI Qgu Qav Qdm QO8 QUl QtQ Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 Q4R Q4S.
Import QabH Qaud Q5E Q57 Q4D QI8 QzD QLX QQt QBn QC8 Qs3.
Import Qaoc.
Import Qdg.
Import QMx.
Import Q8x.
Import Qty.
Import Qy2.
Import QwS.
Import Qax.
Import QdM.
Import QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP.
Import QkO.
Import QeN QGb QdF.
Import QaQs QaM6 QaTa QaKW QaMj.
Import QaRf QatH QKy Q49.
Import QaxT Qgk.
Import Qmi QUi QhY QiY Qc1 Qas Qiy QdR QaT Qbf QcY Qdl Qcq Qak QQ QcQ QxZ Qai QJ Qac Qkf QaCE Qakf Qqi QpP Qrl QOt Qags Qhf QzQ QaQ QN QG QgD QQ2 Q2C Qay.
Import QFN Qar.
Import QacE Qgo Qxt Qtk Q2f QgM Qef QxE QaY QaLL QaTb.
Open Scope N_scope.
Import QbfS QdLS.
Import QaQu.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(creation_handler d)h ->state_frame h=state_frame s ->pairs_ok(creation_handler d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
assert(Same:gas_cell s ev 168=gas_cell s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:linked_slot s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(rebase_child_rows_to_runtime s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(chain_regions s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdLT.

Module Qc7v.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.




Import ffi.
Import Base.
Import SourceSemantics.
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

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qae Qaq.
Import QpQ Qih QZc QG7.
Import QuZ QrR.


Import Qa7.
Import QeN QiS Qj2 QcQ Qdl.
Import QaZ Qgz QcX QgU QaB QpV QbJ.
Import Qa0 QqB QbH QyB Qqb.
Import QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu.
Import Q6X Q7g Qaev QatE Qas5 QTQ QAH.
Import QWe Qabc QaqD QaBg Q4g QGf Q4C.
Import QHQ QQd QCj QWh QVa.
Import QUQ QU0 Qah7.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QGe QSZ.

Import QTD.

Import QU.
Import Qas.

Import Qbf.
Import QbO.

Import QbF.
Import Qx6 Qay Qdv Qeq.
Import QFo QEO Qmi QtC Qef Qqd QaT.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 QdF Qfm QbA QcY Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM.
Import Qy1 QqJ.

Import QMD QY QT Qah Qca Qd7 Qc8 QeV Qfc QfD Qcm Qor QZ Qsp Qpr QaK Qcq QwE QKM Qmn QAy QK6 QbS Qa4 QcP QaR Qxd Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QJ Qac QmC Qcn Qua QeB Qaa QaF QgD Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI Qgu Qav Qdm Qak QO8 QQ Qai QUl QN QtQ QG Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 Q4R Q4S.
Import QabH Qaud Q5E Q57 Q4D QI8 QzD QLX QQt QBn QC8 Qs3.
Import panSem.
Import Qaoc.
Import Qdg.
Import QMx.
Import Q8x.
Import Qty.
Import Qy2.
Import QwS.
Import Qax.
Import QdM.
Import QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP Qak QQ.
Import QkO.
Import QaT QeN Qbf QcY QGb QdF.
Import QaQs QaM6 QaTa QaKW QaMj.
Open Scope N_scope.
Import QaRf Q49.
Import QqJ Qkp QhV QbD Qjf QaMj QaM6 QaKW QGb Qa7 QaDz QKy Qa8T QaLL QatH Q2C.
Import QaLQ Qb06 QbU2 Qctp QbfS QchH QchI QdLL QdLO QdLT.
Import QaQu.
Local Opaque evaluate guest_table guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>ends_late 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(frame_dispatch_call,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):metered_head x ->state_frame s=state_frame x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002.
Proof.
intros(base & credit & (Pot & ev0 & rec & Act & _ & Al & _) & Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold active_child in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(spendable_below_weight x ev credit Act Pot)as Low.
split;[apply(len_aligned_keep x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,cell_nat,gas_cell in *;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=function_body(opcode_decl op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ loop_head_targets metered_heads))).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets & Meters)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=function_body(opcode_decl(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ loop_head_targets metered_heads))).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets & Meters)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=creation_handler d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds loop_head_targets)).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(creation_round_pairs d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem launch_pairs:List.Forall(fun c=>opcode_pairs(fst c)(snd c))launch_codes.
Proof.
unfold launch_codes;repeat apply List.Forall_cons;try apply List.Forall_nil;cbn[fst snd].
- apply(creation_pairs_covered false);vm_compute;reflexivity.
- apply(paid_pairs_covered 241);[left;reflexivity|vm_compute;reflexivity].
- apply(paid_pairs_covered 242);[right;reflexivity|vm_compute;reflexivity].
- apply(quiet_pairs_covered true);vm_compute;reflexivity.
- apply(creation_pairs_covered true);vm_compute;reflexivity.
- apply(quiet_pairs_covered false);vm_compute;reflexivity.
Qed.
 
Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_bls_pairing"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(through_entry(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true /\excludes_site pair_mark round_apart frame_iteration=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>ends_late 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)frame_iteration h ->evaluate(frame_iteration,h)=(None,t) ->pairs_ok frame_iteration h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>ends_late 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(frame_dispatch_call,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ stopped_rounds All))).
intros input ctxt s0 r ((D & C0 & _) & Stopped & Codes)E h t At Done0.
set(start:=set_clock r s0)in *.
destruct(reached_iteration_prefix start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=guest_table)by exact(reach_code start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(through_calls(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)frame_iteration h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=guest_table)by exact(reach_code h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g & I & Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g & k) & <- & I);exists k;exact I. }
destruct Which as(k & I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(completed_opcode f k h y t c args (bodyof f) ls rt Done0 Ck Ch Ac Here En)as(pc & Site & Whole & Stop & Fetch & Hit & Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->forall e,reached frame_iteration s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(covered_late 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(raised_reached 3 _ _ _ _ At)(raised_run 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(raised_reached 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qc7v.

Module Qb08.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN.
Import QXj QaM QJ QaBy QdD.
Import QtR QD9 QLO Qabp Qgw QrC.
Import Qkv QaHI QaDx Q4m.
Import QaHJ.
Import QdQ QcE QQ Qamc QW9.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

 
Import QaHH.
Lemma less_true {F}(s:state 64 F) a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.

Definition count_quote (price:prog 64 ->option N) (l:renv) (e:exp 64) p:option N:=match e with
| Cmp asm.Less (Var Local i) (Var Local n)=>if (framed n p && (snd(flat(range l(Var Local i)))<?half) && (snd(flat(range l(Var Local n)))<?half)) then match framed_stride i p,price p with
| Some 1,Some b=>let hi:=snd (flat (range l (Var Local n))) in Some (statement_steps (While e p)+(statement_steps (While e p)+b)*hi)|_,_=>None end else None
| _=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi (s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@fine_budget F statement_steps p b ->mapped s ->hi<half ->(forall w,FLOOKUP(locals s)i=Some(ValWord w)->w2n w<half)->
(forall w,FLOOKUP (locals s) n=Some (ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Less (Var Local i) (Var Local n) in
forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps (While e p) s=Some k ->k<=statement_steps (While e p)+(statement_steps (While e p)+b)*hi.
Proof.
intros Fx St Pay M Small Init Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-ordered_index w2n st i).
set(inv:=fun (st:state 64 F) (m:N)=>mapped st /\FLOOKUP (locals st) n=FLOOKUP (locals s) n /\(forall w,FLOOKUP(locals st)i=Some(ValWord w)->w2n w<half)/\m=rank st).
eapply N.le_trans with (m:=statement_steps (While e p)+(statement_steps (While e p)+b)*rank s);[|unfold rank;nia].
refine(ranked_fine_work statement_steps e p inv b _ (rank s) s r t _ E Nt k W);[|split;[exact M|split;[reflexivity|split;[exact Init|reflexivity]]]].
intros st m v res u (Map & Sn & Iw & ->) G Nz Fuel Run OK;split;[intros h H;exact(Pay (dec_clock st) res u h Map Run OK H)|].
destruct(less_true _ _ _ _ G Nz) as (w & upper & Wd & U & Lt).
cbn [eval] in U;rewrite Sn in U;specialize(Hi upper U).
assert(Test:word_cmp asm.Less w upper=true) by exact Lt.
rewrite(signed_less w upper (Iw w Wd) ltac:(lia))in Test;apply N.ltb_lt in Test.
pose proof(framed_stride_sound _ _ _ St (dec_clock st) w Wd) as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w) by (unfold rank;rewrite (ordered_index_word w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as [res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper) as Top.
assert(Up:w2n (w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change (1 mod dimword 64) with 1;apply N.mod_small;lia. }
exists(hi-w2n (w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|split]].
- rewrite <-Sn;exact(framed_sound _ _ Fx (dec_clock st) u None Run ltac:(cbn;auto)).
- split;[intros v0 V;unfold has_word in Next;rewrite Next in V;injection V as <-;lia|].
unfold rank;rewrite (ordered_index_word w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@fine_budget F statement_steps q k) ->count_quote price l e p=Some c ->
forall (s:state 64 F) r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps (While e p) s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as [ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as [ |[] i| | | | | | | | | | | | | |];try discriminate Q;destruct z as [ |[] n| | | | | | | | | | | | | |];try discriminate Q.
destruct(andb _ _)eqn:Checks;[|discriminate Q];apply andb_true_iff in Checks as[A B];apply andb_true_iff in A as[Fx I];apply N.ltb_lt in I,B;destruct(framed_stride i p) as [[|[]]|] eqn:St;try discriminate Q;destruct(price p) as [b|] eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as <-.
refine(count_loop i n p b _ s Fx St (Pay p b P) M B _ _ r t k E Nt W);intros w Wd.
- exact(N.le_lt_trans _ _ _ (proj2(flat_inside _ _ (range_sound s l K (Var Local i)(ValWord w)Wd))) I).
-
pose proof(range_sound s l K (Var Local n) (ValWord w) Wd) as R;exact(proj2 (flat_inside _ _ R)).
Qed.
End Count.

 
Definition all_loops (L:list text) m T n (l:renv) e q:option N:=lower (count_quote (fun b=>option_map rc (price (known m T) (read_loops L m T n) n b [])) l e q) (read_loops L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@normal_env F (normal_lookup m) ->List.Forall (row_fine F) T ->cost_loops (all_loops L m T n) F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(read_loops_ok F L Ls n m T Env All) as Rd.
assert(Cq:forall c0,count_quote (fun b=>option_map rc (price (known m T) (read_loops L m T n) n b [])) l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _) as [o|] eqn:B;[|discriminate P];injection P as <-.
exact(proj1 (price_sound _ _ n F (known_ok F m T Env All) Rd b s0 [] o M0 (knows_none F s0) B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q) as [a|];destruct(read_loops L m T n e q) as [b|] eqn:R;try discriminate Q;injection Q as <-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
 
Definition all_price (L:list text) (a:state2) n p l:=cost (known (fst a) (snd a)) (all_loops L (fst a) (snd a) n) n p l.
Definition take_cost (L:list text) (a:state2) (x:step):state2:=match x with
| Sink n f=>match FLOOKUP guest_table (strlit f) with None=>a|Some(ps,(p,_))=>match all_price L a n p [] with None=>a
| Some o=>match normal_lookup (fst a) (strlit f) with Some old=>if rc o<?old then (fst a |+ (strlit f,rc o),snd a) else a|None=>(fst a |+ (strlit f,rc o),snd a) end end end
| Row n f args=>match FLOOKUP guest_table (strlit f) with None=>a|Some(ps,(p,_))=>match all_price L a n p (List.combine (List.map fst ps) args) with None=>a
| Some o=>if andb (distinct (List.map fst ps)) (Nat.eqb (List.length ps) (List.length args)) then (fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a) else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F (take_cost L a x).
Proof.
intros [Env All];destruct x as [n f|n f args];cbn [take_cost];destruct(FLOOKUP guest_table (strlit f)) as [[ps [p sh]]|] eqn:D;try(split;assumption);
destruct(all_price _ _ _ _ _) as [o|] eqn:B;try(split;assumption).
- assert(P:@normal_env F (normal_lookup (fst a |+ (strlit f,rc o)))).
{ refine(put_body_bound (fst a) (strlit f) ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1 (cost_sound (known (fst a) (snd a)) _ n p s [] o (known_ok F (fst a) (snd a) Env All) (all_loops_ok F L n (fst a) (snd a) Ls Env All) M (knows_none F s) B r t k E Nt W)). }
destruct(normal_lookup (fst a) (strlit f)) as [old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _) eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as [Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn [fst snd] in D',V;rewrite D in D';injection D' as <- <- <-.
assert(Kn:knows s (List.combine (List.map fst ps) args)) by (apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound (known (fst a) (snd a)) _ n p s _ o (known_ok F (fst a) (snd a) Env All) (all_loops_ok F L n (fst a) (snd a) Ls Env All) M Kn B r t k E Nt W) as [Lk Out].
cbn [fst snd];split;[exact Lk|intros v ->;destruct Out as (b & -> & Ra);exact Ra].
Qed.


End Sound.
End Qb08.

Module QcJM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import QXj QaM QJ QaBy QdD.
Import QtR QD9 QLO Qabp Qgw QrC.
Import Qkv QaHI QaDx Q4m.
Import QaHJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QamF Qayw.
Import QaMm Qatl.
Import QaCi Qas7.
Import lemmas.
Import QacJ QawP QaEI QaCi QaHO QgV Qe5 QU.
Import SourceSemantics.
Import QN.
Import QbVr Qb1O Qb89 Qb9a QcE QbVs Qb1I QacJ QdV Qhi Qamc QW9.

Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

Import Qchm.
Import QcIX.
Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Definition close_word (n:N) (x:word 64):Prop:=w2n x<=n \/ W<=w2n x+n.
Lemma close_all (x:word 64):close_word W x.
Proof. left;apply N.lt_le_incl;exact(w2n_lt x). Qed.
Lemma close_plus n m x y:close_word n x ->close_word m y ->close_word (n+m) (x+y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);unfold close_word;unfold word_add;rewrite !w2n_n2w;
change(dimword 64)with W in *.
destruct(N.lt_ge_cases (w2n x+w2n y) W).
- rewrite N.mod_small by lia;lia.
- replace (w2n x+w2n y) with ((w2n x+w2n y-W)+1*W) by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma close_minus n m x y:close_word n x ->close_word m y ->close_word (n+m) (x-y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);pose proof(w2n_lt (x-y)%w);
change(dimword 64)with W in *;pose proof(sub_wrap x y);unfold close_word;lia.
Qed.
Lemma close_high (x:word 64):close_word B (word_lsr x 32).
Proof. left;rewrite shr_hi;pose proof(word_hi x);lia. Qed.
Lemma close_signed (x:word 64):close_word B (word_asr x 32).
Proof. unfold close_word;rewrite signed_top;pose proof(word_hi x);destruct(_<=?_);lia. Qed.
Lemma close_mask (x:word 64):close_word B (word_and x (n2w 4294967295)).
Proof.
left;unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);
rewrite N.land_ones,w2n_n2w;change(2^32)with B;change(dimword 64)with W.
pose proof(N.mod_lt (w2n x) B ltac:(discriminate));rewrite N.mod_small by lia;lia.
Qed.
Lemma close_final (x:word 64):close_word (32*B) x ->
w2n(word_asr x 32)<33 \/ W-33<=w2n(word_asr x 32).
Proof.
unfold close_word;rewrite signed_top;destruct(N.leb_spec 9223372036854775808 (w2n x));intros.
- right;assert(W/B-32<=w2n x/B).
{ change(W/B-32)with ((W-32*B)/B);apply N.div_le_mono;lia. }
change(W/B)with B in *;lia.
- left;apply N.Div0.div_lt_upper_bound;lia.
Qed.
End QcJM.

Module QcJN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ast.
Import QcJM.
Open Scope N_scope.
Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Definition lens:=mlstring->N.
Definition sized {F} (s:state 64 F) (L:lens):Prop:=forall x w,FLOOKUP(locals s)x=Some(ValWord w)->close_word (L x) w.
Definition pair_bound (b:binop) (y:exp 64) n m:N:=match b with
|Add|Sub=>n+m
|And=>match y with Const c=>if w2n c=?4294967295 then B else W|_=>W end
|_=>W end.
Definition shift_bound (b:shift) (y:exp 64):N:=match b,y with
| Lsr,Const c|Asr,Const c=>if w2n c=?32 then B else W
|_,_=>W end.
Fixpoint radius (L:lens) (e:exp 64):N:=match e with
|Const w=>w2n w
|Var Local x=>L x
|Op b [x;y]=>pair_bound b y (radius L x) (radius L y)
|Op Add [a;b;c]=>radius L a+(radius L b+radius L c)
|Op Add [a;b;c;d;e]=>radius L a+(radius L b+(radius L c+(radius L d+radius L e)))
|panLang.Shift b _ y=>shift_bound b y
|_=>W end.
Lemma const_eq (w:word 64) n:(w2n w=?n)=true ->w=n2w n.
Proof. rewrite N.eqb_eq;intros <-;symmetry;apply n2w_w2n. Qed.
Lemma radius_ok {F}(s:state 64 F)L (S:sized s L):forall e w,eval s e=Some(ValWord w)->close_word(radius L e) w.
Proof.
fix IH 1;intros e w;destruct e as [w0|k key| | | | | | | |b l| | |s0 e1 e2| | | ];cbn [radius];try solve[intros;apply close_all].
- cbn [eval];intros [= <-];left;apply N.le_refl.
- destruct k;[apply S|intros;apply close_all].
- destruct l as [|x [|y [|z zs]]].
1,2: destruct b;intros;apply close_all.
2:{ destruct zs as[|u [|v [|h hs]]];destruct b;try solve[intros;apply close_all].
{ cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;
destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+n2w 0)))%w)=Some(ValWord w)) in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
exact(close_plus _ _ _ _ (IH x a X)(close_plus _ _ _ _ (IH y b Y)(IH z c Z))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;
destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate;
destruct(eval s u)as[[[d]| | ]|]eqn:U;try discriminate;
destruct(eval s v)as[[[f]| | ]|]eqn:V;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+(d+(f+n2w 0)))))%w)=Some(ValWord w)) in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
exact(close_plus _ _ _ _ (IH x a X)(close_plus _ _ _ _ (IH y b Y)(close_plus _ _ _ _ (IH z c Z)(close_plus _ _ _ _ (IH u d U)(IH v f V))))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[d]| | ]|]eqn:Y;try discriminate.
destruct b;cbn[pair_bound];try solve[intros;apply close_all].
+ intros E;change(Some(ValWord(a+(d+n2w 0))%w)=Some(ValWord w)) in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as <-;exact(close_plus _ _ _ _ (IH x a X)(IH y d Y)).
+ intros [= <-];exact(close_minus _ _ _ _ (IH x a X)(IH y d Y)).
+ destruct y;try solve[intros;apply close_all].
cbn[eval]in Y;injection Y as ->;destruct (w2n d=?4294967295)eqn:D;[|intros;apply close_all].
apply const_eq in D;subst d;intros [= <-];exact(close_mask a).
- destruct s0;destruct e2 as [w0| | | | | | | | | | | | | | | ];cbn[shift_bound];try solve[intros;apply close_all].
all: cbn[eval];destruct(eval s e1)as[[[a]| | ]|]eqn:X;try discriminate.
all:try solve[intros;apply close_all];
destruct(w2n w0=?32)eqn:D;try solve[intros;apply close_all];
apply const_eq in D;subst w0;intros [= <-];first[exact(close_high a)|exact(close_signed a)].
Qed.
End QcJN.

Module Qc7w.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import QXj QaM QJ QaBy QdD.
Import QtR QD9 QLO Qabp Qgw QrC.
Import Qkv QaHI QaDx Q4m.
Import QaHJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QamF Qayw.
Import QaMm Qatl.
Import QaCi Qas7.
Import lemmas.
Import QacJ QawP QaEI QaCi QaHO QgV Qe5 QU.
Import SourceSemantics.
Import QN.
Import QbVr Qb1O Qb89 Qb9a QcE QbVs Qb1I QacJ QdV Qhi Qamc QW9.

Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

Import Qchm.
Import QcJM QcJN Qtv QLI.
Local Abbreviation W64 := (18446744073709551616%N).
Definition update (L:lens) x e:lens:=let n:=radius L e in fun y=>if decide(x=y)then n else L y.
Definition unknown:lens:=fun _=>W64.
Lemma update_ok {F}(s:state 64 F)L x e v:sized s L->eval s e=Some v->sized (set_var x v s)(update L x e).
Proof.
intros S E y w;unfold update;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(x=y))as[->|D];[intros [= ->];exact(radius_ok s L S e w E)|apply S].
Qed.
Fixpoint sweep depth (L:lens)(p:prog 64):option lens:=match depth with
| O=>Some L
| S d=>match p with
| Dec x _ e q|Seq (Assign Local x e) q=>sweep d (update L x e) q
|_=>None end end.
Definition col:=strlit "col".
Definition last_col d:=match sweep (Nat.pred(prefix_length(function_body d))) unknown (function_body d) with
|Some L=>L col|None=>W64 end.
Example cols_ok:(last_col guestFn_p256_fp_mul<=?32*4294967296)&&(last_col guestFn_p256_fp_sqr<=?32*4294967296)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_sized {F} c : @normal_env F c -> forall depth p n L R,
prefix_price c depth p=Some n ->sweep depth L p=Some R->forall m,
(forall s:state 64 F,mapped s->sized s R->Qfz.work_at s (suffix_at depth p) m)->
forall s:state 64 F,mapped s->sized s L->Qfz.work_at s p (n+m).
Proof.
intros env depth;induction depth as [|depth IH];intros p n L R Q U m tail st M S0.
{ injection Q as <-;injection U as <-;exact(tail st M S0). }
destruct p;cbn [sweep] in U;try discriminate U;cbn [prefix_price] in Q;cbn [suffix_at] in tail.
- destruct (prefix_price c depth p) as [j|] eqn:J;[|discriminate Q];injection Q as <-.
intros r t k E ok W.
eapply N.le_trans;[apply (fine_decl_at m0 s e p st t r k (j+m));[|exact E|exact ok|exact W]|change ((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V;exact(fun u o h=>IH p j _ _ J U m tail (set_var m0 v st) M (update_ok st L m0 e v S0 V) o u h).
- destruct (normal_quote c p1) as [a|] eqn:A,(prefix_price c depth p2) as [b|] eqn:J;try discriminate Q.
change (Some(1+(a+b))=Some n) in Q;injection Q as <-.
intros r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[z|] u] eqn:D;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 st) as [j Y];rewrite Y in W.
+ injection E as <- <-;pose proof(normal_quote_sound c env _ _ A st _ _ _ M D good Y);injection W as <-;change (1+j<=1+(a+b)+m);lia.
+ destruct(source_work_total statement_steps p2 u)as[h H];rewrite H in W.
pose proof(normal_quote_sound c env _ _ A st _ _ _ M D ltac:(discriminate) Y)as LJ.
pose proof(mapped_preserved _ _ _ _ D M) as Mu.
destruct p1;try discriminate U;match type of U with context[match ?vk with Local=>_ |Global=>_ end]=>destruct vk end;try discriminate U.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;destruct(eval st e)eqn:V;try discriminate D.
destruct(is_valid_value _ _ _ _);try discriminate D;injection D as <-.
pose proof(IH p2 b _ _ J U m tail _ Mu (update_ok st L _ _ _ S0 V) _ _ _ E good H).
injection W as <-;change (1+(j+h)<=1+(a+b)+m);lia.
Qed.
End Qc7w.

Module Qctu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import QXj QaM QJ QaBy QdD.
Import QtR QD9 QLO Qabp Qgw QrC.
Import Qkv QaHI QaDx Q4m.
Import QaHJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QamF Qayw.
Import QaMm Qatl.
Import QaCi Qas7.
Import lemmas.
Import QacJ QawP QaEI QaCi QaHO QgV Qe5 QU.
Import SourceSemantics.
Import QN.
Import QbVr Qb1O Qb89 Qb9a QcE QbVs Qb1I QacJ QdV Qhi Qamc QW9.

Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

Import Qchm.
Import QcJM QcJN Qtv QLI.
Local Abbreviation W64 := (18446744073709551616%N).
Import Qc7w.
Definition low_carry (w:word 64):Prop:=w2n w<33.
Definition small_carry (w:word 64):Prop:=low_carry w \/2^64-33<=w2n w.
Section Loops.
Context {F:Type}.
Definition carry_rounds:N:=2*33+3.
Theorem corrected p1 p2 p3 rest (s:state 64 F) a b c d w:@fine_budget F statement_steps (correction_body true) p1 ->@fine_budget F statement_steps (correction_body false) p2 ->@fine_budget F statement_steps rest p3 ->
mapped s ->holds_limbs s r_key [a;b;c;d] ->has_word s c_key w ->small_carry w ->
let L1:=While (correction_guard true) (correction_body true) in let L2:=While (correction_guard false) (correction_body false) in let q:=Seq L1 (Seq L2 rest) in
forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps q s=Some k ->
k<=2+(statement_steps L1+(statement_steps L1+p1)*carry_rounds)+(statement_steps L2+(statement_steps L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work statement_steps L1 s=Some j ->j<=statement_steps L1+(statement_steps L1+p1)*carry_rounds /\
(r1=None ->mapped u /\exists a' b' c' d' w',holds_limbs u r_key [a';b';c';d'] /\has_word u c_key w' /\w2n w'<33)).
{ intros r1 u j E1 N1 W1;pose proof(guard_sign s w C) as G;destruct(N.leb_spec (2^63) (w2n w)) as [Neg|Pos].
- destruct Sm as [Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=33) by (unfold debt;change radix with (2^64);destruct(w2n w=?0);lia).
assert(H:held true s (1+correction_rank true w (limbs_value [a;b;c;d]))) by (split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+correction_rank true w (limbs_value [a;b;c;d])<=carry_rounds) by (unfold correction_rank,carry_rounds,add_phase;destruct(_ <? _);lia).
split;[pose proof(held_cost true p1 _ s r1 u j P1 H E1 N1 W1) as Q;fold L1 in Q;nia|].
intros ->;destruct(held_exit true _ s u H E1) as (m & Le & (Mu & a' & b' & c' & d' & w' & R' & C' & Eq) & Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite (guard_sign u w' C') in Gu;destruct(N.leb_spec (2^63) (w2n w')) as [N'|N'];[discriminate Gu|].
subst m;unfold correction_rank,debt in Le;change radix with (2^64) in Le;unfold add_phase in Le;destruct(N.eqb_spec (w2n w') 0) as [->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec (w2n w) 0) as [Z0|Z0];[lia|];destruct(_ <? _) in Le;destruct(_ <? _) in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn [evaluate_body] in E1';rewrite G in E1'.
rewrite source_work_unfold in W1;cbn [work_layer] in W1;unfold enters_loop in W1;rewrite G in W1.
injection E1' as <- <-;cbn in W1;injection W1 as <-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as [Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
rewrite <-?source_work_unfold in W;destruct(source_work_total statement_steps L1 s) as [j J];rewrite J in W.
destruct(evaluate(L1,s)) as [r1 u] eqn:E1.
assert(N1:r1<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct(First r1 u j eq_refl N1 J) as [Lj Next];clear First.
destruct r1 as [r1|];[assert(Kj:k=1+j) by (injection W as <-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl) as (Mu & a' & b' & c' & d' & w' & R' & C' & Lw);clear Next.
destruct(source_work_total statement_steps (Seq L2 rest) u) as [h H2];pose proof H2 as H3;rewrite source_work_unfold in H3;cbn [work_layer] in H3;rewrite H3 in W.
assert(Lh:h<=1+(statement_steps L2+(statement_steps L2+p2)*carry_rounds)+p3).
{ rewrite <-N.add_assoc;refine(QLI.sequence_work_at L2 rest (statement_steps L2+(statement_steps L2+p2)*carry_rounds) p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u (1+correction_rank false w' (limbs_value [a';b';c';d']))) by (split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+correction_rank false w' (limbs_value [a';b';c';d'])<=carry_rounds) by (unfold correction_rank,carry_rounds,sub_phase;destruct(_ <? _);lia).
pose proof(held_cost false p2 _ u o v x P2 H Eo No Wo) as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h)) by (injection W as <-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition loops_cost p1 p2 p3:=2+(statement_steps (While (correction_guard true) (correction_body true))+(statement_steps (While (correction_guard true) (correction_body true))+p1)*carry_rounds)
+(statement_steps (While (correction_guard false) (correction_body false))+(statement_steps (While (correction_guard false) (correction_body false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@fine_budget F statement_steps (correction_body true) p1 ->@fine_budget F statement_steps (correction_body false) p2 ->@fine_budget F statement_steps rest p3 ->
forall (s:state 64 F),mapped s->(forall w,FLOOKUP(locals s)col=Some(ValWord w)->close_word (32*4294967296) w)->Qfz.work_at s (carry_tail es rest) (tail_steps es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s M Cols r t k E Nt W;unfold carry_tail in E,W;set(q:=Seq (While (correction_guard true) (correction_body true)) _) in E,W.
set(A:=Assign Local c_key _) in E,W;set(D:=Dec r_key quad_shape (panLang.RStruct es) q) in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct(evaluate(A,s)) as [ra u] eqn:EA.
assert(Ka:exists x,source_work statement_steps A s=Some x /\x=statement_steps A) by (destruct(source_work_total statement_steps A s) as [x X];exists x;split;[exact X|];rewrite source_work_unfold in X;cbn in X;injection X as <-;reflexivity).
destruct Ka as (x & X & ->);pose proof X as X';rewrite source_work_unfold in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn [evaluate_body eval] in EA.
destruct(FLOOKUP (locals s) (strlit "col")) as [[[w]|?|? ?]|] eqn:Col.
1:change(wordLang.word_sh ast.Asr w (w2n (n2w 32:word 64))) with (Some (word_asr w 32)) in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key (ValWord (word_asr w 32))) eqn:Vc.
1:{ injection EA as <- <-;set(u:=set_var c_key (ValWord (word_asr w 32)) s) in *.
assert(Mu:mapped u) by exact M.
destruct(source_work_total statement_steps D u) as [d Hd];assert(Kj:k=1+(statement_steps A+d)).
{ pose proof Hd as Hd';rewrite source_work_unfold in Hd';rewrite X' in W;assert(Ww:prefix_grade (statement_steps (Seq A D)) (sum_grades (Some (statement_steps A)) (work_layer statement_steps (source_work statement_steps) D u))=Some k) by exact W;rewrite Hd' in Ww;injection Ww as <-;reflexivity. }
assert(Ld:d<=statement_steps D+loops_cost p1 p2 p3);[|change(tail_steps es rest) with (1+statement_steps A+statement_steps D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in Hd;cbn [work_layer] in Hd.
destruct(eval u (panLang.RStruct es)) as [v|] eqn:Ev;[|injection E as <- <-;apply QLO.paid_eq in Hd;change(statement_steps (Dec r_key quad_shape (panLang.RStruct es) q)) with (statement_steps D) in Hd;clear -Hd;lia].
destruct(bool_decide(quad_shape=shape_of v)) eqn:Sv;[|injection E as <- <-;apply QLO.paid_eq in Hd;change(statement_steps (Dec r_key quad_shape (panLang.RStruct es) q)) with (statement_steps D) in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(QhF.shape_is_quad v (eq_sym Sv)) as (a & b & c & d0 & ->).
change(set_locals (locals u |+ (r_key,Qe5.quad a b c d0)) u) with (set_var r_key (Qe5.quad a b c d0) u) in E,Hd;
destruct(evaluate(q,set_var r_key (Qe5.quad a b c d0) u)) as [o z] eqn:Eq;injection E as <- _.
destruct(source_work_total statement_steps q (set_var r_key (Qe5.quad a b c d0) u)) as [h Hh].
assert(Kh:d=statement_steps D+h) by (pose proof Hh as Hh';rewrite source_work_unfold in Hh';rewrite Hh' in Hd;apply QLO.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0 (word_asr w 32) P1 P2 P3 _ _ _ (close_final w (Cols w Col)) o z h Eq Nt Hh).
- exact Mu.
- unfold holds_limbs;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as <- <-;injection E as <- <-;rewrite X' in W;change(prefix_grade (statement_steps (Seq A D)) (Some (statement_steps A))=Some k) in W;change(tail_steps es rest) with (1+statement_steps A+statement_steps D);assert(Kk:k=1+statement_steps A) by (injection W as <-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition carry_quote c d:=match prefix_price c (Nat.pred (prefix_length (function_body d))) (function_body d),normal_quote c (correction_body true),normal_quote c (correction_body false),normal_quote c (tail_rest d) with
| Some a,Some p1,Some p2,Some p3=>Some (a+(tail_steps (tail_limbs d) (tail_rest d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@normal_env F c ->tail_part d=carry_tail (tail_limbs d) (tail_rest d) ->last_col d<=32*4294967296->carry_quote c d=Some n ->@fine_budget F statement_steps (function_body d) n.
Proof.
intros Env Sh Lim;unfold carry_quote;destruct(prefix_price c _ _) as [a|] eqn:A;[|discriminate];destruct(normal_quote c (correction_body true)) as [p1|] eqn:Q1;[|discriminate];
destruct(normal_quote c (correction_body false)) as [p2|] eqn:Q2;[|discriminate];destruct(normal_quote c (tail_rest d)) as [p3|] eqn:Q3;[|discriminate];intros [= <-].
unfold last_col in Lim;destruct(sweep _ _ _)as[R|]eqn:U;[|apply N.leb_le in Lim;discriminate Lim].
intros s r t k M.
refine(prefix_sized c Env _ _ _ _ _ A U _ _ s M (fun x w H=>close_all w) r t k).
change(suffix_at (Nat.pred (prefix_length (function_body d))) (function_body d)) with (tail_part d);rewrite Sh.
intros st Ms S.
apply(carry_tail_price _ _ p1 p2 p3 (@normal_quote_sound F c Env _ _ Q1) (@normal_quote_sound F c Env _ _ Q2) (@normal_quote_sound F c Env _ _ Q3) st Ms).
intros w H;pose proof(S col w H);unfold close_word in *;lia.
Qed.
End Qctu.

Module Qctv.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcE QaF QN QT QU QQ QdD Qgw.
Import QtR QLO Qarw Qayt Q4m Qamc QW9 QamE Qaoe Qaof.
Open Scope N_scope.

Import QbVs Qchm Q4n QcJN Qc7w Qctu.
Definition corrected_price d:=match Qctu.carry_quote (normal_lookup reduction_seed) d with Some n=>n|None=>0 end.
Definition cmul:=Eval vm_compute in corrected_price guestFn_p256_fp_mul.
Definition csqr:=Eval vm_compute in corrected_price guestFn_p256_fp_sqr.
Print cmul. Print csqr.
Definition repriced:=fact "p256_fp_mul" cmul::fact "p256_fp_sqr" csqr::sharp_prices.
Lemma repriced_ok F:List.Forall (@priced_name F) repriced.
Proof.
destruct(proj1(andb_true_iff _ _) cols_ok)as[M S];apply N.leb_le in M,S.
constructor.
- refine(named "p256_fp_mul" (function_body guestFn_p256_fp_mul) _ _ _);[vm_compute;reflexivity|].
exact(Qctu.carry_quote_sound F _ _ cmul carry_seed mul_tail M ltac:(vm_compute;reflexivity)).
- constructor;[|exact(sharp_prices_ok F)].
refine(named "p256_fp_sqr" (function_body guestFn_p256_fp_sqr) _ _ _);[vm_compute;reflexivity|].
exact(Qctu.carry_quote_sound F _ _ csqr carry_seed sqr_tail S ltac:(vm_compute;reflexivity)).
Qed.
Definition point_plan:state2:=List.fold_left (take_order trial_text)
[Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify")]
(with_prices repriced,sharp_rows).
Lemma point_good F:good F point_plan.
Proof.
unfold point_plan;apply(orders_good F _ _ _ (trial_text_ok F));split;[exact(with_prices_sound _ (repriced_ok F))|exact(sharp_rows_ok F)].
Qed.
Eval vm_compute in (normal_lookup (fst point_plan) (strlit "p256_verify")).
End Qctv.

Module QcJO.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QajV Qxa Qaog Q19 Q8V QajB Qacq Q1q QJ Qaa.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.

Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.


Import QeN.

Import words.

Import QawK.
Import Qat0 QbKy Q4m QaRb QaLQ QaM9.
Import Qb07 QbU1.
 
Import QbU2 QbfS Qb08 QamE Qaoe QbB5 Qctv.
Import QjY QRZ QaL QaLP Qbu Qbpl.
Definition fee_rate:N:=450000000000000.
Definition pair_plan:=Qb08.take_cost trial_text (bls_base,curve_rows) (Row 400 "bls_pairing_exec" [top;(0,11184810);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(Qb08.cost_good F trial_text (trial_text_ok F)).
split;[exact bls_base_sound|exact curve_rows_sound].
Qed.
Definition charge_cut (p:prog 64):bool:=match p with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut (strlit "") blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,11184810))].
Definition tail_table:=least curves (known (fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price bls_base curve_rows 400 (before_mark charge_cut blue_pair) [].
Import Qb06 QaQu.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@QcE.fine_budget F statement_steps (before_mark charge_cut blue_pair) 2329.
Proof.
intros s r t k M;exact(body_from_known bls_base curve_rows 400 (before_mark charge_cut blue_pair) [] 2329 s bls_base_sound curve_rows_sound front_ok M (knows_none F s) r t k).
Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->knows s at_k->paid_at fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as [Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption || first[exact bls_base_sound|exact curve_rows_sound]. }
exact(tier_ok fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok (reached_root _ _) M H K).
Qed.
End QcJO.

Module Qc7x.
Import Base.
Import words.
Import lemmas.
Import Qax0.
Open Scope N_scope.

Import Q5a.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r :=
exists hi,q=hi*2^i /\ a/2^i=d*hi+r /\ r<d.
Lemma division_initial a : a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r : prefix_division a (N.succ j) q r ->
let v:=next_remainder a j r in
if v <? d then prefix_division a j q v
else prefix_division a j (N.lor q (2^j)) (v-d).
Proof.
intros (hi & -> & Prefix & Small) v.
pose proof(prefix_halving a j) as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v) by (unfold v,next_remainder;nia).
pose proof(N.mod_lt (a/2^j) 2 ltac:(discriminate)) as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d) as [Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor (hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace (hi*(2*2^j)) with ((2*hi)*2^j) by ring.
replace (2^j) with (1*2^j) at 2 by ring.
rewrite <-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change (N.lor (2*hi) 1*2^j=(2*hi+1)*2^j).
replace (2*hi) with (hi*2) by ring;change (N.lor (hi*2^1) 1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change (2^1) with 2;ring. }
exists (2*hi+1);repeat split;try assumption;unfold v,next_remainder in *;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d /\r=a mod d.
Proof.
intros (hi & Q & A & R);change(2^0) with 1 in *;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End Qc7x.

Module QdLU.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qji Q5a QT QU QsG QamF QbQ QN Qax0 Qvy.
Open Scope N_scope.

Import QbVv QaZ QaB.
Local Opaque evaluate.
Import Qc7x.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Definition division_state {F} (s:state 64 F) a (i:N):=exists iw q r,
has_word s (strlit "a") a /\has_word s (strlit "b") (n2w d) /\
has_word s (strlit "i") iw /\has_word s (strlit "q") q /\has_word s (strlit "r") r /\
w2n iw=i /\ prefix_division d (w2n a) i (w2n q) (w2n r).
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals] in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F) a i r :has_word s (strlit "a") a ->has_word s (strlit "i") i ->
has_word s (strlit "r") r ->w2n i<64 ->w2n r<384 ->
eval s shift_remainder=Some(ValWord(n2w(next_remainder(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(read_bit _ _ _ A I Small) as Bit.
unfold shift_remainder;cbn [eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set (b:=w2n a/2^w2n i mod 2).
change (Some(ValWord(word_or (word_lsl r 1) (word_or(n2w b)(n2w 0))))=
Some(ValWord(n2w (2*w2n r+b)))).
rewrite or_zero_64;replace r with (n2w(w2n r):word 64) at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1) with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2) by (unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by (change(dimword 64) with 18446744073709551616;change(2^1) with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1) with 2;replace (b+w2n r*2) with (2*w2n r+b) by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F) a j :
j<64 -> division_state s a (N.succ j) ->evaluate(division_step,s)=(None,t) ->division_state t a j.
Proof.
intros Bits (iw & q & r & A & B & I & Q & R & Index & Inv) Run.
destruct(seq_done _ _ _ _ Run) as (u & Dec & Tail).
destruct(assignment_state _ _ _ _ Dec) as (iv & V & ->).
cbn [eval extra.OPT_MMAP] in V;rewrite I in V;injection V as <-.
set (jw:=(iw-n2w 1)%w);set (u:=set_var(strlit "i")(ValWord jw)s) in *.
assert(J:w2n jw=j) by (unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(seq_done _ _ _ _ Tail) as (z & Shift & Branch).
destruct(assignment_state _ _ _ _ Shift) as (rv & V & ->).
assert(Low:w2n r<d) by (destruct Inv as (? & _ & _ & L);exact L).
change(eval u shift_remainder=Some rv) in V.
rewrite (shift_wide u a jw r ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(lia) ltac:(lia)),J in V.
injection V as <-;set (v:=next_remainder(w2n a) j (w2n r)) in *.
set (z:=set_var(strlit "r")(ValWord(n2w v))u) in *.
assert(Fit:v<dimword 64) by (unfold v,next_remainder;pose proof(N.mod_lt (w2n a/2^j) 2 ltac:(discriminate));change(dimword 64) with 18446744073709551616;lia).
assert(Zr:has_word z (strlit "r")(n2w v)) by (unfold z;slots).
assert(Zb:has_word z (strlit "b")(n2w d)) by (unfold z,u;slots).
pose proof(division_bit d (proj1 width) _ _ _ _ Inv) as Step;cbv zeta in Step;fold v in Step.
change(evaluate(reduce_remainder,z)=(None,t)) in Branch.
rewrite evaluate_eqn in Branch;cbn [reduce_remainder evaluate_body eval Qvy.local_arg] in Branch;rewrite Zr,Zb in Branch.
cbn [ValWord word_cmp] in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct (v<?d) eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t)) in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try (unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(seq_done _ _ _ _ Branch) as (y & Sub & Write).
destruct(assignment_state _ _ _ _ Sub) as (rv & V & ->).
cbn [eval Qvy.local_arg extra.OPT_MMAP] in V;rewrite Zr,Zb in V;injection V as <-.
set (rw:=(n2w v-n2w d)%w:word 64);set (y:=set_var(strlit "r")(ValWord rw)z) in *.
destruct(assignment_state _ _ _ _ Write) as (val & V & ->).
change(eval y q_update=Some val) in V.
rewrite(set_quotient_bit y q jw ltac:(unfold y,z,u;slots) ltac:(unfold y,z,u;slots) ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try (unfold y,z,u;slots);try exact J.
assert(High:d<=v) by (apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply or_fits;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End QdLU.

Module QcJP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qji Q5a QT QU QsG QamF QbQ QN Qax0 Qvy.
Open Scope N_scope.

Import QbVv QaZ QaB.
Import Qcuy Qgg QaU.
Local Opaque evaluate.
Import Q62 Qc7x QdLU.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Lemma division_loop_exit {F} (s t:state 64 F) a i:
i<=64 ->division_state d s a i ->evaluate(division_loop,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using (well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as (iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn [division_loop evaluate_body] in E;rewrite fix_clock_evaluate in E.
cbn [countdown_guard eval] in E;rewrite I in E;cbn [ValWord word_cmp] in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64) with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64)) with 0%Z in E.
destruct(Z.ltb_spec 0 (Z.of_N i)) as [Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(division_step,dec_clock s)) as [res u] eqn:Body.
destruct(assignment_outcomes division_step eq_refl _ _ _ Body) as [Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1)) by lia.
apply(H (i-1) ltac:(lia) u ltac:(lia));[|exact E].
apply(division_iteration d width (dec_clock s) u a (i-1) ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0) by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition quotient_result (a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w d) ->
evaluate(initialize_division,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E) as (q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2) as (i0 & t3 & Init & B3 & _);injection Init as <-.
set (entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq division_loop qr_result,entry)=(Some(panSem.Return val),t3)) in B3.
rewrite evaluate_eqn in B3;cbn [evaluate_body] in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(division_loop,entry)) as [[res|] u] eqn:L.
{ injection B3 as -> ->;exfalso;exact(all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e X;discriminate X) division_loop eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try (unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia) Init L) as (iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer d _ _ _ D) as (Qu & Re).
rewrite evaluate_eqn in B3;cbn [qr_result evaluate_body eval local_arg extra.OPT_MMAP] in B3;rewrite Q,R in B3.
cbn [option.OPTION_BIND option_map] in B3;destruct(_<=?_) in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w d) ->
evaluate(function_body guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0) by(intro Eq;rewrite Eq in Dw;change(0=d) in Dw;lia).
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
cbn [ValWord word_cmp];destruct(bool_decide ((n2w d:word 64)=n2w 0)) eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s (Cmp Lower (local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn [local_arg eval];rewrite A,B;cbn [ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite (evaluate_eqn short_dividend_guard s) in E.
change short_dividend_guard with (If (Cmp Lower (local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"])) panLang.Skip) in E.
cbn [evaluate_body] in E;rewrite Cond in E;destruct(N.ltb_spec (w2n a) d) as [Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval local_arg extra.OPT_MMAP] in E;rewrite A in E.
cbn [option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite (evaluate_eqn panLang.Skip s) in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End QcJP.

Module Qc7y.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qaz8 Qa7J Qa8 Qxv Qax0 QamF QaoP QaC.
Import QazO QbyI Qvc Qbj1 QJC QbaO QbhY Qau QZ Qdk.
Import alignment.
Import Quv QlJ Qa9.
Import QIu QaFj QdD QYr QdV QdQ Qxz QaZX QaYD QaoV.

Import QaL QJ QbmG QaLQ QbyK Qaj QN QaDC.

Import Q62 Q5a Qmj QU QT QQ QbO Qaa.
Import Qag Qce.
Import Classical.
Import Qab.
Import Base Classical.
Import QaN QgH QaF Qg3 QT QN QQ QcE Qq2.
Import Qay Qfz QdD.
Import Q0o.
Import QJ.
Import Qmj QaLQ QbyK QaLP Qbu QRZ QbVu QaFj QaDC QaL Qgw Qxh.
Import QIu Qa2A QPa Q1s QbaO QaoV.
Import QbKZ QbO QaYD QU QbGc.
Import QjY.
Import Qc7 Qaq QhC QvM QY Qaj MessageFields.
Import QciO.
Import panSem.
Import QN QT QU Qaj QY Qag QQ Qau QaL Qdk QhS QaU QJ Qpx.
Import QjY Qc7 Qab.
Import QbmG QaLQ Qmj QaMn QaM9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QJ QbmG QaLQ QbyK Qaj QN QU QQ QaDC.
Open Scope N_scope.

Import Q62 Q5a Qmj QU QT QQ QbO Qaa.
Import extra.
Import QcJP QbVv QbfS QaQu QLO QtR Qce.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 384)].
Example udivmod_declaration:FLOOKUP guest_table(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Import Qag Qce.
Lemma division_preserves_frame {F} (s t:state 64 F) r:
code s=guest_table ->has_word s (strlit "b")(n2w 384) ->
evaluate(function_body guestFn_udivmod,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(read_only_sound no_reads no_reads_sound (Seq short_dividend_guard initialize_division) ltac:(reflexivity) s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F) n pc ls rt v:
code s=guest_table ->has_word s (strlit "n") n ->
entry_call s (strlit "udivmod") pairing_div_args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=QcJP.quotient_result 384 n /\memory_globals mid=memory_globals s.
Proof.
intros C N (vs & Args & Look & Clock) Run.
cbn [pairing_div_args extra.OPT_MMAP eval] in Args;rewrite N in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width 384 ltac:(lia) entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)] end.
Qed.


Lemma skip_raise {F} mark target (u s:state 64 F) e f a q:
mark (Seq (If e (Raise f a) panLang.Skip) q)=false ->
caller_path mark target u (Seq (If e (Raise f a) panLang.Skip) q) s ->caller_path mark target u q s.
Proof.
intros Off P;inversion P;subst;try congruence.
match goal with Run:evaluate(If _ _ _,_)=(None,_)|-_=>
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[[[w]| | ]|];try discriminate Run;
destruct(negb _);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
[destruct(FLOOKUP (eshapes s) f), (eval s a);try discriminate Run;destruct(andb _ _);discriminate Run|injection Run as <-;assumption]end.
Qed.
End Qc7y.

Module QdLV.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbQ Qatm Qxv QatI Qauy QatJ QatK.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qaz8 Qa7J Qa8 Qxv Qax0 QamF QaoP QaC.
Import QazO QbyI Qvc Qbj1 QJC QbaO QbhY Qau QZ Qdk.
Import alignment.
Import Quv QlJ Qa9.
Import QIu QaFj QdD QYr QdV QdQ Qxz QaZX QaYD QaoV.

Import QaL QJ QbmG QaLQ QbyK Qaj QN QaDC.

Import Q62 Q5a Qmj QU QT QQ QbO Qaa.
Import Qag Qce.
Import Classical.
Import Qab.
Import Base Classical.
Import QaN QgH QaF Qg3 QT QN QQ QcE Qq2.
Import Qay Qfz QdD.
Import Q0o.
Import QJ.
Import Qmj QaLQ QbyK QaLP Qbu QRZ QbVu QaFj QaDC QaL Qgw Qxh.
Import QIu Qa2A QPa Q1s QbaO QaoV.
Import QbKZ QbO QaYD QU QbGc.
Import QjY.
Import Qc7 Qaq QhC QvM QY Qaj MessageFields.
Import QciO.
Import panSem.
Import QN QT QU Qaj QY Qag QQ Qau QaL Qdk QhS QaU QJ Qpx.
Import QjY Qc7 Qab.
Import QbmG QaLQ Qmj QaMn QaM9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QcJO QbfS Qc7y QaQu QLO QtR QcJP.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->
globals caller=globals s /\ knows caller at_k.
Proof.
intros Map (ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap) Path.
pose proof Path as P;unfold blue_pair in P;cbn [guestFn_pre_bls_pairing function_body body] in P.
destruct(decl_path_load _ _ _ _ _ _ _ _ eq_refl P) as (v & Read).
assert(DM:memaddrs s (ev+n2w 112)%w) by exact(loaded_address s (gas_addr(strlit "ev")112) _ v (gas_address_eval s _ ev _ Ev) Read).
pose proof(frame_slot_read s ev 112 msg Ev DM Msg) as M.
pose proof(word_path_decl _ _ _ _ _ _ _ _ _ eq_refl M P) as NPath.
destruct(decl_path_load _ _ _ _ _ _ _ _ eq_refl NPath) as (v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s (msg+n2w 96)%w) by exact(loaded_address st (QU.increment(strlit "msg")(n2w 96)) _ v' (increment_eval st (strlit "msg") msg (n2w 96) eq_refl) ReadN).

assert(L:eval st (panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn [eval];rewrite(increment_eval st (strlit "msg") msg (n2w 96) eq_refl).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s (msg+n2w 96)%w))=Some(ValWord n));unfold gas_cell in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(word_path_decl _ _ _ _ _ _ _ _ _ eq_refl L NPath) as T.
pose proof(skip_raise _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl D)as(pc & ls & rt & val & mid & En & Run & Next).
destruct(Qc7y.pairing_division_effect (set_var(strlit "n")(ValWord n)st) mid n _ _ _ _ (proj1 Map) eq_refl En Run) as(-> & Keep).
pose proof(skip_raise _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _ (Dec _ _ ?ee _) ?ss=>pose proof(word_path_decl _ _ _ ss _ _ ee _ (n2w(w2n n/384)) eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite (Here _ Hit);split.
- unfold memory_globals in Keep;injection Keep as Mem Gl;exact Gl.
- intros x a u A V;unfold at_k in A;cbn [rassoc] in A;destruct(name_eqb_spec x (strlit "k"))as[->|];[|discriminate A];injection A as <-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as <-;apply inside_of;cbn [fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with (2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdLV.

Module QdLW.
Import Qab.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QajV Qxa Qaog Q19 Q8V QajB Qacq Q1q QJ Qaa.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.

Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.


Import QeN.

Import words.

Import QawK.
Import Qat0 QbKy Q4m QaRb QaLQ QaM9.
Import Qb07 QbU1.
 
Import QbU2 QbfS Qb08 QamE Qaoe QbB5 Qctv.
Import QjY QRZ QaL QaLP Qbu Qbpl.
Import QdLV QcJO QaQu QgH QaN.
Lemma path_result_globals {F} mark target (u:state 64 F) p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true) by (apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_)) as [res z] eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as (vs & Args & Look & Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true) by (apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_)) as [res z] eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.

Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->paid_at fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(cut_or_visit _ _ _ _ cut_ok s) as [[BE BW]|(u & Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(at_flat fee_rate s _ 2454 Floor M H _ _ _ _ (eq_trans BE E) Nt (eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last & Run & Gl).
destruct(source_work_total statement_steps charge_tail u)as(j & J).
destruct(prefix_work_split _ _ _ _ _ Path _ _ W J)as(z & i & PE & PW & Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate) PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(path_visits _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J) as [Paid G].
split;[unfold owed,Qxa.room in *;rewrite Gl,Same in Paid;lia|].
unfold has_heap in *;rewrite <-Gl;exact G.
Qed.
End QdLW.

Module Qav5.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QajV Qxa Qaog Q19 Q8V QajB Qacq Q1q QJ Qaa.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.

Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.


Import QeN.

Import words.

Import QawK.
Import Qat0 QbKy QbB5 Q4m QaRb QaLQ QaM9.
Import Qb07 QbU1.
 
Import QdLW QbfS QcJO Qctv.
Definition lean_rate:N:=450000000000000.
Definition rows_fun:=mlstring ->list rng ->option (N*rng).
Definition least (A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some (if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root (start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->reached_row root start f args out.
Lemma least_holds {F} root (start:state 64 F) A B:holds root start A ->holds root start B ->holds root start (least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args) as [x|] eqn:X;destruct(B f args) as [y|] eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root (start:state 64 F) T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root (start:state 64 F):loops_reached root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known (upper_map round_given) sharp_rows.
Definition curves:rows_fun:=known bls_base curve_rows.
Definition digits:rows_fun:=least base_rows (known (fst fast_plan) (snd fast_plan)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100 [] p).
Definition run_body:prog 64:=function_body guestFn_run_precompile.
Lemma grown_paid {F} root (start:state 64 F) T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->paid_at lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(tier_ok lean_rate T no_loops root start H (no_loops_hold root start) 100%nat p [] n s Q Re M Hp (knows_none F s)).
Qed.
Definition body_of (o:option (list (mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root (start:state 64 F) f p n:FLOOKUP guest_table f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->paid_at lean_rate s p n) ->rate_holds lean_rate root start (f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p) by exact(f_equal body_of (eq_trans (eq_sym D') D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root (start:state 64 F) T f p n:FLOOKUP guest_table f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->rate_holds lean_rate root start (f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D (grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list (mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list rate_row:=List.map (fun a=>(fst a,([],snd a))) grown_names.
Definition pair_row:rate_row:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:is_some (grown base_rows (function_body guestFn_pre_ecrecover)) 127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:is_some (grown base_rows (function_body guestFn_pre_sha256)) 175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:is_some (grown base_rows (function_body guestFn_pre_ripemd160)) 175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows (known(fst point_plan)(snd point_plan)).
Lemma check_p256:is_some (grown point_rows (function_body guestFn_pre_p256verify)) 127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:is_some (grown curves (function_body guestFn_pre_bls_g1_msm)) 4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:is_some (grown curves (function_body guestFn_pre_bls_g2_msm)) 4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:is_some (grown digits (function_body guestFn_pre_modexp)) modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490317.


Lemma new_computed:is_some (walk lean_rate base_rows no_loops (pair_row::grown_rows) 200 [] run_body) pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP guest_table (strlit "pre_alt_bn128_pairing_check")=Some([],(function_body guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok (function_body guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP guest_table (strlit "pre_ecrecover")=Some([],(function_body guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP guest_table (strlit "pre_sha256")=Some([],(function_body guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP guest_table (strlit "pre_ripemd160")=Some([],(function_body guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP guest_table (strlit "pre_p256verify")=Some([],(function_body guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP guest_table (strlit "pre_bls_g1_msm")=Some([],(function_body guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP guest_table (strlit "pre_bls_g2_msm")=Some([],(function_body guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP guest_table (strlit "pre_bls_pairing")=Some([],(function_body guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP guest_table (strlit "pre_modexp")=Some([],(function_body guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) round_given.
Lemma base_hold:holds root start base_rows.
Proof. exact(rows_hold root start round_given Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves (known_ok F bls_base curve_rows bls_base_sound curve_rows_sound)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold (fine_rows root start _ _)).
assert(G:good F fast_plan).
{ exact(fast_plan_ok F). }
exact(known_ok F _ _ (proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=forall s,reached root start blue_pair s->mapped s->QaQu.frame_values s.
Lemma grown_hold:blue_funded->List.Forall (rate_holds lean_rate root start) grown_rows.
Proof.
intro Blue;unfold grown_rows,grown_names;cbn [List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold (is_some_eq _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold (is_some_eq _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold (is_some_eq _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _ (is_some_eq _ _ check_p256)).
refine(least_holds root start _ _ base_hold (fine_rows root start _ _)).
exact(known_ok F _ _ (proj1(point_good F))(proj2(point_good F))).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold (is_some_eq _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold (is_some_eq _ _ check_g2)).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H (Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold (is_some_eq _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall (rate_holds lean_rate root start) R ->walk lean_rate base_rows no_loops R 200 [] run_body=Some n ->returns_paid lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold (no_loops_hold root start) Rs 200 run_body [] n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded /\ forall s,reached root start pre_pair s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->returns_paid lean_rate root start run_body pre_new.
Proof.
intros [Blue V];refine(run_from _ _ (List.Forall_cons _ _ (grown_hold Blue)) (is_some_eq _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(at_flat lean_rate s _ _ pair_floor M H (few_pairs_work root start s Re M (V s Re M))).
Qed.
End Prices.
End Qav5.

Module Qb09.
Import Q4T.
Import Qr1 QMO Qii Qv8 QpP QMf.
Import BBCopy QaO.
Import Qaa Qac Qm9.
Import QY3.
Import QNp.
Import QWg.
Import QMX.
Import Qim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 QjH QgU QU Qd5 Qpj Qap QaT Qbf QbF QaK QAR QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qag QSd QWY QLb QBa QtJ QGF QoC QmD QNY QGf QJJ QW3 QYT QQD Qqa Qrz Qqt Qdw Qdx QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QSp Qnh QOu.
Import QnG QLs.
Import Qhu Qqi QLZ.
Import QHQ QYo QMl Qae Qak Qy1 QqJ Qs3 Qb1 Qab.
Import QT QaH QMA QLl Q0u QZd Q0m QI3 QYV QNh QaE.
Import QOb Q0G Qeq.
Import Qra.
Import QCj.




Import ffi.
Import Base.
Import SourceSemantics.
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

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qae Qaq.
Import QpQ Qih QZc QG7.
Import QuZ QrR.


Import Qa7.
Import QeN QiS Qj2 QcQ Qdl.
Import QaZ Qgz QcX QgU QaB QpV QbJ.
Import Qa0 QqB QbH QyB Qqb.
Import QxG Qtc Qpj Qdp Qur QBT QIw.
Import Qdw QoB QG6 QXd Qhu.
Import Q6X Q7g Qaev QatE Qas5 QTQ QAH.
Import QWe Qabc QaqD QaBg Q4g QGf Q4C.
Import QHQ QQd QCj QWh QVa.
Import QUQ QU0 Qah7.
Import QaO Qaz QMv.
Import QTm.
Import QQB QSR QaE.
Import QTl QTE QRU QP1 QS0 QGe QSZ.

Import QTD.

Import QU.
Import Qas.

Import Qbf.
Import QbO.

Import QbF.
Import Qx6 Qay Qdv Qeq.
Import QFo QEO Qmi QtC Qef Qqd QaT.
Import QqO QqX QzM QtI Qeg Qlo Qct QeH.
Import Qxe QHk Qad QuW QMQ Qbh.
Import QFr QHr Qap QOT.
Import Qr8 QsA QmQ QbD QIH QjA QPZ Qer QzI Qb1 QdF Qfm QbA QcY Qaj QrS Qvd.
Import QME Qdo Qc9.
Import QcL Qbr Qbb QaA Qvw Qc0 QdU QaV QBA QiM QSM.
Import Qy1 QqJ.

Import QMD QY QT Qah Qca Qd7 Qc8 QeV Qfc QfD Qcm Qor QZ Qsp Qpr QaK Qcq QwE QKM Qmn QAy QK6 QbS Qa4 QcP QaR Qxd Qd2 QqG Qab QaN Qbz Qjv QFJ Qjg QoT Qex QGk Qjy QJZ QfA Qqj Qaf QhA Qvu QJ Qac QmC Qcn Qua QeB Qaa QaF QgD Qrc QGE QsB Qjt Qos QKf Qao Qau Qox.
Import Qm9 Qyz QsF QQI Qgu Qav Qdm Qak QO8 QQ Qai QUl QN QtQ QG Q2D QYJ QIQ Qqx Qs7 QUE QZO QZk QTd Q2W Q27 Q3q.
Import QNy.
Import QNd Qnh QRW QCD Qzh QuI QEu BBPc QNr BBJump BBSwap QN4 QN9 QOa QLV QHs BBCopy QJ3 QnG Qkp Qdx QoS Qp7 Q4R Q4S.
Import QabH Qaud Q5E Q57 Q4D QI8 QzD QLX QQt QBn QC8 Qs3.
Import panSem.
Import Qaoc.
Import Qdg.
Import QMx.
Import Q8x.
Import Qty.
Import Qy2.
Import QwS.
Import Qax.
Import QdM.
Import QatZ Qq6 Qrg Qt4 QC1 Qx3 QeP Qak QQ.
Import QkO.
Import QaT QeN Qbf QcY QGb QdF.
Import QaQs QaM6 QaTa QaKW QaMj.
Open Scope N_scope.
Import QaRf Q49.
Import QqJ Qkp QhV QbD Qjf QaMj QaM6 QaKW QGb Qa7 QaDz QKy Qa8T QaLL QatH Q2C.
Import QaLQ Qb06 QbU2 Qctp Qbo6 QchH QchI QcJJ QcJK QcJL.
Import QaQu.
Local Opaque evaluate guest_table guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 


Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->Qav5.pairs_funded frame_iteration s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(covered_map _ _ _ (covered_both _ _ Qc7v.done_pairs_hold QaMl.done_pairs_hold)).
intros input ctxt s0 k [B P] s t At Run;split;[exact(B s t At Run)|exact(P s t At Run)].
Qed.
End Qb09.

Module QaEc.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.
Import QeN.
Import words.
Import QawK.
Import QaGN.
Import QaKs QamV Qq6 Qrg.
Import Qaue QaMl QaqJ Qav4 QaxA Qav5.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Lemma pre_entry {F} root (start:state 64 F) n:
returns_paid lean_rate root start run_body n ->
rate_holds lean_rate root start (with_pre n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body) by exact(f_equal body_of (eq_trans (eq_sym D) Qarw.run_decl)). subst body.
exact(P s R M H).
Qed.
End QaEc.

Module Qaz7.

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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import Qvr Q6H.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.
Import QaT QHI Qcu.
Import QeN Qac QbQ.
Import QcY QL2 QaZ.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import Qvr Q6H QauK.
Import QU QaB QcY QeN QL2 QaZ QarZ QaM7 QW9.
Import Qau2 QaNT QaLM QawK.
Import Qaxz.
Import Qayu QaxA QakG Qaov.
Import QaTc QaSf QaqJ QaMk.
Import Qaz6 QaTd QaTe.
Import Qav5.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Lemma hot_rate_lift {F} root (start:state 64 F) p n:
floor_ok p=true ->returns_paid witness_rate root start p n ->
returns_paid lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(floor_room p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root (start:state 64 F):
paid_env witness_rate root start (QKe.rate_of hot_layers) ->
List.Forall (rate_holds lean_rate root start) hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import QaEc QaGN Qaue.
Definition split_rows price m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 create_plan (hot_rows++seeded_rates lean_rate m [with_pre price]).
Lemma split_cost {F} root (start:state 64 F) m R n:
(forall f args out,known m sharp_rows f args=Some out ->reached_row root start f args out) ->
List.Forall (rate_holds lean_rate root start) R ->
paid_split lean_rate m R split_all=Some n ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(known_case s (strlit "op") split_all eq_refl)as(a & Ia & Kn).
destruct(most_paid (paid_range lean_rate m R) split_all n a C Ia)as(j & Q & Le).
unfold paid_range in Q.
destruct(walk_ok lean_rate _ sharp_loops R root start A
(loops_hold root start) B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=upper_map marked_given in paid_split lean_rate m (split_rows price m) split_all.

 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote (normal_lookup (upper_map marked_given)) [(dispatch_name,done_flat)] frame_step_select with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote (normal_lookup (upper_map marked_given)) [(dispatch_name,done_flat)] frame_step_select=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root (start:state 64 F) gs price q:
rate_holds lean_rate root start (with_pre price) ->
(let m:=upper_map gs in paid_split lean_rate m (split_rows price m) split_all=Some q) ->
List.Forall (given_on root start) gs ->
paid_env witness_rate root start (QKe.rate_of hot_layers) ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) q.
Proof.

intros Pre Check G E.
refine(split_cost root start _ _ _ (rows_hold _ _ _ G) _ Check).
unfold split_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold seeded_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 exit_plan [].
Definition exit_cost m:=walk lean_rate (known m sharp_rows) sharp_loops (exit_rows m) 200 [] frame_finish_select.

Definition lower_given:=List.app restore_given [(strlit "destroy_storage",marked_price)].
Lemma revert_exit_checked:is_some (exit_cost (upper_map lower_given)) revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using upper_map normal_lookup frame_finish_select walk known sharp_loops.
Lemma revert_exit_paid {F} root (start:state 64 F):
List.Forall (given_on root start) lower_given ->
returns_paid lean_rate root start frame_finish_select revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ sharp_loops _ root start (rows_hold _ _ _ G)
(loops_hold root start) _ 200%nat _ [] _ s (is_some_eq _ _ revert_exit_checked) At M H _).
- unfold exit_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor].
- intros x a v A;discriminate A.
Qed.

Import QaMl.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call (set_clock k s0) frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at lean_rate s frame_iteration price).
Theorem finished_dear:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price ->given_in_rounds round_given ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given Qb09.done_pairs_hold) (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k (((G & Pair) & Site & Union) & E & Logs & Undo) s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:paid_env witness_rate frame_iteration s (QKe.rate_of hot_layers)).
{ intros f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). }
assert(P:paid_env lean_rate frame_iteration s (QKe.rate_of [(dispatch_name,done_flat)])).
{ apply paid_env_put.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite dispatch_decl in D;injection D as _ <- _;exact(marked_dispatch _ _ marked_given pre_new done_flat (QaEc.pre_entry _ _ _ (run_precompile_paid _ _ G (Pair s t At Run))) done_checked Gm B). }

pose proof(upper_env _ _ _ Gm)as Env.
assert(GU:List.Forall (given_on frame_iteration s) scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(given_one _ _ "htab_union_into" _ _ _ (Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall (given_on frame_iteration s) new_given).
{ constructor;[|exact G].
refine(given_one _ _ "incorporate_child_on_success" merge_prefix scratch_merge_flat _ (scratch_merge_reached _ _ GU (Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall (given_on frame_iteration s) restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall (given_on frame_iteration s) lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s)).
{ refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). }
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+(28+revert_exit_flat)) eq_refl _).
refine(exclusive_sequence _ s done_select revert_exit_flat _ (proj1 M) M H _ (N.le_refl _) _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _ (reached_child _ _ _ _ _ _ Sq (seq_left_run _ _ _)) M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u (reached_child _ _ _ _ _ _ Sq (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hu).
Qed.
End Qaz7.

Module QchW.
Import Base.
Import panLang.
Import panSem.
Import Qa43 Qhv QaN.
Import List.
Import ListNotations.
Open Scope N_scope.

 
Section Walk.
Context {F:Type} (charge:prog 64->N) (p:prog 64) (frame:N->state 64 F)
(size terminal edge:N) (progress:N->N).
Local Definition at_index i fuel := set_clock fuel (frame i).
Variable advance : forall i fuel r t k, i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p (at_index i fuel)=Some k ->
k+progress i<=terminal \/ exists j fuel' h, j<size /\ fuel'<fuel /\
evaluate(p,at_index j fuel')=(r,t) /\ source_work charge p (at_index j fuel')=Some h /\ k+progress i<=edge+h+progress j.

Theorem indexed_progress_work fuel i r t k : i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p (at_index i fuel)=Some k -> k+progress i<=terminal+edge*size.
Proof.
intros small run good work.
assert (trace:forall f x h,x<size -> evaluate(p,at_index x f)=(r,t) ->
source_work charge p (at_index x f)=Some h -> exists path:list N,List.NoDup path /\
(forall y,List.In y path -> y<size /\ exists n,n<=f /\ evaluate(p,at_index y n)=(r,t)) /\
h+progress x<=terminal+edge*N.of_nat (List.length path)).
{ induction f as [f IH] using (well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct (advance x f r t h fits E good W) as [stop|(y & f' & j & ys & lt & next & grade & spent)].
- exists [];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct (IH f' lt y j ys next grade) as (path & unique & seen & cost).
exists (x::path);split.
+ constructor;[|exact unique]. intro twice. destruct (seen x twice) as [_ (n & nf & again)].
apply good. eapply (clock_cycle p (at_index x f) n r t);[cbn;lia|exact E|exact again].
+ split.
* intros a [<-|prev];[split;[exact fits|exists f;split;[lia|exact E]]|].
destruct (seen a prev) as [asize (n & nf & visit)];split;[exact asize|exists n;split;[lia|exact visit]].
* cbn [List.length];rewrite Nat2N.inj_succ;nia. }
destruct (trace fuel i k small run work) as (path & unique & seen & cost).
set (all:=List.map N.of_nat (List.seq 0 (N.to_nat size))).
assert (incl:List.incl path all).
{ intros j J;destruct (seen _ J) as [fit _];apply List.in_map_iff;exists (N.to_nat j);split;
[apply N2Nat.id|apply List.in_seq;lia]. }
pose proof (List.NoDup_incl_length unique incl) as limit.
unfold all in limit;rewrite List.length_map,List.length_seq in limit;nia.
Qed.
End Walk.
End QchW.

Module Qc7z.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import QsP Qbd5 Q0o QLI Qgw QdD Qtv QKx QaIo QbUz.
Import IRBackCapDecoderItems QOZ QNA QbKO Qac QrV QDM QaFf.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work affine_prices ordinaryDomain.

Definition short_equal (n:N):=88+735*n.
Theorem short_spec F:@spec_ok F (strlit "memeq") (priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>short_equal (w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ (specs_nil) memeq_lookup eq_refl).
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
cbn[short_equal]in Hx,Hr.
destruct(N.eq_dec (w2n n) 0) as [Z|Nz].
2:{ apply memeq_goes;intros;[apply Hx|apply Hr;[|exact I]];unfold memeq_steps,memeq_base,memeq_rate,short_equal in *;lia. }
replace n with (n2w 0:word 64) in * by(rewrite <-Z;apply n2w_w2n).
change(w2n(n2w 0:word 64))with 0 in *.
unfold guestFn_memeq;open_step;walk.
all:repeat match goal with |- goes _ _ (While _ _) ?l _ ?c _ _ _ _=>
apply(open_loop(fun e _ k=>e=l /\k=c));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[apply Hx;unfold after,short_equal;lia|split;intro;[contradiction|walk]]]end.
all:try solve[apply Hx;unfold after,short_equal;lia|apply Hr;[unfold after,short_equal;lia|exact I]].
all:exfalso;match goal with H:(if word_cmp Equal (n2w 0) (n2w _) then _ else _)<>_ |- _=>apply H;reflexivity end.
Qed.
End Qc7z.

Module QcJQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import QsP Qbd5 Q0o QLI Qgw QdD Qtv QKx QaIo QbUz.
Import IRBackCapDecoderItems QOZ QNA QbKO Qac QrV QDM QaFf.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work affine_prices ordinaryDomain.

 
Import Qc7z QchW.
Definition walk_round (L:N):N:=240+735*L.
Definition walking pos node nibs (n:word 64):env:=[(strlit "pos",ValWord pos);(strlit "node",ValWord node);(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Section Walk.
Variable F:Type.
Lemma mpt_fail_lookup:FLOOKUP guest_table (strlit "mpt_fail")=Some([(strlit "code",One)],(function_body guestFn_mpt_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma mpt_fail_ok:@spec_ok F (strlit "mpt_fail") (fails 10).
Proof.
apply(body_ok F [] 10 _ _ _ _ _ (specs_nil) mpt_fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as [|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_mpt_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Definition memeq_priced:spec:=priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>short_equal (w2n n)|_=>0 end) (fun _ _=>True).
Definition node_table:specs:=[(strlit "memeq",memeq_priced);(strlit "mpt_fail",fails 10)].
Lemma node_table_ok:@specs_ok F node_table.
Proof. apply specs_cons;[exact(short_spec F)|apply specs_cons;[exact mpt_fail_ok|apply specs_nil]]. Qed.

 
Lemma round_goes pos node nibs n w:w2n pos<=w2n n ->
goes node_table 40 walk_body (walking pos node nibs n) w 0 (fun k=>k<=walk_round (w2n n)) (fun _ _ k=>k<=walk_round (w2n n))
(fun l _ k=>k<=walk_round (w2n n) /\ordinaryDomain node /\exists pos' node',l=walking pos' node' nibs n /\w2n pos'<=w2n n /\k+735*w2n pos<=225+735*w2n pos') (fun _ _ k=>k<=walk_round (w2n n)).
Proof.
intro Le;unfold walk_body,walking;cbn [snd trie_loop function_body guestFn_trie_walk panLang.body];open_step;unfold node_table,memeq_priced;look.
all:unfold after,walk_round in *;tests.
all:try match goal with K:_<=short_equal (w2n ?x) |- _=>
assert(w2n x<=w2n n) by (first[match goal with Q:x=(_-_)%w |- _=>rewrite Q,sub_value by exact Le;lia end
|match goal with Q:w2n x<=w2n (_-_)%w |- _=>rewrite sub_value in Q by exact Le;lia end]);
unfold short_equal in * end.
all:try lia.
all:try match goal with D:ordinaryDomain ?a |- ordinaryDomain ?a=>exact D |D:ordinaryDomain (?a+n2w 0)%w |- ordinaryDomain ?a=>rewrite (proj1 WORD_ADD_0) in D;exact D end.
- eexists _,_;split;[reflexivity|];match goal with Q:w2n ?x<=w2n (_-_)%w |- _=>rewrite sub_value in Q by exact Le;pose proof(below_wrap n);rewrite sum_value by lia;lia end.
- eexists _,_;split;[reflexivity|].
assert(w2n pos<>w2n n) by (intro Q;match goal with H:pos<>n |- _=>apply H end;rewrite <-(n2w_w2n pos),Q;apply n2w_w2n).
pose proof(below_wrap n);rewrite add_small by lia;lia.
Qed.
Lemma round_facts (s t:state 64 F) pos node nibs n r k:mapped s ->env_is s (walking pos node nibs n) ->w2n pos<=w2n n ->
evaluate(walk_body,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps walk_body s=Some k ->
k<=walk_round (w2n n) /\(r=None ->ordinaryDomain node /\exists pos' node',env_is t (walking pos' node' nibs n) /\w2n pos'<=w2n n /\k+735*w2n pos<=225+735*w2n pos').
Proof.
intros M E Le Run Nt K.
pose proof(goes_sound node_table 40 node_table_ok walk_body s _ _ 0 _ _ _ _ M E (world_exists F s) (round_goes pos node nibs n _ Le) r t k Run Nt K) as Out;rewrite N.add_0_l in Out.
destruct r as [[]|];cbn [outcome] in Out;try contradiction;try(split;[exact Out|discriminate]);
[destruct Out as(l' & w' & _ & _ & Q)|destruct Out as(w' & _ & Q)|destruct Out as(l' & w' & El & _ & Q & D & p' & n' & -> & B)];
try(split;[exact Q|discriminate]).
split;[exact Q|intros _;split;[exact D|exists p',n';split;[exact El|exact B]]].
Qed.
End Walk.
End QcJQ.

Module Qa1j.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import QsP Qbd5 Q0o QLI Qgw QdD Qtv QKx QaIo QbUz.
Import IRBackCapDecoderItems QOZ QNA QbKO Qac QrV QDM QaFf.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work affine_prices ordinaryDomain.

Import QchW QcJQ.
Section Walk.
Variable F:Type.
 
Definition placed (s:state 64 F) pos node:=assign_pair walk_node walk_pos (ValWord pos) (ValWord node) s.
Lemma placed_env s pos node nibs n:env_is s [(strlit "nibs",nibs);(strlit "nlen",ValWord n)] ->env_is (placed s pos node) (walking pos node nibs n).
Proof.
intros E x v u A U;unfold walking,placed,assign_pair in *;cbn [set_var set_locals locals] in U;rewrite !FLOOKUP_UPDATE in U.
cbn [assoc] in A;change walk_node with (strlit "node") in U;change walk_pos with (strlit "pos") in U.
destruct(name_eqb_spec x (strlit "pos")) as [->|P];[destruct(decide _) as [Q|_];[discriminate Q|];destruct(decide _);congruence|].
destruct(name_eqb_spec x (strlit "node")) as [->|N0];[destruct(decide _);congruence|].
destruct(decide _) as [Q|_];[congruence|];destruct(decide _) as [Q|_];[congruence|].
exact(E x v u A U).
Qed.
Lemma some_eq (a b:N):Some a=Some b ->a=b.
Proof. congruence. Qed.
Section Loop.
Variable s:state 64 F.
Variables (nibs:panSem.v 64) (n:word 64).
Hypothesis M:mapped s.
Hypothesis E:env_is s [(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While walk_guard walk_body).
Lemma loop_step pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f (placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work statement_steps loop (set_clock f (placed s pos node))=Some k ->
k<=8+P \/ordinaryDomain node /\exists pos' node' f' h,w2n pos'<=L /\f'<f /\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\
source_work statement_steps loop (set_clock f' (placed s pos' node'))=Some h /\k+735*w2n pos<=229+h+735*w2n pos'.
Proof.
intros Le Run Nt W;set(st:=set_clock f (placed s pos node)) in *.
change (statement_steps loop) with 4 in *.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
change (statement_steps loop) with 4 in W.
destruct(eval st walk_guard) as [[[v]|xs|nm xs]|];try solve[left;injection W as <-;lia].
destruct(bool_decide (v=n2w 0));cbn [negb andb] in W,Run;[left;injection W as <-;lia|].
destruct(clock st=?0) eqn:Z;[left;injection W as <-;lia|apply N.eqb_neq in Z].
cbn [andb negb] in W;destruct(evaluate(walk_body,dec_clock st)) as [res u] eqn:B.
assert(nt:res<>Some TimeOut) by (intros ->;injection Run as <- _;contradiction).
destruct(source_work_total statement_steps walk_body (dec_clock st)) as [j J].
assert(M':mapped (dec_clock st)) by exact M.
assert(E':env_is (dec_clock st) (walking pos node nibs n)) by exact(placed_env s pos node nibs n E).
destruct(round_facts F _ _ pos node nibs n res j M' E' Le B nt J) as [Cap Next].
rewrite <-source_work_unfold,J in W.
destruct res as [res|].
{ left;destruct res;try(exfalso;exact(read_exit_control walk_reads walk_body eq_refl _ _ B));change(Some(4+(j+0))=Some k) in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl) as (D & pos' & node' & Eu & Le' & Pay).
cbn [repeats_loop] in W;destruct(source_work_total statement_steps loop u) as [a A];rewrite A in W;change(Some(4+(j+a))=Some k) in W;apply some_eq in W;subst k.
destruct(keeps_word_sound walk_pos walk_body eq_refl (dec_clock st) u) as [np NP];[|exact B|].
{ exists pos;unfold has_word,st,placed,assign_pair;cbn [dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos') as -> by (assert(Q:ValWord np=ValWord pos') by (refine(Eu walk_pos (ValWord pos') _ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B) as Less;cbn [clock dec_clock set_clock] in Less;change(clock st) with f in Less,Z.
assert(Stop:enters_loop walk_guard u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite source_work_unfold in A;cbn [work_layer] in A;rewrite Off in A;change(Some(4+0)=Some a) in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)walk_node) as[[[nn]|fs|nm fs]|] eqn:NN.
2-4:left;apply Stop,missing_node_guard;unfold has_word;intros x H;rewrite NN in H;discriminate H.
assert(nn=node') as -> by (assert(Q:ValWord nn=ValWord node') by (refine(Eu walk_node (ValWord node') _ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock (clock u) (placed s pos' node')).
{ unfold placed;rewrite <-lookup_frame_pair;apply walk_frame_rebuild;[exact(walk_frame (dec_clock st) u None (proj1 M') B)| |exact NP|exact NN].
intros x N0 P0;rewrite(walk_other x (dec_clock st) u N0 P0 B).
unfold st,placed,assign_pair;cbn [dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
exists pos',node',(clock u),a;split;[exact Le'|split;[lia|split;[rewrite <-U;exact Run|split;[rewrite <-U;exact A|lia]]]].
Qed.
Definition walk_cell i:=mapped_cell (i/(L+1)).
Definition walk_place i:word 64:=n2w (i mod (L+1)).
Lemma place_small i:w2n (walk_place i)=i mod (L+1).
Proof. unfold walk_place;rewrite w2n_n2w;apply N.mod_small;pose proof(below_wrap n) as B;unfold wrap in B;pose proof(N.mod_lt i (L+1) ltac:(lia));change(dimword 64) with 18446744073709551616;lia. Qed.
Lemma placed_index (p a:word 64):ordinaryDomain a ->w2n p<=L ->exists i,i<mapped_cells*(L+1) /\walk_cell i=a /\walk_place i=p.
Proof.
intros D Le;destruct(mapped_index a D) as(c & Small & ->);exists(c*(L+1)+w2n p).
assert(Q:(c*(L+1)+w2n p)/(L+1)=c) by(rewrite N.add_comm,N.div_add,N.div_small by lia;lia).
assert(R:(c*(L+1)+w2n p) mod (L+1)=w2n p) by(rewrite N.add_comm,N.Div0.mod_add;apply N.mod_small;lia).
split;[|split;[unfold walk_cell;rewrite Q;reflexivity|unfold walk_place;rewrite R;apply n2w_w2n]].
clear -Small Le;generalize mapped_cells L Small Le;intros m l S B;nia.
Qed.
Theorem walk_loop_work pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f (placed s pos node))=(r,t) ->r<>Some TimeOut ->
source_work statement_steps loop (set_clock f (placed s pos node))=Some k ->k<=2*(8+P)+229*(mapped_cells*(L+1)).
Proof.
intros Le Run Nt W.
destruct(classic(ordinaryDomain node)) as[D|Out].
2:{ destruct(loop_step pos node f r t k Le Run Nt W) as[B|(D & _)];[clear -B;lia|contradiction]. }
destruct(placed_index pos node D Le) as(i & Small & C & Q).
eapply N.le_trans with (m:=k+735*w2n(walk_place i));[lia|].
refine(indexed_progress_work statement_steps loop (fun i=>placed s (walk_place i) (walk_cell i)) (mapped_cells*(L+1)) (2*(8+P)) 229 (fun i=>735*w2n(walk_place i)) _ f i r t k Small _ Nt _);unfold QchW.at_index;cbv beta.
2:{ rewrite C,Q;exact Run. }
2:{ rewrite C,Q;exact W. }
clear -M E;intros x g o v h Fits Run Nt W.
assert(Px:w2n (walk_place x)<=L) by(rewrite place_small;pose proof(N.mod_lt x (L+1) ltac:(lia));lia).
unfold QchW.at_index in *;cbv beta in *.
destruct(loop_step _ _ g o v h Px Run Nt W) as[B|(D & pos' & node' & g' & h' & Le' & Lt & Run' & W' & Cost)];[left;unfold walk_round in *;lia|].
destruct(classic(ordinaryDomain node')) as[D'|Out].
- destruct(placed_index pos' node' D' Le') as(y & Fy & C' & Q');right;exists y,g',h';rewrite C',Q'.
split;[exact Fy|split;[exact Lt|split;[exact Run'|split;[exact W'|exact Cost]]]].
- left;destruct(loop_step _ _ g' o v h' Le' Run' Nt W') as[B|(D' & _)];[unfold walk_round in *;lia|contradiction].
Qed.
End Loop.
 
Definition walk_total (L:N):N:=20+(2*(8+walk_round L)+229*(mapped_cells*(L+1))).
Theorem trie_walk_work (s:state 64 F) nibs n L:mapped s ->FLOOKUP(locals s)(strlit "nibs")=Some nibs ->has_word s (strlit "nlen") n ->w2n n<=L ->
Qfz.work_at s (function_body guestFn_trie_walk) (walk_total L).
Proof.
intros M Nibs Nlen Le r t k E good W.
change (function_body guestFn_trie_walk) with (Dec walk_pos One (panLang.Const(n2w 0))
(Seq (While walk_guard walk_body) (panLang.Return lookup_result))) in E,W.
set(total:=2*(8+walk_round (w2n n))+229*(mapped_cells*(w2n n+1))).
assert(Mono:total<=2*(8+walk_round L)+229*(mapped_cells*(L+1))).
{ unfold total;clear -Le;assert(R:walk_round (w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l,N.mul_le_mono_l,N.add_le_mono_r;exact Le. }
enough(H:k<=2+(1+total+5)).
{ unfold walk_total;revert Mono;generalize (2*(8+walk_round L)+229*(mapped_cells*(L+1)));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps (panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps lookup_result))).
eapply fine_decl_at;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as <-.
eapply fine_then_return;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var walk_pos (ValWord(n2w 0)) s) in *.
assert(Env:env_is st [(strlit "nibs",nibs);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn [set_var set_locals locals] in U;rewrite FLOOKUP_UPDATE in U;cbn [assoc] in A.
destruct(name_eqb_spec x (strlit "nibs")) as[->|_];[destruct(decide _) as[Q|_] in U;[discriminate Q|];congruence|].
destruct(name_eqb_spec x (strlit "nlen")) as[->|_];[destruct(decide _) as[Q|_] in U;[discriminate Q|];unfold has_word in Nlen;congruence|discriminate A]. }
destruct(FLOOKUP (locals st) walk_node) as [[[node]|fs|nm fs]|] eqn:NN.
2-4:assert(off:enters_loop walk_guard st=false) by (apply missing_node_guard;unfold has_word;intros w Hw;rewrite NN in Hw;discriminate Hw);
rewrite source_work_unfold in J;cbn [work_layer] in J;rewrite off in J;change(Some(4+0)=Some j) in J;apply some_eq in J;subst j;unfold total;clear;generalize (walk_round (w2n n)) (229*(mapped_cells*(w2n n+1)));intros a b;lia.
assert(Init:st=set_clock (clock st) (placed st (n2w 0) node)).
{ unfold placed;rewrite <-lookup_frame_pair;apply walk_frame_rebuild;[reflexivity|intros;reflexivity| |exact NN].
unfold has_word,st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
exact(walk_loop_work st nibs n M Env (n2w 0) node (clock st) res mid j ltac:(apply N.le_0_l) run nt J).
Qed.
 
Definition walk_spec:spec:=priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>walk_total (w2n n)|_=>0 end) (fun _ _=>True).
Definition lookup_table:specs:=[(strlit "key_to_nibbles",cost_only 4665743689456);(strlit "trie_walk",walk_spec)].
Lemma walk_decl:FLOOKUP guest_table (strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(function_body guestFn_trie_walk,Comb [One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma walk_ok:@spec_ok F (strlit "trie_walk") walk_spec.
Proof.
apply priced_ok.
2:{ intros ps body sh D s w vs kx kr M W Ls Sh [Hx Hr] r t k E Nt K;destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP (globals t)|};split;[apply world_exists|exact(Hr _ _ _ I)]. }
intros ps body sh D s vs M Ls Sh;rewrite walk_decl in D;injection D as <- <- <-.
destruct vs as [|a [|b [|c [|? ?]]]];try discriminate Sh;cbn [List.map snd] in Sh.
destruct c as [[n]|?|? ?];try discriminate Sh.
assert(Lk:env_is s (entry_env [(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)] [a;b;ValWord n])).
{ intros x v u A U;enough(Q:FLOOKUP (locals s) x=Some v) by congruence;rewrite Ls;apply list_env;[reflexivity|exact A]. }
apply(trie_walk_work s b n (w2n n) M);[| |apply N.le_refl].
- rewrite Ls;apply list_env;reflexivity.
- unfold has_word;rewrite Ls;apply list_env;reflexivity.
Qed.
Lemma nibbles_ok:@spec_ok F (strlit "key_to_nibbles") (cost_only 4665743689456).
Proof.
assert(D:FLOOKUP guest_table (strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by (vm_compute;reflexivity).
apply(cost_only_ok F _ _ _ _ _ D);refine(capped_prices_sound F _ _ _ _ _ D _);vm_compute;reflexivity.
Qed.
Definition walk64:N:=Eval vm_compute in walk_total 64.
Definition trie_lookup_price:N:=63000000000000.
Theorem trie_lookup_work:@fine_budget F statement_steps (function_body guestFn_trie_lookup) trie_lookup_price.
Proof.
refine(goes_budget F lookup_table 30 _ [strlit "root";strlit "key_hash32"] _ _ _).
{ apply specs_cons;[exact nibbles_ok|apply specs_cons;[exact walk_ok|apply specs_nil]]. }
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
unfold guestFn_trie_lookup,lookup_table,cost_only,walk_spec;open_step;walk.
all:unfold after in *.
all:try match goal with H:_<=walk_total (w2n (n2w 64)) |- _=>rewrite (literal_value 64 ltac:(reflexivity)) in H;change(walk_total 64) with walk64 in H end.
all:unfold trie_lookup_price,walk64 in *;lia.
Qed.
End Walk.
End Qa1j.

Module QaJb.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Import QajV Qxa Qaog Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.
Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.
Import QeN.
Import words.
Import QawK.
Import QaGN.
Import QaKs QamV Qq6 Qrg.
Import Qaue QaMl QaqJ Qav4 QaxA Qav5.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaEc.



Import Qat0.
 
Import Qa1j.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=upper_step trie_given (given_map trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match normal_lookup leaf_map (strlit "ws_account_leaf") with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:normal_lookup leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app marked_given [(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map (fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate (known (upper_map extras) sharp_rows) sharp_loops 100%nat [] (function_body guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:= fold_rates lean_rate (known (upper_map extras) sharp_rows) sharp_loops 200 names [(strlit "ws_get_account_optional",([top],66322741437990));with_pre pre_new].
End QaJb.

Module QbCg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QacH Qain QbrG QaV1.

Import QaHL QaM4.
 
Definition digit_round:N:=30000.
Definition digit_long:=17*digit_round+20000.
Definition digit_mod:=digit_long+20000.
Definition digit_word:=digit_mod+20000.
Definition digit_work:=digit_word+100.
Ltac dfin Hx:=try(apply Hx;unfold after,digit_long,digit_round in *;lia).
Ltac dturn Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;dfin Hx|reduce;split;intro G].
Ltac denter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,digit_round in *;lia|reduce;split;intro G].
Theorem single_spec F a d:@spec_ok F (strlit "divmnu") (tracked (single_inputs a d) digit_long (single_result a d)).
Proof.
apply(body_ok F short_table 40 _ _ _ _ _ (short_ok F) long_decl eq_refl).
intros vs w kx kr Sh ((q&r&u&m&v&->&M&A&D&B&V&U&Q&Sep&Out)&Hx&Hr). clear Sh.
unfold guestFn_divmnu,short_table;cbn [function_body body].
one_step;do 2 (one_step;[dfin Hx|]);one_step;one_step;[dfin Hx|];split;intro First.
2:{ discriminate First. }
lwalk;dfin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (single_bits w l a d q u m)) end.
{ split;[reflexivity|]. exists m,0,(n2w 0). split;[lia|]. split.
- apply division_start;[exact D|apply N.div_small;exact A].
- split.
+ intros i I J. rewrite Q by lia. unfold limb.
assert (L:a/d<radix32^i).
{ apply N.Div0.div_lt_upper_bound.
assert (radix32^m<=radix32^i) by (apply N.pow_le_mono_r;[discriminate|lia]). nia. }
rewrite N.div_small by (pose proof (N.pow_nonzero radix32 i ltac:(discriminate));lia).
rewrite N.div_small by exact L. reflexivity.
+ split;[exact U|]. split;[reflexivity|unfold after;lia]. }
intros l w1 cost (Glob&j&c&k&Le&P&T&Read&->&Pay);dturn Hx.
- apply more_left in G;[|unfold wrap;lia].
lwalk;dfin Hx.
+ do 3 eexists. split;[reflexivity|]. rewrite V. split;[exact (proj1 P)|].
split;[change (w2n(digit_at w1 u (j-1))<radix32);rewrite Read by lia;apply limb_small|exact B].
+ match goal with X:divide_result _ _ _ _ |- _ =>
destruct X as (h1&l1&d1&q1&r1&Eq&Ret&W&QR);
injection Eq as E1 E2 E3;subst h1 l1 d1;injection Ret as E4;subst l;subst w'
end.
rewrite V in QR. change (division_prefix (w2n k*radix32+w2n(digit_at w1 u (j-1))) d 1 (w2n q1) (w2n r1)) in QR.
rewrite Read in QR by lia.
assert (J:j-1+1=j) by lia.
destruct (quotient_digit a d (j-1) c (w2n k) _ _ ltac:(rewrite J;exact P) QR) as [Next Val].
lwalk;dfin Hx.
split;[exact Glob|]. exists (j-1),(radix32*c+w2n q1),r1. split;[lia|]. split;[exact Next|]. split.
* intros i I Y. rewrite digit_stored by lia. destruct (N.eqb_spec (j-1) i);[subst i;symmetry;exact Val|apply T;lia].
* split.
-- intros i I Y. rewrite <- Read by lia. unfold digit_at,word_at,stored;cbn [wm].
destruct(decide _) as [X|X];[exfalso;exact(Sep (j-1) i ltac:(lia) ltac:(lia) X)|reflexivity].
-- split;[reflexivity|unfold after in *;lia].
- apply word_test_not in G. cbn [word_cmp] in G. rewrite lower_iff in G.
rewrite small_word in G by (unfold wrap;lia). rewrite small_word in G by (unfold wrap;lia).
apply N.ltb_ge in G. assert (j=0) by lia. subst j.
lwalk;dfin Hx. apply Hr;[unfold after,digit_long,digit_round in *;lia|].
split;[exact Glob|]. exists q. eexists. split;[reflexivity|]. intros i I Y. rewrite <-T by lia.
unfold digit_at,word_at,stored;cbn [wm]. destruct(decide _) as [X|X];[exfalso;exact(Out i Y X)|reflexivity].
Qed.


Theorem ws_cases F a d :
@spec_ok F (strlit "divmnu") (tracked (ws_args a d 2) digit_long (single_result a d)) ->
@spec_ok F (strlit "divmnu") (tracked (ws_any a d) digit_long (single_result a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh ((n&X)&Hx&Hr).
assert(n=1 \/ n=2) by (destruct X as (?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as [->| ->].
- exact (single_spec F a d ps body sh Decl s w vs kx kr M W L Sh (conj (ws_single _ _ _ _ X) (conj Hx Hr))).
- exact (Two ps body sh Decl s w vs kx kr M W L Sh (conj X (conj Hx Hr))).
Qed.
End QbCg.

Module QchX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QacH Qain QasI QaHL QbCg QboY QcsN Qc52 QaM4 Qazq QTz.
Definition keep_read:=tracked (fun _ _=>True) 100 (fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F (strlit "digits_to_u256") keep_read.
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil words_decl eq_refl).
intros vs w kx kr Sh (_&Hx&Hr).
destruct vs as [|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked put_args 200 exact_put);
(strlit "digits_len",tracked word_pair 1000 exact_counted);
(strlit "divmnu",tracked (ws_any a d) digit_long (single_result a d));
(strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F (strlit "divmnu") (tracked (ws_args a d 2) digit_long (single_result a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F (exact_calls a d).
Proof.
intro T;apply specs_cons;[apply exact_put_spec|apply specs_cons;[apply exact_count_spec|apply specs_cons;[apply QbCg.ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d (vs:list(panSem.v 64)) w:=
vs=[ValWord(area base 424);ValWord(n2w 8);word256 (n2w d)] /\
wg w (strlit "u256_ws")=Some(ValWord base) /\ digits_at w (area base 424) a 0 8 /\
a<2^256 /\ 0<d /\ d<2^34 /\ d<=a.
Definition exact_result base a d (_:list(panSem.v 64)) (w:world) (_:panSem.v 64) w':=
wg w' (strlit "u256_ws")=Some(ValWord base) /\ digits_at w' (area base 216) (a/d) 0 8.
Definition clear_state E base a d n target (l:env) (w:world) (k:N):Prop:=
exists i,i<=n /\ l=upd (strlit "i") (ValWord (n2w i)) E /\ k+60*(n-i)<=target /\
cleared base w a d (if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d ->
@spec_ok F (strlit "digits_divmod") (tracked (exact_args base a d) digit_mod (exact_result base a d)).
Proof.
intro T;apply(body_ok F (exact_calls a d) 40 _ _ _ _ _ (exact_calls_ok F a d T) divmod_decl eq_refl).
intros vs w kx kr Sh ((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn [function_body body].
lwalk;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as <-;injection H0 as <-;injection H1 as <-.
destruct(H3 (area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0) eq_refl) as (GG&VV&Frame).
assert(E:four_value (n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold four_value;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:digits_at w' (area base 424) a 0 8).
{ intros j L U. unfold digit_at. rewrite Frame;[apply Read;lia|intros i I;apply cells_distinct;lia]. }
match goal with X:exact_counted _ w' _ ?u,Y:exact_counted _ ?u _ _ |- _=>
destruct Y as (->&m&Em&M&Zm&Tm);destruct X as (->&n&En&N&Zn&Tn);injection Em as ->;injection En as -> end.
change (w2n(n2w 8:word 64)) with 8 in *.
destruct(measured_length _ _ a 8 m A UU M Zm Tm) as (Ma&_).
destruct(measured_length _ _ d 8 n ltac:(change(d<2^256);lia) VV N Zn Tn) as (_&Nd).
pose proof(divisor_length _ _ d n D B VV N Zn Tn) as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1)) by (apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (clear_state l base a d 16 5000)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0) in U;lia]. }
intros l u e (i&Li&->&Pay&Cl);apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,digit_mod,digit_long,digit_round in *;lia|reduce;split;intro G].
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply clear_next;assumption]]]. }
apply word_test_not in G;cbn [word_cmp] in G;rewrite lower_iff in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16) by lia;subst i.
clear G;lwalk;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0 |- _=>apply more_up in L;unfold wrap;lia end. }
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (clear_state l base a d 8 8000)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,digit_mod,digit_long,digit_round in *;lia|reduce;split;intro G].
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply clear_remainder;assumption]]]. }
clear G;lwalk;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,digit_mod,digit_long,digit_round in *;lia|].
subst w'1.
match goal with Y:single_result _ _ _ _ _ _ |- _=>destruct Y as (Keep&q&tail&Eq&Ans);injection Eq as <- _ end.
split;[rewrite Keep;exact (proj1 (proj1 Cl'))|exact Ans].
Qed.
End QchX.

Module Qc7A.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QacH Qain QasI QaHL QbCg QboY QcsN QcIY QaM4 QchX Qchq Qc53 QbrG Qazq QTz Qb0L.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,
tracked (exact_args base a d) digit_mod (exact_result base a d) vs w kx kr.
Definition both_calls a b c d x:specs:=[
(strlit "u256_lt",tracked (lt_args a b c d x) 100 (lt_post a b c d x));
(strlit "udivmod",tracked small_inputs 7000 small_result);
(strlit "u256_to_digits",tracked put_args 200 exact_put);
(strlit "digits_divmod",flex_digits (four_value a b c d) (w2n x));
(strlit "digits_to_u256",tracked (read_args (four_value a b c d/w2n x)) 100 (read_result (four_value a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F (four_value a b c d) (w2n x) ->
@specs_ok F (both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply lt_value|apply specs_cons;[apply small_value|apply specs_cons;[apply exact_put_spec|apply specs_cons;[|apply specs_cons;[apply read_spec|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh (base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n (_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=
exists a b c d r s t u, v=panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ four_value a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal (n2w _) (n2w 1) then _ else _)=_ |- _=>discriminate H | H:(if word_cmp Equal (n2w 0) (n2w 1) then _ else _)<>_ |- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with |- _ /\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F (four_value a b c d) (w2n x) ->
@spec_ok F (strlit "u256_divmod") (tracked (lt_args a b c d x) digit_word (result_pair (four_value a b c d/w2n x))).
Proof.
intros P B T;apply (body_ok F (both_calls a b c d x) 40 _ _ _ _ _ (both_calls_ok F a b c d x T) both_decl eq_refl).
intros vs w kx kr Sh (E&Hx&Hr);unfold lt_args in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,quad_value,word256,zw;cbn [function_body body];together;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
{ apply word_test in H;cbn [word_cmp] in H;apply bool_decide_spec in H.
apply or_pair_zero in H as [X _];subst x;change (0<0) in P;lia. }
{ reflexivity. }
match goal with Y:lt_post _ _ _ _ _ _ _ _ _ |- _=>destruct Y as (->&[(->&L)|(->&L)]) end.
- unfold ValWord;together;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
apply Hr;[unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
+ exists a,x;split;[reflexivity|split;[exact P|lia]].
+ match goal with Y:small_result _ _ _ _ |- _=>destruct Y as (aa&xx&q&r&Eq&->&_&QR);injection Eq as <- <- end.
match goal with E:(if word_cmp Equal (word_or _ _) _ then _ else _)<>_ |- _=>
apply word_test in E;cbn [word_cmp] in E;apply bool_decide_spec in E;
rewrite !or_pair_zero in E;destruct E as (->&->&->&_) end.
together;apply Hr;[unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia|].
do 8 eexists;split;[reflexivity|].
change (w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(division_read _ _ _ _ QR)).
+ destruct v as [[base]|?|? ?];cbv beta iota;together;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
destruct(H6 (area base 424) a b c d eq_refl) as (GG&DD&_).
assert(Lim:four_value a b c d<2^256).
{ clear;pose proof(below_wrap a);pose proof(below_wrap b);pose proof(below_wrap c);pose proof(below_wrap d);unfold four_value,wrap in *;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia)|]. intros r u cost C (GU&Q);together;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
match goal with Y:wg u _=Some ?z |- _=>is_var z;rewrite GU in Y;injection Y as <- end. unfold ValWord;cbv beta iota.
together;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
{ exists (area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize (four_value a b c d);intros y;nia. }
destruct H9 as (_&e&f&g&h&->&Ans).
destruct (quad_words r (eq_sym H7)) as (r1&r2&r3&r4&->).
unfold quad_value;cbv beta iota;together;try(apply Hx;unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia).
apply Hr;[unfold after,digit_word,digit_mod,digit_long,digit_round in *;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End Qc7A.

Module QcJR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QacH Qain QasI Qbaz Qazq Qeu QTz QboY Qb0K Qb7X Qchr Qb0L Qjj.
Definition small_quotient (vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=
forall a b c d x, vs=[quad_value a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->
exists e f g h,v=quad_value e f g h /\ four_value e f g h=four_value a b c d/w2n x.
Import QbCg.
Definition word_input (vs:list(panSem.v 64)) (_:world):Prop:=
exists a b c d x, vs=[quad_value a b c d;word256 x] /\ 0<w2n x /\ w2n x<2^34.
Definition div_op:spec:=fun vs w kx kr=>
tracked word_input digit_work small_quotient vs w kx kr \/
tracked (fun _ _=>True) quotient_work_price (fun _ _ _ _=>True) vs w kx kr.
Definition trap_op:=op_spec (strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[
(strlit "u256_from_word",from_op);
(strlit "u256_is_zero",zero_op);
(strlit "u256_mul",op_spec (strlit "u256_mul") fast_in fast_out);
(strlit "u256_mul_full",op_spec (strlit "u256_mul_full") full_in full_out);
(strlit "u256_div",div_op);
(strlit "u256_add",cost_only 100000);
(strlit "trap_with",trap_op)].
Local Transparent guest_table guestAst.
Lemma add_decl:decl_of (strlit "u256_add") binary_args (function_body guestFn_u256_add) (Comb [One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Lemma taylor_ops_ok F:@spec_ok F (strlit "u256_div") div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply zero_spec|].
apply specs_cons;[apply fast_spec|].
apply specs_cons;[apply full_spec|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply (fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ trap_lookup _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(trap_excludes_return _ _ _ E).
Qed.
Example trap_price:fixed_cost (strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
End QcJR.

Module QdLX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QacH Qain QasI Qbaz Qazq Qeu QTz QboY Qb0K Qb7X Qchr Qb0L QcJR QbCg.
Definition blob_inputs (vs:list(panSem.v 64)) (_:world) :=exists n, vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 4500000000000 (fun _ _ _ _=>True).
Local Transparent guest_table guestAst.
Lemma exp_decl:decl_of (strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (function_body guestFn_taylor_exponential) (Comb [One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Local Opaque fixed_cost quotient_work_price.
Ltac pay_series := unfold after in *;unfold digit_work,digit_word,digit_mod,digit_long,digit_round in *;
repeat match goal with H: ?X |- _ => lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den := (n2w 11684671:word 64).
Lemma quad_limit a b c d:four_value a b c d<2^256.
Proof.
pose proof(below_wrap a);pose proof(below_wrap b);pose proof(below_wrap c);pose proof(below_wrap d).
unfold four_value,wrap in *;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->
0<i*11684671 /\ i*11684671<2^34 /\ w2n (n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den) with 11684671;lia.
Qed.
Definition series (n:word 64) (l:env) (_:world) (k:N):Prop:=
exists i out a b c d z,
l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord (n2w i));(strlit "out",out);
(strlit "acc",quad_value a b c d);(strlit "num",word256 n);(strlit "den",word256 den);
(strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\
(z=n2w 0 <-> four_value a b c d<>0) /\
taylor_window (w2n n) 11684671 i (four_value a b c d) /\ k+1100000*(1284-i)<=1500000000.
Ltac from_eq:=match goal with H:from_post [Val (Word ?x)] _ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with |- _ /\ _=>split end].
Lemma blob_spec F:@spec_ok F (strlit "u256_div") div_op ->@spec_ok F (strlit "taylor_exponential") blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _ (taylor_ops_ok F D) exp_decl eq_refl).
intros vs w kx kr Sh ((n&->)&Hx&Hr);destruct n as [[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as [MC FC].
unfold guestFn_taylor_exponential,taylor_ops,from_op,zero_op,op_spec,trap_op,div_op,op_spec;open_step;twalk;try(apply Hx;pay_series).
{ exists (n2w 1),den;split;reflexivity. }
match goal with H:fast_out _ ?v |- _=>specialize(H (n2w 1) den eq_refl);subst v end.
match goal with H:zero_post _ _ ?v _ |- _=>destruct (H den (n2w 0) (n2w 0) (n2w 0) eq_refl) as (z&->&Nz) end.
apply(open_loop (series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply taylor_initial;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k (i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W) as Lo. pose proof(proj1(proj2 W)) as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;try (right;twalk);rewrite ?quotient_work_value in *;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:four_value a b c d<>0).
{ apply Nz;cbn [word_cmp] in G;destruct(bool_decide _) eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(taylor_active _ _ _ _ W A)) as Step.
match goal with H:full_out _ ?p |- _=>destruct (H a b c d n eq_refl) as (aa&bb&cc&dd&ee&ff&gg&hh&->&P) end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or [ee;ff;gg;hh]=Some (word_or ee (word_or ff (word_or gg (word_or hh (n2w 0)))))) by reflexivity.
change (wordLang.word_op Or [ee;ff;gg;hh]) with (Some (word_or ee (word_or ff (word_or gg (word_or hh (n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists (n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step) as (_&L&V). rewrite V. clear -L. exact (N.lt_trans _ (2^34) (2^64) L eq_refl). }
assert(High:four_value ee ff gg hh=0).
{ apply or_quad_zero. cbn [word_cmp] in H4. destruct(bool_decide _) eqn:E.
- apply bool_decide_spec in E;exact E.
- apply (f_equal w2n) in H4;discriminate. }
destruct(limb_factor i Lo Step) as (Pos&Lim&V).
match goal with H:fast_out _ ?x |- _=>specialize(H (n2w i) den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w (i*11684671):word 64)=i*11684671) by(clear -Lim;apply small_word;unfold wrap;lia).
left;open_tracked.
{ exists aa,bb,cc,dd,(n2w(i*11684671):word 64);split;[reflexivity|rewrite Di;auto]. }
{ intros digitK BK;apply Hx;clear -Pay H H1 H5 H7 MC FC Step BK;unfold after,digit_work,digit_word,digit_mod,digit_long,digit_round in *;lia. }
intros vq wq k4 Bq ResultQ.
twalk;try(apply Hx;first[clear -Pay H H1 H5 H7 MC FC Step Bq H8|clear -Pay H H1 H5 H7 MC FC Step Bq];unfold after,digit_work,digit_word,digit_mod,digit_long,digit_round in *;lia).
match goal with H:small_quotient _ _ ?q _ |- _=>
destruct(H aa bb cc dd (n2w(i*11684671)) eq_refl ltac:(rewrite Di;exact Pos) ltac:(rewrite Di;exact Lim)) as (j&l&m&o&->&Q) end.
match goal with H:zero_post _ _ ?x _ |- _=>destruct(H j l m o eq_refl) as (nz&->&Z) end.
exists (i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply taylor_advance;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B5:k5<=_ |- _=>clear -Pay H H1 H5 H7 MC FC Step Bq B5 end.
unfold after,digit_work,digit_word,digit_mod,digit_long,digit_round in *;lia.
Qed.
Theorem blob_price F:@spec_ok F (strlit "u256_div") div_op ->
@fine_budget F statement_steps (function_body guestFn_calculate_blob_gas_price) 4500000000100.
Proof.
intros D.
refine(goes_budget F [(strlit "taylor_exponential",blob_op)] 10 _ [strlit "excess_blob_gas"] _ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as [|x [|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn [function_body body];twalk;unfold after in *;try lia.
exists x;reflexivity.
Qed.
End QdLX.

Module IRLowerDivExactQuotient.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QacH Qain QasI QboY QbCg QchX Qchq Qc7A Qazq Qeu QTz QcJR QdLX.
Definition needed_two F:=forall a d, a<2^256 -> 0<d -> d<2^34 -> two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F ->
@spec_ok F (strlit "u256_div") (tracked (lt_args a b c d x) digit_work small_quotient).
Proof.
intros P B Two.
apply(body_ok F [(strlit "u256_divmod",tracked (lt_args a b c d x) digit_word
(result_pair (four_value a b c d/w2n x)))] 20 _ _ _ _ _
(specs_cons _ _ _ (both_value F a b c d x P B (Two _ _ (quad_limit a b c d) P B)) specs_nil) quotient_lookup eq_refl).
intros vs w kx kr Sh (E&Hx&Hr);unfold lt_args in E;subst vs;clear Sh.
unfold guestFn_u256_div,binary_args;cbn [function_body body];together;try(apply Hx;unfold after,digit_work in *;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _ |- _=>destruct Y as (aa&bb&cc&dd&r&s&t&u&->&A) end.
cbv beta iota;together;try(apply Hx;unfold after,digit_work in *;lia).
apply Hr;[unfold after,digit_work in *;lia|].
intros i j k' l y Y _ _;unfold quad_value,word256 in Y;injection Y as <- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F (strlit "u256_div") div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh [((a&b&c&d&x&E&P&B)&Hx&Hr)|(_&Hx&Hr)].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh (conj E (conj Hx Hr))).
- apply (cost_only_ok F _ _ _ _ _ quotient_lookup (quotient_work F) ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
exact I.
Qed.
Theorem blob_from_two F:needed_two F ->
@fine_budget F statement_steps (function_body guestFn_calculate_blob_gas_price) 4500000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End IRLowerDivExactQuotient.

Module Qc7B.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QacH Qain QaHL QbCg QaM4 QchX Qa2u QaV1 QaSa Qa3E.

Import QaVa.
Definition pair_loop a d:=forall base m s w k (kx:N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w -> k<=6000 ->
(forall x,x<=digit_long ->kx x) ->
(forall v u x,x<=digit_long ->wg u=wg w ->digits_at u (area base 216) (a/d) 0 8 ->kr v u x) ->
goes (double_ops d) 38 (fst div_pair_code)
(pair_env base m s (m-2+1) (n2w 0) (digit_at w (area base 144) 1) (digit_at w (area base 144) 0)) w k kx
(fun _ _=>kx)
(fun l u x=>kept (double_ops d) 38 (snd div_pair_code) l u x kx (fun _ _=>kx) (fun _ _=>kx) kr) kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1 (limb d 1)) as [L|L];[destruct(N.le_gt_cases (limb d 1) 3) as [H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape ((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F (double_ops d) 40 _ _ _ _ _ (double_ok F d (conj L H)) long_decl eq_refl).
intros vs w kx kr Sh ((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as ((G&U&V)&Q).
unfold guestFn_divmnu,double_ops,shift_contract,div_call;cbn [function_body body].
one_step;do 2 (one_step;[dfin Hx|]);one_step;one_step;[dfin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;dfin Hx.
{ change ([ValWord(digit_at w (area base 560) 1)]=[ValWord(n2w(limb d 1))]).
rewrite <-(V 1 ltac:(lia) eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as <-;injection H1 as <-.
match goal with Y:_=w /\ exists s,_ |- _=>destruct Y as (->&s&Eq&SC&SL&SU);injection Eq as -> end.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (norm_walk l 3000 1 (fun z i=>wg z=wg w /\ staged base z a d s i))) end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,dividend_area;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);dturn Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;dfin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1) with i by lia. apply stage_divisor;[lia|exact Inv|].
destruct Inv as (((_&_&V0)&_)&_).
apply norm_step;[lia|apply V0;lia|apply V0;lia|lia]. }
apply no_more in G;[subst i|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (norm_walk l 5000 (m-1) (fun z i=>wg z=wg w /\ normalized_area base z a d s m i))) end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1) with m by lia.
match goal with |- normalized_area _ (stored ?v _ _) _ _ _ _ _=>assert(Y:staged base v a d s 0) end.
{
pose proof (stage_divisor base u a d s 0 (masked (word_lsl (word_at u (area base 560)) s)) eq_refl Inv) as Z.
rewrite no_store_offset in Z. apply Z. apply normalized_low;[|lia].
destruct Inv as (((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia) eq_refl);unfold digit_at in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in V0;exact V0. }
apply stage_first;[exact M|exact Y|].
apply normalized_top;[lia|exact A|destruct Y as (((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');dturn Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1) with j by lia. apply stage_dividend;[lia|exact M|exact Inv'|].
destruct Inv' as ((((_&UU&_)&_)&_)&_).
apply norm_step;[lia|apply UU;lia|apply UU;lia|lia]. }
apply no_more in G;[subst j|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
rewrite (span_word m 2) by lia.
match goal with |- goes _ _ _ _ ?state ?cost _ _ _ _=>refine (Core base m s state cost kx kr _ _ Hx _) end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(stage_dividend base u' a d s m 0 (masked(word_lsl (word_at u' (area base 424)) s)) ltac:(lia) M Inv') as Z.
rewrite no_store_offset in Z. apply Z;apply normalized_low;[|lia].
destruct Inv' as ((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia) eq_refl);unfold digit_at in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+ rewrite Keep;exact Gu'.
+ exists (area base 216);eexists;split;[reflexivity|exact Ans].
Qed.
End Qc7B.

Module QdLY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QacH Qain QaHL QbCg QaM4 QaVa Qc7B QbO9 Qb7Y.
Definition finish_state name E q (w0:world) x m0 n top (l:env) (w:world) k:=
exists i,m0<=i /\ i<=n /\ l=upd name (ValWord (n2w i)) E /\ k+100*(n-i)<=top /\
wg w=wg w0 /\ digits_at w q x 0 8.
Lemma finish_division base a d m s w k (kx:N->Prop) (kr:panSem.v 64->world->N->Prop) i t v:
2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->
digits_at w (area base 216) (a*2^s/(d*2^s)) 0 8 ->
k<=17*digit_round+8000 ->
(forall x,x<=digit_long ->kx x) ->
(forall r u x,x<=digit_long ->wg u=wg w ->digits_at u (area base 216) (a/d) 0 8 ->kr r u x) ->
kept (double_ops d) 38 (snd div_pair_code) (pair_env base m s 0 i t v) w k kx
(fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite scaled_div in Q by (try apply N.pow_nonzero;lia).
unfold double_ops,pair_env,div_pair_code;cbn [snd]. lwalk;dfin Hx.
rewrite span_word by lia.
match goal with |-goes _ _ (While _ _) ?e _ _ _ _ _ _=>
apply(open_loop (finish_state (strlit "j") e (area base 216) w (a/d) (m-1) m (17*digit_round+9000))) end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);dturn Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;dfin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite digit_stored by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with (m:=radix32^m);[exact A|].
apply N.le_trans with (m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;dfin Hx.
match goal with |-goes _ _ (While _ _) ?e _ _ _ _ _ _=>
apply(open_loop (finish_state (strlit "i") e (area base 216) w (a/d) 0 2 (17*digit_round+11000))) end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');dturn Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;dfin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite (store_other u' (area base 352) j' _ (area base 216) z) by (apply cells_distinct;lia). apply Qw';lia. }
clear G;lwalk;dfin Hx;apply Hr;[unfold digit_long,after;lia|exact Gw'|exact Qw'].
Qed.
End QdLY.
