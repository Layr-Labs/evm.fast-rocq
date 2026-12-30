From Candidate Require Import ProofBatch0054 ProofBatch0067 ProofBatch0047 ProofBatch0051 ProofBatch0040 ProofBatch0012 ProofBatch0011 ProofBatch0002 ProofBatch0044 ProofBatch0006 ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0024 ProofBatch0003 ProofBatch0023 ProofBatch0045 ProofBatch0046 ProofBatch0071 ProofBatch0069 ProofBatch0068 ProofBatch0057 ProofBatch0070 ProofBatch0055 ProofBatch0028 ProofBatch0086 ProofBatch0074 ProofBatch0077 ProofBatch0036 ProofBatch0056 ProofBatch0025 ProofBatch0026 ProofBatch0021 ProofBatch0076 ProofBatch0038 ProofBatch0014 ProofBatch0035 ProofBatch0037 ProofBatch0034 ProofBatch0001 ProofBatch0039 ProofBatch0062 ProofBatch0041 ProofBatch0088 ProofBatch0081 ProofBatch0010 ProofBatch0022 ProofBatch0009 ProofBatch0018 ProofBatch0004 ProofBatch0020 ProofBatch0032 ProofBatch0155 ProofBatch0087 ProofBatch0090 ProofBatch0091 ProofBatch0163 ProofBatch0125 ProofBatch0078 ProofBatch0029 ProofBatch0059 ProofBatch0060 ProofBatch0139 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0126 ProofBatch0085 ProofBatch0075 ProofBatch0134 ProofBatch0065 ProofBatch0129 ProofBatch0052 ProofBatch0061 ProofBatch0073 ProofBatch0053 ProofBatch0080 ProofBatch0140 ProofBatch0118 ProofBatch0142 ProofBatch0119 ProofBatch0132 ProofBatch0141 ProofBatch0130 ProofBatch0127 ProofBatch0144 ProofBatch0148 ProofBatch0146 ProofBatch0150 ProofBatch0151 ProofBatch0120 ProofBatch0113 ProofBatch0111 ProofBatch0106 ProofBatch0049 ProofBatch0072 ProofBatch0117 ProofBatch0095 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0154 ProofBatch0019 ProofBatch0017 ProofBatch0084 ProofBatch0161 ProofBatch0015 ProofBatch0063 ProofBatch0156 ProofBatch0152 ProofBatch0153 ProofBatch0159 ProofBatch0160 ProofBatch0005 ProofBatch0162 ProofBatch0147 ProofBatch0089 ProofBatch0158 ProofBatch0135 ProofBatch0131 ProofBatch0058 ProofBatch0136 ProofBatch0105 ProofBatch0083 ProofBatch0092 ProofBatch0093 ProofBatch0064 ProofBatch0066 ProofBatch0082 ProofBatch0094 ProofBatch0123 ProofBatch0122 ProofBatch0098 ProofBatch0100 ProofBatch0121 ProofBatch0116 ProofBatch0099 ProofBatch0008 ProofBatch0033 ProofBatch0096 ProofBatch0101 ProofBatch0107 ProofBatch0108 ProofBatch0102 ProofBatch0124 ProofBatch0149 ProofBatch0103 ProofBatch0097 ProofBatch0104 ProofBatch0030 ProofBatch0031 ProofBatch0128 ProofBatch0079 ProofBatch0145 ProofBatch0157 ProofBatch0109.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Lia Relations ZArith List.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
Module QdZT.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QawD QawF Qaw9 QWo QU3 QfJ Qbh QaEo QbQ Qaw8 Qn0 Qag QfS Qfh Qac.
Import Parameters SourceSemantics.
Import QaP QbHh QawI QeJ Qn1 QfG QbHj QwG Qkx Qjz Qao Q7g QtK QbB Qkr.
Import asm.
Import panLang.
Import Qa4 QVw QbHi QqJ Qap Qgh Qfp QaB.
Import extra.
Import QGM QbI4 Qjn Qdy Qbf Qbg Q6O QzP Qbe Qar.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QawD QawF Qaw9 QWo QU3 QfJ Qbh QaEo QbQ Qaw8 Qn0 Qag QfS Qfh Qac.
Import Parameters SourceSemantics.
Import QaP QbHh QawI QeJ Qn1 QfG QeW QcC QqE Qgh Qfp Qly Qay Qjn.
Import list.
Import extra.
Local Opaque evaluate Yh.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd Q9h QqG Qjx QaF QRm QdS QaBN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdj QJ QT QN QQ QY QtK QbY QaF Qga QCM.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QyM Qbi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdj Qno QcP QbC Qcl QaEz Qaf Qao QaT Qax Qfe QaK Qam QCb QaF3 Qah Qac Qaa QQ.
Local Opaque evaluate Yh guestAst.
Import QbQ Qaq Qip QaS QaX QdJz QbI8 QbNw Q6f QbPk QbY Qap Qmi QdZ7 QdZJ QdZK.
Local Opaque evaluate Yh guestAst.
Import QaT Qcl Qbz QG Qbi QdZS.
 
Definition YlJD:=[seq_second;declaration_tail;declaration_tail;seq_first;conditional_yes;seq_first].
Definition YlJE:prog 64:=Call(Some(None,None))(strlit "set_delegation")[].
Example delegation_call_checked:unique_route YlJD Yd3c YaY YlJE/\
YeY Yd3c QG.entry_call=[YlJE].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlJF {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start Yct en ->exists depth,reached QG.entry_call start YaY depth/\reached YaY depth Yct en.
Proof.
intros C At;destruct delegation_body_origin as(Decl&Parents);destruct delegation_call_checked as(Way&Only).
destruct(Yf2 YfBr(fun _=>false)Yg1S Decl Parents
QG.entry_call start en Yct C eq_refl eq_refl At eq_refl)as(site&caller&Prior&Edge& [No|(f&args&ls&rt&Tag&Here&Call&Eq)]);[discriminate No|].
assert(Inv:Yd3c site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Tag).
pose proof(Yc4 _ _ _ _ _ C Prior Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct(YeG _ _ _ _ start caller Way C Prior)as(depth&Rd&Steps).
exists depth;split;[exact Rd|].
exact(reached_child _ _ _ _ _ _(YdJ _ _ _ _ _ Steps)Edge).
Qed.
Theorem YlJG input ctxt s0 k lower u w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YlIh start(lower+1) ->YlIi start(lower+1) ->reached QG.entry_call start YkeB u ->lower<=clock u ->eval u Yke9=Some(ValWord w) ->w2n w<=YlII.
Proof.
intros D start U P Invoked Created At Time Rd.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YeG _ _ _ _ start u count_route_checked(proj1 M)At)as(en&Ren&Route).
pose proof(QaM.YaE _ _ _ _(YdJ _ _ _ _ _ Route))as T1.
destruct(YlJF start en(proj1 M)Ren)as(depth&Rdepth&Tail).
pose proof(QaM.YaE _ _ _ _ Tail)as T2.
destruct(YlIk input ctxt s0 k depth lower D U P Invoked Created Rdepth ltac:(lia))as(ev&msg&te&Active&Frame&Cm&Cases).
pose proof(path_mapped _ _ _ _ M Rdepth)as Md.
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 Md);apply(Qbl.Ycg depth ev _ Md Frame);[lia|reflexivity|lia|reflexivity]).
destruct Cases as[(_&_&Ct&Zero)|((Sized&Gap&Ct& (h&Hp&Room&Low) &n&Cn&Size) &Ready)].
- exfalso;destruct(YfBt depth en ev msg Md Active Cells Cm Tail)as(te' &c&T' &C' &Ne).
rewrite Ct in T';injection T' as<-;rewrite Zero in C';injection C' as<-;exact(Ne eq_refl).
- pose proof(Yg1T depth en(proj1 Md)Tail)as Same.
pose proof(f_equal fst Same:memory en=memory depth)as Me;pose proof(f_equal snd Same:globals en=globals depth)as Ge.
assert(R2:heap_ready en).
{ destruct Ready as(h0&H0&Rest);exists h0;split;[unfold Yo in*;rewrite Ge;exact H0|exact Rest]. }
rewrite(count_at_site en u ev msg te n h(path_mapped _ _ _ _ M Ren)ltac:(rewrite Ge;exact Active)ltac:(unfold Yj in*;rewrite Me;exact Cm)ltac:(unfold Yj in*;rewrite Me;exact Ct)ltac:(unfold Yj in*;rewrite Me;exact Cn)R2
ltac:(unfold Yo in*;rewrite Ge;exact Hp)ltac:(lia)ltac:(change(w2n Qan.YG)with 2701132496 in Low;lia)Route w Rd);exact Size.
Qed.
End QdZT.
Module QdZU.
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
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcvM QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QcvJ Qd6x QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QyI QdDP QdF Qh6 QdDQ QAq QRI QLK.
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
Import Q81 QTK Q62 QND Qc2y Q4F QlA Qcdv Qzw QUW Qcdz Qcdy QeT QXW QAV Q7C Qcu8 QUN Q6u.
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw Qam QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QbW QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QtT QaO Qbj QdIo QdIp QdJS Q4P QaT Qcl Qqx QdJT.
Open Scope N_scope.
Import Q6p QdZ9 QdZB QdZC QdZE QdZI QdZD QdJz QdZ7 QdZJ QdZK QdZL QdZR QdZT.
 
Definition YlJH(start:state 64 HostMemory.HostMemory):=forall s w,reached QG.entry_call start YkeB s ->eval s Yke9=Some(ValWord w) ->w2n w<=YlII.
Theorem YlJI:covered_starts(fun _ _ s0 k=>YlJH(set_clock k s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(YgD start M B(YgE _(proj1 M)Sites))as(U0&P0).
destruct(Ycp _ _ _ U0 P0)as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(Ycp _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k+2);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(Yy1 input ctxt s0(k+2) (0+1+1)D U1 P1 Seeds1)as Systems1.
intros s w Rs Rd.
refine(YlJG input ctxt s0(k+2) (0+1) (Yf0 2 s)w D U1 P1 _ _(YlO 2 _ _ _ _ Rs)_ Rd).
- exact(YlJ4 input ctxt s0(k+2) (0+1)D U1 P1 Rest).
- intros x msg Rx Tx Nx;exact(YlIl input ctxt s0(k+2) (0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx).
- change(0+1<=clock s+2);lia.
Qed.
End QdZU.
Module QdZV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Import SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import QaO QRN QZ QV0 QbR Qat QaE.
Import string.
Import mlstring.
Import Ast.
Import QV0 QbR Qat QaE Q5N QT Qsw.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q1F Qdj QQ Qat QaE QcB QbM QcL QbR FrameIterationWork Qmf Qaa QJ Qbp QeP QaB Qc5 Qa4 Qam Qbf QcS.
Import Qa5k Qa5l QdJz QaN QcX QU Qtb Qh0 Qg5 QRN QdP Qsw Qx8 QdK0 Qgt QjJ QGI QnX Qlq Qwl QwK QdJl Qva QrK Qwp QWm QpX Qq4 Qek Qel Qke.
Import list.
Import finite_map.
Import SourceSemantics.
Import QJN QpJ Qfg QeO QFS.
Open Scope N_scope.
Import QdP Q18 QVp QdV1 QdV2.
Local Opaque evaluate source_work.
Import QdV3.
 
Section Split.
Context {F:Type}.
Variables C hi:N.
Variable slot:mlstring.
Variable root:prog 64.
Variable start:state 64 F.
Lemma bank_recover key args rest a y:let f:=strlit "recover_authority" in let test:=Cmp NotEqual(Var Local key)(panLang.Const(n2w 0))in let q:=If test rest panLang.Skip in
key<>slot ->Yb2 root start Ykx a ->Yb3 C root start rest y ->bank C hi slot root start(DecCall key One f args q) (YI(DecCall key One f args q)+(a+(y+hi-C*24)+(YI q+1))).
Proof.
intros f test q Ne P Q s Re M H Zs r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(body=Ykx)as ->.
{ unfold lookup_code in L;rewrite(proj1 M)in L;change(FLOOKUP Yh f)with(FLOOKUP Yh(strlit "recover_authority"))in L;rewrite recovery_entry in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(entry:=set_locals ls(dec_clock s))in*.
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key One f args q s Ykx ls rt En))as Rb.
pose proof(Yyu C root start Ykx a recovery_floor P entry Rb M H)as Bd.
destruct(evaluate(Ykx,entry))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI Ykx entry)as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);pose proof(P entry o z j Rb M B Good J)as Flat;change(room entry)with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|split;[try discriminate;intros _;exact(Y eq_refl)|discriminate]]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|split;discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
match type of W with context[source_work _ q ?e0] =>set(next:=e0)in*end.
assert(Zn:Ya next slot(n2w 0))by exact(YlB7 slot(set_locals(locals s)z)key v Ne Zs).
assert(Kn:FLOOKUP(locals next)key=Some v)by(unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity]).
destruct v as[[w]|fs|nm fs];cbn[shape_of]in S1;try discriminate S1.
assert(Reach:reached root start q next)by exact(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)).
destruct(YaL YI q next)as[h Hw];rewrite Hw in W.
destruct(evaluate(q,next))as[o2 y0]eqn:Qe;injection E as<- <-;injection W as<-.
pose proof(evaluate_eqn q next)as Q1;rewrite Qe in Q1;unfold q in Q1;cbn[evaluate_body]in Q1.
assert(T0:eval next test=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1))).
{ unfold test;cbn[eval];rewrite Kn;cbn;destruct(bool_decide(w=n2w 0))eqn:Bw;[apply bool_decide_spec in Bw;subst w|];cbn;rewrite ?Bw;reflexivity. }
rewrite T0 in Q1.
unfold q in Hw;rewrite Ya7 in Hw;cbn[work_layer]in Hw;rewrite T0 in Hw;rewrite<-?Ya7 in Hw.
destruct(bool_decide(w=n2w 0))eqn:Bw.
- cbn in Q1,Hw;rewrite evaluate_eqn in Q1;cbn[evaluate_body]in Q1;injection Q1 as -> ->.
injection Hw as<-.
split;[lazymatch goal with|-_+owed C _ ?w<=_=>change(owed C None w)with(C*room z)end;change(YI q)with 4;lia|split;[intros _;exact(Y eq_refl)|intros _;left]].
exact(YlB8 slot next key _ Ne Zn).
- assert(N1:bool_decide((n2w 1:word 64)=n2w 0)=false)by(vm_compute;reflexivity).
cbv beta iota in Q1,Hw,T0;try match type of Q1 with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Q1;cbn[negb]in Q1 end;try match type of Hw with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Hw;cbn[negb]in Hw end.
assert(Edge:reached root start rest next).
{ pose proof(branch_run test rest panLang.Skip next(n2w 1)T0)as Br;match type of Br with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Br;cbn[negb]in Br end;exact(reached_child _ _ _ _ _ _ Reach Br). }
destruct(YaL YI rest next)as[j2 J2];rewrite J2 in Hw;assert(Hh:h=4+j2)by(change(Some(4+j2)=Some h)in Hw;clear -Hw;congruence);clear Hw;subst h.
destruct(Q next Edge Mz(Y eq_refl)o2 y0 j2(eq_sym Q1)good J2)as(X2&Y2).
assert(W0:ValWord w<>ValWord(n2w 0))by(intro Bad;injection Bad as Bad;pose proof(proj2(bool_decide_spec(w=n2w 0))Bad)as Bt;congruence).
pose proof(YlB5 entry z(ValWord w)M H B W0)as Took;change(room entry)with(room s)in Took.
assert(Mul:C*room z+C*24<=C*room s)by(rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact Took).
change(room next)with(room z)in X2.
split;[lazymatch goal with|-_+owed C _ ?w0<=_=>change(owed C o2 w0)with(owed C o2 y0)end;try(change(YI q)with 4);lia|split;[exact Y2|intros ->;right]].
cbn[owed resumes]in X2;lazymatch goal with|-_+C*room ?w0<=_=>change(room w0)with(room y0)end;try(change(YI q)with 4);lia.
Qed.
End Split.
Local Abbreviation slot:=(strlit "authority").
Section Alternate.
Variable quote:prog 64 ->option N.
Definition cheap_item C m:option N:=match YaW m(strlit "u256_is_zero"),YaW m(strlit "u256_fits_word"),YaW m(strlit "recover_authority")with Some z,Some w,Some v=>match YlBH C m check_one,YlBH C m YlBE,quote recovered,quote closing,YlBH C m advance with Some a,Some b,Some y,Some hi,Some s=>Some(60+z+w+v+a+b+s+(y+hi-C*24)) |_,_,_,_,_=>None end|_,_,_=>None end.
Definition low_rate C m:option N:=match cheap_item C m with None=>None|Some n=>paid_quote C(YE8 m) (YaW m) (Ykis C m) (loop_mark(YI YOs+(YI YOs+n)*Yjt 120))60 Y2O end.
Local Opaque YsM sharp_rows YgN Yh paid_quote.
Example flat_floors:floor_ok(Yi guestFn_u256_is_zero)=true/\floor_ok(Yi guestFn_u256_fits_word)=true.
Proof. split;vm_compute;reflexivity. Qed.
Example flat_decls:option_map(fun d=>fst(snd d))(FLOOKUP Yh(strlit "u256_is_zero"))=Some(Yi guestFn_u256_is_zero) /\
option_map(fun d=>fst(snd d))(FLOOKUP Yh(strlit "u256_fits_word"))=Some(Yi guestFn_u256_fits_word).
Proof. split;vm_compute;reflexivity. Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:Yos.
Hypothesis Env:YiD root start(YaW m).
Lemma part_ok p n:YlBH C m p=Some n ->Yb3 C root start p n.
Proof.
intro Q;unfold YlBH in Q.
assert(N0:forall q j,List.In(q,j) (marked_regions no_mark p) ->Yb3 C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(YE8 m) (YaW m) (Ykis C m)no_mark root start(Ykiu root start m Env)Env(Ykiy root start C m Env)60%nat p n N0 Q).
Qed.
Lemma flat_callee f body n:option_map(fun d=>fst(snd d))(FLOOKUP Yh f)=Some body ->floor_ok body=true ->YaW m f=Some n ->forall ps b rt,FLOOKUP Yh f=Some(ps,(b,rt)) ->Yb3 C root start b n.
Proof.
intros D Fl Q ps b rt L;pose proof L as L0;rewrite L in D;injection D as ->;exact(Yyu C root start body n Fl(Env f ps body rt n L0 Q)).
Qed.
Hypothesis Pay:forall p n,quote p=Some n ->Yb3 C root start p n.
Lemma cheap_item_ok n:cheap_item C m=Some n ->Yb3 C root start YEl n.
Proof.
unfold cheap_item;intro Q.
repeat match type of Q with match ?o with Some _=>_|None=>_ end=_=>let E:=fresh "E" in destruct o eqn:E;[|discriminate Q]end.
destruct Ybkb as(S1&S2&S3&S4&S5);destruct item_strides as(T1&T2&T3).
set(hi:=n6)in*.
assert(Tail:YlB6 C slot root start closing(1+(YI(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)+(1+0)+n7))).
{ rewrite S5;refine(zero_seq C slot root start _ _ _ _ _ _ _);[rewrite S5 in T3;exact T3|exact(zero_guard C slot root start commits 0)|exact(YlBA C slot root start _ _(part_ok _ _ E6))]. }
pose proof(bank_recover C hi slot root start(strlit "rec")ej recovered n2 n5 ltac:(discriminate)
(Env _ _ _ _ _ recovery_entry E1)(Pay _ _ E4))as Rec.
pose proof(YlBC C hi slot root start eh _ _ _ _ Rec(YlB9 C hi slot root start))as Rec2.
pose proof(YlBC C hi slot root start eg _ _ _ _ Rec2(YlB9 C hi slot root start))as Rec3.
rewrite<-S4 in Rec3.
pose proof(YlBD C hi slot root start _ _ _ _ Rec3 Tail(Pay _ _ E5))as Q3.
pose proof(zero_seq C slot root start _ _ _ _ T2(YlBA C slot root start _ _(part_ok _ _ E3))Q3)as Q2.
pose proof(zero_seq C slot root start _ _ _ _ T1(YlBA C slot root start _ _(part_ok _ _ E2))Q2)as Q1.
rewrite<-S3 in Q1.
pose proof(zero_dec C slot root start(strlit "cid_ok")One ei _ _ ltac:(discriminate)Q1)as Q0.
pose proof(zero_bind C slot root start(strlit "cfit")One(strlit "u256_fits_word")ee _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj2 flat_decls)(proj2 flat_floors)E0)Q0)as P3.
pose proof(zero_bind C slot root start(strlit "cz")One(strlit "u256_is_zero")ed _ _ _ ltac:(discriminate)(flat_callee _ _ _(proj1 flat_decls)(proj1 flat_floors)E)P3)as P2.
pose proof(zero_dec C slot root start(strlit "cid")eb ec _ _ ltac:(discriminate)P2)as P1.
pose proof(YlBB C slot root start One _ _ _ eq_refl P1)as P0;cbv zeta in P0;rewrite<-S2 in P0.
pose proof(paid_dec C root start(strlit "auth")One ea _ _ P0)as Pa;rewrite<-S1 in Pa.
refine(Y1W C root start _ _ _ Pa _).
match type of Q with Some ?x=Some _=>assert(Qn:x=n)by(clear -Q;congruence)end;rewrite<-Qn;clear.
repeat match goal with|-context[YI ?p]=>let v:=eval vm_compute in(YI p)in change(YI p)with v end.
lia.
Qed.
End Low.
End Alternate.
Import QdZ8.
Section Quote.
Variable quote:prog 64 ->option N.
Definition capped_rate C m cap:option N:=match cheap_item quote C m with None=>None|Some n=>paid_quote C(YE8 m)(YaW m)(Ykis C m)(cap_mark(YlIO n cap))60 Y2O end.
Local Opaque Y2O.
Theorem capped_rate_ok {F} root(start:state 64 F)C m cap n:YiD root start(YaW m) ->
(forall p k,quote p=Some k ->Yb3 C root start p k) ->
(forall s w,reached root start YkeB s ->eval s Yke9=Some(ValWord w) ->w2n w<=cap) ->capped_rate C m cap=Some n ->Yb3 C root start(Yi guestFn_set_delegation)n.
Proof.
intros Env Parts Cap Q;unfold capped_rate in Q;destruct(cheap_item quote C m)as[k|]eqn:I;[|discriminate Q].
pose proof(cheap_item_ok quote root start C m Env Parts k I)as Item.
assert(N1:forall q j,List.In(q,j)(marked_regions(cap_mark(YlIO k cap))Y2O) ->Yb3 C root start q j).
{ intros q j In;rewrite cap_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(YlIP C root start k cap Item Cap). }
exact(paid_quote_ok C(YE8 m)(YaW m)(Ykis C m)(cap_mark(YlIO k cap))root start(Ykiu root start m Env)Env(Ykiy root start C m Env)60%nat Y2O n N1 Q).
Qed.
End Quote.
End QdZV.
Module QdZW.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QFe.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QSU QyP QTU.
Local Opaque grow Yk9 Yc7 known Yii.
Import Q1E QdV3 QdYJ.
Import ListNotations.
Import QeO QpJ QAN QdUZ QwZ QdZ0 QdV4 QdYK QdYz QJN QpX QdZ1 QbR QdZ2 QdZ7 QdZ8 QdZU QdZV.
 
Local Opaque capped_rate.
Definition capped_flat:N:=Eval vm_compute in match capped_rate auth_walk auth_byte YlI8 YlII with Some n=>n|None=>0 end.
Print capped_flat.
Lemma capped_checked:YfY(capped_rate auth_walk auth_byte YlI8 YlII)capped_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem capped_delegation:Ykkp ->covered_starts(fun _ _ s0 k=>Yb3 auth_byte QG.entry_call(set_clock k s0) (Yi guestFn_set_delegation)capped_flat).
Proof.
pose proof capped_checked as Q;intro O;refine(YbT _ _ _(Yav _ _ YlJI(Yav _ _ O YlAl)));intros input ctxt s0 k(Count&G&Clear)s At.
assert(Gm:List.Forall(YbU(Yi guestFn_set_delegation)s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(YbU(Yi guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(YgH _ _ "calculate_blob_gas_price" _ _ _(Ye1 _ _ _ _(QdXw.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Env:YiD(Yi guestFn_set_delegation)s(YaW YlI8)).
{ refine(QpX.put_given _ _ _(strlit "recover_authority",YlFj) (YkeQ _ _ _(YOl(Yi guestFn_set_delegation)s Ypw Gm))_).
refine(YgH _ _ "recover_authority" _ _ _(Ye1 _ _ _ _(YlI7 _)));vm_compute;reflexivity. }
assert(Rb:List.Forall(YdS lean_rate(Yi guestFn_set_delegation)s)base_rates).
{ unfold base_rates;apply Ysc;[exact(Ylv _ _ _ Ge)|apply YmH|].
constructor.
- intros ps body sh D sx vs Re M H _ _ _.
assert(E:body=Yi guestFn_htab_set)by exact(f_equal body_of(eq_trans(eq_sym D)QdVy.set_declared)). subst body.
exact(Yyu lean_rate _ _(Yi guestFn_htab_set)_ ltac:(vm_compute;reflexivity)(Ye1 _ _ _ _(QdVx.YlCl _))sx Re M H).
- constructor;[|constructor;[exact(QdYX.YlGG _ _ Ge)|constructor]].
intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yh(strlit "get_code"))=Yi guestFn_get_code)by(vm_compute;reflexivity).
assert(E:body=Yi guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Yyu lean_rate _ _(Yi guestFn_get_code)_ ltac:(vm_compute;reflexivity)(Ye1 _ _ _ _ QdYx.YlHt)sx Re M H). }
assert(Bw:forall p n,base_walk p=Some n ->Yb3 lean_rate(Yi guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold base_walk in W;exact(Qn2.walk_ok lean_rate _ YgN _ _ _(Ylv _ _ _ Ge) (YmH _ _)Rb 200%nat p[]n z W Re M H(QjJ.knows_none _ z)). }
assert(Rs:List.Forall(YdS lean_rate(Yi guestFn_set_delegation)s)auth_rates).
{ constructor;[|constructor;[|exact Rb]];intros ps body sh D sx vs Re M H _ _ _;cbn[fst snd]in*.
- assert(E:body=Yi guestFn_set_code)by exact(eq_trans(f_equal body_of(eq_sym D))code_code);subst body.
exact(QdYy.YlHz lean_rate _ _ _ _(fun ps0 b0 rt0 D0=>Env _ _ _ _ _ D0 alloc_checked)(Bw _ _ tail_checked)sx Re M H).
- assert(E:body=Yi guestFn_increment_nonce)by exact(eq_trans(f_equal body_of(eq_sym D))nonce_code);subst body.
refine(QdYy.YlI0 lean_rate _ _ account_price _ _ _(QVp.Ykiu _ _ _ Env _ _ copy_checked)(Bw _ _ nonce_checked)sx Re M H).
intros ps0 b0 rt0 D0;assert(E0:b0=Yi guestFn_get_account)by exact(eq_trans(f_equal body_of(eq_sym D0))account_code);subst b0;exact(Bw _ _ account_checked). }
refine(capped_rate_ok auth_walk(Yi guestFn_set_delegation)s auth_byte YlI8 YlII _ _ _ _(Ygv _ _ Q)s(reached_root _ _)).
- exact Env.
- intros p n W z Re M H;unfold auth_walk in W;exact(Qn2.walk_ok lean_rate _ YgN _ _ _(Ylv _ _ _ Ge) (YmH _ _)Rs 200%nat p[]n z W Re M H(QjJ.knows_none _ z)).
- intros z w Rz Rd;exact(Count z w(Yn _ _ _ _ _ _ At Rz)Rd).
Qed.
End QdZW.
Module QdZX.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP.
Lemma YlJJ {F} outside mark p(sys s t:state 64 F):forallb(YaG mark outside)(functions guestAst)=true ->forallb(YaG(fun q=>negb(separated mark outside q))(outside_names YCB))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark outside q))(outside_names YCB)(Yi guestFn_process_transaction)=true ->mark p=true ->code sys=Yh ->reached(Yi guestFn_process_transaction)sys p s ->reached(Yi guestFn_process_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yi guestFn_process_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaU(fun q=>negb(separated mark outside q)) (outside_names YCB)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdbA mark outside Closed root sys p s(YTU mark outside Closed root sys p s C Safe A Live)Hit C p t(YTU mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Import QZ1 Qam QaK.
End QdZX.
Module QdZY.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QVO QcP Qbr Qam QaK QdZX.
Definition YlJK(p:prog 64):=match p with|Seq panLang.Skip(DecCall k One f _(Seq _(Dec j One _ _)))=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(j=strlit "frame")
|_=>false end.
Definition outside_process:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YCB).
Definition YlJL:=outside_names(map strlit["process_message_call";"process_unchecked_system_transaction"]++YCB).
Example wrapper_tables:forallb(YaG YlJK YlJL)(functions guestAst)=true/\
forallb(YaG(fun q=>negb(separated YlJK YlJL q))(outside_names YCB))(functions guestAst)=true/\
excludes_site(fun q=>negb(separated YlJK YlJL q))(outside_names YCB)Yai=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlJM {F}(sys s t:state 64 F):code sys=Yh ->reached Yai sys Ybf s ->reached Yai sys Ybf t ->s=t.
Proof. destruct wrapper_tables as(A&B&C);exact(YlJJ YlJL YlJK Ybf sys s t A B C eq_refl). Qed.
End QdZY.
Module QdZZ.
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 Qmh QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI.
Open Scope N_scope.
Import ListNotations.
Import QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX.
Local Opaque evaluate Yh guestAst.
Import QWu QdZY.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yai sys).
Hypothesis Sources:Y9O start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcP u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YNj start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")ptr ->YXr s ptr.
Proof. intros T R N;exact(proj1(Yj0k start s ptr lower Map Sources(fun z=>Warm z ptr)T(YOk _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yai sys Yho wrapper)
(NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=Ybj s msg 40=Ybj wrapper base 40.
Lemma route_low s ptr:lower<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlJM _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")msg ->YXr s msg/\low s msg) ->reached Yai sys(Yrb(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_no])Yho entry(Yrb(strlit "process_message"))last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YVo entry u p C Prefix)as(Slot& ->);apply YbS9 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpF entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7v entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybj,Yj in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last ->
(forall s m,clock last<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")m ->YXr s m) ->reached Yai sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yai sys Yho en/\Ya en(strlit "msg")msg/\Yj last msg 40=Yj en msg 40.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YOk _ _ Top _ _ At0)as At.
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho en creation_call last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVo en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdG u)by(exact(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Prefix))).
rewrite(proj2 Yq1)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Yq1)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YP _ _(proj1 Map)_ _ Inside)|rewrite(YbD _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YJw c)in Bind.
change(child_run YJw c creation_call z)in Guard.
destruct(Yma _ _ _ _ _ _ _ _ b c YbVw(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJw in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCL Ys6 panLang.Skip,_)=(None,_) |- _=>apply YbVv in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:YpF en msg)by(exists hp,fp,sp;auto).
pose proof(Yd7v en b _ msg(YP _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yj;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yai sys Ye5 s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yai sys creation_body en/\Ya en(strlit "msg")msg/\Yj s msg 40=Yj en msg 40.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YOk _ _ Top _ _ R0)as R.
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ R)|rewrite(YbD _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Ymc _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtK _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj17 _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yj;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yai sys Ycj s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Ykyz start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Ykyz start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yj en msg 40=Yj v msg 40)by(unfold Yj;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybj in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybj,Yj in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdZZ.
Module QdZa.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT Qau Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import words.
Import Qto QwF QY QbR Qat QbM QJ Qa1 QfN Qyi QiD Qfe QBO QP1 QbV Q5Y Qct QRE QcT Qsz Qxs QoP Qju Qa8 QFX Qba.
Import QaK QaE QcS Qpn QQ FrameIterationWork QV4.
Import QdKs Qfg QeO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Import Q0p.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->YeP s n ->P s p ->has_heap s ->evaluate(YU,dec_clock s)=(None,u) ->YlV u ->source_work YI YU(dec_clock s)=Some k ->exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/p'+98<=p \/(p'+32<=p/\k+rate*room u<=dear*32+rate*room s)).
Hypothesis Steps:YYR root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Yb3 rate root start YU terminal.
Hypothesis Done:forall s t,reached root start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff rate s YU(dear*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
 
Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->YeP s n ->P s p ->has_heap s ->evaluate(YU,dec_clock s)=(None,u) ->~YlV u ->rebate u<= (4+cheap)*(n-1)+dear*p.
Theorem refund_loop:forall n p s r t k,YeP s n ->P s p ->has_heap s ->reached root start Yb7 s ->mapped s ->YlV s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yb7 s=Some k ->k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(YaxU s n Pot)as Positive.
assert(Idle:forall x h,~YlV x ->has_heap x ->evaluate(Yb7,x)=(r,t) ->source_work YI Yb7 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkjN x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YU,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI YU(dec_clock s))as[j J].
assert(Inside:reached root start YU(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ya7,J in W;change(YI(While Yap YU))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9W _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YQ _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YlV u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Active Rest NT H)as(Sum&Ha);split;[|exact Ha].
apply(ledger_step n m(dear*(p')) (dear*(p))j(rate*room s) (rate*room u) (owed rate r t+(match r with None=>rebate t|_=>0 end))h terminal Less);[|exact Sum].
destruct Pay as[(Le&K)|[Le|(Le&K)]].
+assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=dear*98+rate*room s)in Charged;lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[|exact Ha].
pose proof(Final s u n p Site M On C Pot Second Heap B Off)as Cap.
replace n with((n-1)+1)at 1 by lia;rewrite N.mul_add_distr_l,N.mul_1_r.
destruct(idle_loop_end u r t Off Rest)as[(-> & ->)| ->];lia. }
destruct(YaL YI Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yk8]in W;try solve[apply YkjK in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9W _ _ _ B)];change(While Yap YU)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k;apply Go;auto.
Qed.
End Ledger.
End QdZa.
Module QdZb.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT Qau Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import words.
Import Qto QwF QY QbR Qat QbM QJ Qa1 QfN Qyi QiD Qfe QBO QP1 QbV Q5Y Qct QRE QcT Qsz Qxs QoP Qju Qa8 QFX Qba.
Import QaK QaE QcS Qpn QQ FrameIterationWork QV4.
Import QdKs Qfg QeO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Import Q0p QdZa QdY1.
 
Definition liquid {F}(s:state 64 F)ev:=Ybj s ev 64+Ybj s ev 192.
Lemma YlJN {F}(s:state 64 F)n p ev:YeP s n ->Y02 s p ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->liquid s ev+1<=n/\n<=p.
Proof.
intros P(m&l&b&G&_&_&_& ->)Live.
pose proof(YG9 _ _ _ P G)as<-.
split;[|lia].
destruct P as(e&rec&chain&H&R&Chain& ->).
rewrite Live in H;injection H as<-.
inversion Chain;subst;unfold liquid,Ygt;cbn[List.fold_right];unfold YG0;cbn[fst snd];lia.
Qed.
Lemma YlJO {F}(s:state 64 F)n p ev cheap dear left:YeP s n ->Y02 s p ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->left<=liquid s ev ->
(4+cheap+dear)*left<=(4+cheap)*(n-1)+dear*p.
Proof.
intros P Q H L;destruct(YlJN _ _ _ _ P Q H).
rewrite N.mul_add_distr_r;apply N.add_le_mono;apply N.mul_le_mono_l;lia.
Qed.
Section Spend.
Context {F:Type} (root:prog 64)(start:state 64 F)(cheap dear terminal rate:N).
Hypothesis Steps:YYR root start.
Hypothesis Rounds:QdZa.ledger_rounds root start Y02 cheap dear rate.
Hypothesis Dear:Yb3 rate root start YU terminal.
Hypothesis Done:forall s t,reached root start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff rate s YU(dear*98).
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->evaluate(YU,dec_clock s)=(None,u) ->~YlV u ->left u<=liquid s ev.
Theorem YlJP s t k n p gas:YeP s n ->Y02 s p ->n<=gas+2 ->p<=gas+130 ->has_heap s ->reached root start Yb7 s ->mapped s ->YlV s ->evaluate(Yb7,s)=(None,t) ->source_work YI Yb7 s=Some k ->k+rate*room t<=4+(4+cheap)*2+terminal+dear*130+(4+cheap+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Done Close left.
intros Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yb7 x ->mapped x ->YlV x ->clock x<>0 ->YeP x m ->Y02 x q ->has_heap x ->evaluate(YU,dec_clock x)=(None,y) ->~YlV y ->
(4+cheap+dear)*left y<=(4+cheap)*(m-1)+dear*q).
{ intros x y m q R Map Run Time G Bank Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
exact(YlJO x m q ev cheap dear(left y)G Bank Global(Close x y ev R Map Run Time Global Mem Step Stop)). }
destruct(refund_loop root start Y02 cheap dear terminal rate Steps Rounds Dear Done(fun y=>(4+cheap+dear)*left y)Final n p s None t k Pot Q Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _(4+cheap)A)as L;pose proof(N.mul_le_mono_l _ _ dear B)as U.
pose proof(N.mul_le_mono_l gas(gas-left t+left t) (4+cheap+dear)ltac:(lia))as V.
rewrite N.mul_add_distr_l in L,U,V;rewrite N.mul_add_distr_r in V at 1;lia.
Qed.
End Spend.
End QdZb.
Module QdZc.
Import QciE QcUz Qxr QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciD.
Import Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(YfX,Ya0(dec_clock x))=(None,a) ->evaluate(QdY.epilogue_call,a)=(None,ep) ->evaluate(YfN,ep)=(None,b) ->eval(YcQ(dec_clock x)b(strlit "done"))Yap=eval x Yap.
Proof.
intros Sel Epi Arm.
pose proof(YeJ(strlit "go") (YfX,Ya0(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "go") (QdY.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeJ(strlit "go") (YfN,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcQ(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcQ;cbn[set_locals locals];rewrite YcLT;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(YgA(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import QiD Qa8 QdZb.
End QdZc.
Module QdZd.
Import QciE QcUz Qxr QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciD.
Import Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde QdZc QY Qc5.
Import lemmas.
Import QiD Qa8 QdZb.
 
End QdZd.
Module QdZe.
Import QkI QZ Qad QcM.
Import pan_commonProps.
Import QaM.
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
Import Qi8 QoU Q9w Qd4z QW9 Qj6 Qd51 QOf Qyy Qd53 Qd52 Qd54 QxE Qai QdF Qh6 QJ QHN Qk6 QcUm Qw8 Qnv Qdt QN QG Qfy QpV QlA.
Open Scope N_scope.
Import ListNotations.
Import QuC Qcb Qxi.
Local Opaque evaluate Yh guestAst.
Import QkI QaF QlL Qlp Qd3h QaK Qbx Qba Qa1 QcM.
Import QdBg Qd3o QoN Qxc QkA Qwj QoR Qac QQ Qaj Qab FrameIterationWork Qcg Qaa QaM QbG.
Import Parameters.
Import QZ QdBl QdZd Qap QY QiD Qa8.
End QdZe.
Module QdZf.
Import QkI QZ Qad QcM.
Import pan_commonProps.
Import QaM.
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
Import Qi8 QoU Q9w Qd4z QW9 Qj6 Qd51 QOf Qyy Qd53 Qd52 Qd54 QxE Qai QdF Qh6 QJ QHN Qk6 QcUm Qw8 Qnv Qdt QN QG Qfy QpV QlA.
Open Scope N_scope.
Import ListNotations.
Import QuC Qcb Qxi.
Local Opaque evaluate Yh guestAst.
Import QkI QaF QlL Qlp Qd3h QaK Qbx Qba Qa1 QcM.
Import QdBg Qd3o QoN Qxc QkA Qwj QoR Qac QQ Qaj Qab FrameIterationWork Qcg Qaa QaM QbG.
Import Parameters.
Import QZ QdBl QdZd Qap QY QiD Qa8.
Import Qav Qc8 Qch Qai Qek Qel Qe4 Qim QdZe QdZb.
End QdZf.
Module QdZg.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT Qau Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import words.
Import Qto QwF QY QbR Qat QbM QJ Qa1 QfN Qyi QiD Qfe QBO QP1 QbV Q5Y Qct QRE QcT Qsz Qxs QoP Qju Qa8 QFX Qba.
Import QaK QaE QcS Qpn QQ FrameIterationWork QV4.
Import QdKs Qfg QeO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Q0p Qa8.
 
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Definition paid_rounds:=forall s u n p k,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->YeP s n ->P s p ->has_heap s ->evaluate(YU,dec_clock s)=(None,u) ->YlV u ->source_work YI YU(dec_clock s)=Some k ->exists p' g,P u p' /\p'+g<=p/\k+rate*room u<=g+rate*room s.
Hypothesis Steps:YYR root start.
Hypothesis Rounds:paid_rounds.
Hypothesis Dear:Yb3 rate root start YU terminal.
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=b+e ->h+o<=4+4*m+x+a+e' ->4+(j+h)+o<=4+4*n+x+b+e.
Proof. intros;lia. Qed.
Theorem YlJQ:forall n p s r t k,YeP s n ->P s p ->has_heap s ->reached root start Yb7 s ->mapped s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yb7 s=Some k ->k+owed rate r t<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YaxU s n Pot)as Positive.
assert(Idle:forall x h,~YlV x ->has_heap x ->evaluate(Yb7,x)=(r,t) ->source_work YI Yb7 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkjN x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(YlV s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YU,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI YU(dec_clock s))as[j J].
assert(Inside:reached root start YU(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ya7,J in W;change(YI(While Yap YU))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)+owed rate r t<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9W _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YQ _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YlV u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Le&K).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
assert(Step:j+p'+rate*room u<=p+rate*room s ->4+(j+h)+owed rate r t<=4+4*n+terminal+p+rate*room s).
{ intro A;exact(ledger_step n m(p') (p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
apply Step;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaL YI Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yk8]in W;try solve[apply YkjK in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9W _ _ _ B)];change(While Yap YU)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k;apply Go;auto.
Qed.
Definition YlJR cap tokens:=5+(4+4*cap+terminal+tokens).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem YlJS cap tokens:
(forall s,reached root start(Yi guestFn_run_frames)s ->mapped s ->exists n p,YeP s n/\n<=cap/\P s p/\p<=tokens) ->Yb3 rate root start(Yi guestFn_run_frames)(YlJR cap tokens).
Proof using Steps Rounds Dear SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:4*n<=4*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:p<=tokens)by lia.
replace(YlJR cap tokens)with(2+(1+((4+4*cap+terminal+tokens)+2)))by(unfold YlJR;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yb7 _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yb7(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(YlJQ n p x q u i(YL6 s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap(reached_child _ _ _ _ _ _ Rx(seq_left_run Yb7 _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QdZg.
Module QdZh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Import QbHo QAS Qap Qh2 QvT.
Import QbHn QbHp QKY Qwd QB3 QdN QhC QbBg Qbe QB2 Qor Qah Qbn.
Import QJb Qj2 Qgq Qfa Qei QZ QFy.
Import extra.
Import panProps.
Import Qei Qbe Qwd QKY QB3 QbHb QbHm QbEk QbHc QbEl QbHn QbHq QJb QbBg QY QT Qag Qa2 Qj2 Qfa FirstDirectRows Qb9C Qvl QZ Qap Qh2 Qor QdE Qa6 QB2 Qfb Qg2 QdT QJ QdN QhC SiteTracker Qaz Qbv Qad.
Import Qbu Qds Qir Qao QN QfN QaU QDU QcJ Qf9 Qab QFy QdBY QU QcA Qs0 Qih QdU Qio Qaw Qam QQ QaF QOA.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qei Qbe Qwd QKY QB3 QbHb QbHm QbEk QbHc QbEl QbHn QbHq QJb QbBg QY QT Qag Qa2 Qj2 Qfa FirstDirectRows Qb9C Qvl QZ Qap QFy Qh2 QaU Qor QdE QQ Qa6 QB2 Qfb Qg2 QdT Qao QJ QdN QhC QN SiteTracker Qaz Qbv Qad.
Import list.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Import QbHo QAS Qap Qh2 QvT QbHn QbHp QKY Qwd QB3 QdN QhC QbBg Qbe QB2 Qor Qah Qbn QJb Qj2 Qgq Qfa Qei QZ QFy Qf9 QbHr QbHq QcL QOA QMa Qpn QaE QcS Qat QbM QcB QT2 QbUC QQI QUE.
Open Scope N_scope.
Import ListNotations.
Import QAi Qwp QdSQ QdIv Qqd.
Definition YlJT:=List.fold_left YkRc[strlit "is_warm_storage_key"] (YsM|+ (strlit "sk_make",1700)).
Lemma YlJU F:@Ydt F(YaW YlJT).
Proof.
refine(YkRg F _ _(Ymx _ _[(strlit "addr",One);(strlit "key",One)]_ One _ YMM _(QdSQ.key_budget F))).
vm_compute;reflexivity.
Qed.
Definition early_table(f:funname):=if bool_decide(f=strlit "get_storage") ||bool_decide(f=strlit "warm_storage_key")then None else YaW YlJT f.
 
Lemma early_table_sound F:@Ydt F early_table.
Proof. intros f args p sh n L;unfold early_table;destruct(_||_)%bool;[discriminate|exact(@YlJU F f args p sh n L)]. Qed.
Definition load_early:=Eval vm_compute in match before Yqe 100 early_table Ykj9[] (Yi guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Yqe 100 early_table Ykj9[] (Yi guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Yqe 100 early_table Ykj9[] (Yi guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before Yqe 100 early_table Ykj9[] (Yi guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.
Local Definition scratchStart:N:=2952790016.
 
Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart ->
(forall p u,reached(Yi fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->YhG h ev rec ->spendable h ev<100 ->before Yqe 100 early_table Ykj9[] (Yi fn)=Some n ->evaluate(Yi fn,h)=(r,t) ->r<>Some TimeOut ->source_work YI(Yi fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YFz)by(unfold YFz;cbn[List.In]in*;tauto).
assert(Sites:forall o site f args,Ykj9 f=true ->YN site f args ->Yhn(Yi fn)h(YJI h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold Ykj9 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjuI _ h ev rec M Fr Gap o site f args _ Here).
unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjuJ _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Ywr fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjuH h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKi(set_locals ls(dec_clock x))z rv kaddr C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YjuH h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(Ykj8 Yqe 100 early_table Ykj9(Yi fn)h ev(YJI h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yi fn) []h r t n k Quote(lr0 _ _)(fits_none h)
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(YjuE h ev rec o x y Eq).
- intros o x W;exact(YjuF h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.QhC.YdiH(Yi fn)h(YJI h ev rec o)(YjuE h ev rec o)(proj1 M)Ykj9(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
Print load_early.
Print store_early.
End QdZh.
Module QdZi.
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
Import ffi.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import list rich_list.
Import QeZ Qnk QkQ Qkb Qi8 Qfr QkF QxD QmP QHs QAo QiM QfP Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD QcW FrameIterationWork Qba QbZ Qxu Qak Qaj QaP QGd QBh QBl QaU QoT Qch Qa1 QQ Qec QS5 QNt QTh QV8 QQU QV9 QRM QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QSo Qlp QiC Qab QjN Qai QaE Qcr Qrv QJ QVs QeX QDg QN QjE QiR QG Qat Qa8 Qau.
Import Qe7.
Import Qk6 QR1 QTv QTg.
Import QmU Qi8 QlA QOf QAP QRD QxE QTM Qlp QMR.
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
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QSo QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qa8 Qf9 Qju QaK.
Import QbM Qat QaE Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9.
Import Qc8 Qch Qcb QUY QUX Qrv Qa1 QB3 QW8 QhC Qke QhT Qek Qel Qe4 Qim QCf QQI QV4 QUE QAi QEQ Qzo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QBi QdZh.
Definition storage_cheap:=Eval vm_compute in N.max(YOd 84+(4+load_early)) (YOd 85+(4+store_early)).
Lemma load_route_steps:YfU(n2w 84:word 64)dispatcher=Some(YOd 84,Some(Ykj(strlit "op_sload"))).
Proof. vm_compute;reflexivity. Qed.
Lemma store_route_steps:YfU(n2w 85:word 64)dispatcher=Some(YOd 85,Some(Ykj(strlit "op_sstore"))).
Proof. vm_compute;reflexivity. Qed.
Lemma load_steps_bound:YOd 84+(4+load_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma store_steps_bound:YOd 85+(4+store_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_round input ctxt s0 k(x y:S)i j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU x ->evaluate(YU,x)=(None,y) ->source_work YI YU x=Some i ->~YbP x y i ->List.In(w2n b) [84;85] ->eval x(Ya9(strlit "ev")0)=Some pc ->let en:=Ybk(Ya0 x)pc in
eval en Yaq=Some(ValWord(w2w b)) ->source_work YI dispatcher(YaZ en(w2w b))=Some j ->YL4 x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev&rec&Al&Fr&Gap&Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YkU _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YmY x y i(proj1 Mx)Run W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaoP x y i(proj1 Mx)Run W)as[Clean|(p&b' &z&j2&P1&F1&J2&Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as<-.
pose proof(Yi3 x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Yhze input ctxt s0 k en D Site)as(bs&kb&Bs&Key&Fit&Fits).
change(w2n Qad.Yz)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,YaZ en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv&E&_)|(exn&h&E&_)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r&Ran&Nt).
assert(One:forall v f body n,w2n b=v ->YfU(n2w v:word 64)dispatcher=Some(YOd v,Some(Ykj f)) ->FLOOKUP Yh f=Some([],(Yi body,One)) ->List.In body[guestFn_op_sload;guestFn_op_sstore] ->before Yqe 100 early_table Ykj9[] (Yi body)=Some n ->j<=YOd v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in*.
pose proof(YPT _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaZ en(n2w v))))in*.
assert(All:forall p u0,reached(Yi body)h p u0 ->FLOOKUP(globals u0)Qbv.sk_key=Some(ValWord(YE bs))).
{ intros p u0 Here;pose proof(Yn _ _ _ _ _ _ Body Here)as Path.
destruct(Ylm input ctxt s0 k en p u0 D Site Path)as(b1&B1&Sk).
rewrite(YBN en u0 _(proj1 Me)Path),Bs in B1;injection B1 as<-;exact Sk. }
pose proof(YkY _ _ _ Route(YaZ en(n2w v))eq_refl)as(_&Eq&Price).
rewrite Eq in Ran.
destruct(YaL YI(Ykj f)(YaZ en(n2w v)))as(l&L);rewrite L,J in Price.
assert(j=YOd v+l)by exact(Ykdr _ _ Price);subst j.
destruct(Ykdv f _ _ z r l(Me:mapped(YaZ en(n2w v)))Fn Ran Nt L)as(r' &u' &h' &E' &Nt' &H' &Le).
pose proof(poor_handler body h u' ev rec kb(YE bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All(Ys2 x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _(One 84 _ _ _(eq_sym H)load_route_steps _(or_introl eq_refl)load_early_checked)load_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 85 _ _ _(eq_sym H)store_route_steps _(or_intror(or_introl eq_refl))store_early_checked)store_steps_bound).
vm_compute;reflexivity.
Qed.
Definition storage_rounds root(start:S):=forall s t credit j b i,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->YeP s credit ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->source_work YI YU(dec_clock s)=Some j ->List.In(w2n b) [84;85] ->~YbP(dec_clock s)t j ->Yzk(dec_clock s)t b i ->j<=139+i ->j<=139+storage_cheap \/exists m,YeP t m/\m+100<=credit.
Theorem storage_from_raised input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwJ(set_clock(k+3)s0)1 ->storage_rounds QG.entry_call start.
Proof.
intros D start Prem s t credit j b i At M Act Tick Pot Run Act' W In NC(pc&Pc&Fetch&I)Le.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtK 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMO;[exact Run|discriminate]).
assert(On:Yam Yap x=true)by(apply YSw;[exists v;auto|lia]).
assert(On':Yam Yap y=true)by(apply YSw;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(YjtO 3 _ _ _ _ At)).
destruct(YN5 _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
destruct(YaL YI YU(dec_clock x))as(j2&W2).
assert(NC2:~YbP(dec_clock x)y j2).
{ intro Clean;apply NC;rewrite Dx in Clean;exact(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean). }
assert(Pc2:eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc)by(rewrite Dx,YKm;exact Pc).
assert(Fetch2:eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ rewrite Dx;change(Ybk(Ya0(more 3(dec_clock s)))pc)with(more 3(Ybk(Ya0(dec_clock s))pc));rewrite YKm;exact Fetch. }
destruct(YkjJ input ctxt s0(k+3)1 x y credit j2 pc b D(YjwK _ _ Prem)Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YoQ 3 s credit Pot)W2 NC2 In Pc2 Fetch2)as[(m&Pm&Deep)|Poor].
- right;exists m;split;[exact(YkS 3 t m Pm)|exact Deep].
- left.
assert(Poor':YL4(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ys2 x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In Pc Fetch I Poor')as Small.
lia.
Qed.
End QdZi.
Module QdZj.
Import QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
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
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QwZ QdXy QdXz QdY0 QTP QdY1 QdY3 QdY4 QdY8 QdYA Q1R QdYB QdYD QdYH.
 
Definition YlJV root(start:S)rate cheap:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->room t<=room s/\
(k+rate*room t<=cheap+rate*room s \/(exists b j,w2n b<>71/\~YbP s t k/\Yzk s t b j/\k<=139+j) \/YbP s t k).
Definition five_split root(start:S)rate cheap:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->room t<=room s/\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~YbP s t k/\Yzk s t b j/\k<=139+j) \/YbP s t k).
Theorem priced_rounds input ctxt s0 k rate cheap dear:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwJ(set_clock(k+3)s0)1 ->YYR QG.entry_call start ->five_split QG.entry_call start rate cheap ->YlJV QG.entry_call start rate(dear*5) ->139+QdZi.storage_cheap<=cheap ->139+create_cheap<=cheap ->YRm QG.entry_call start rate(dear*32) ->
(forall s t j,reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbP s t j ->j+rate*room t<=dear*32+rate*room s) ->QdYB.ledger_rounds QG.entry_call start Y02 cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(QdZi.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YG9 s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtK 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMO;[exact Run|discriminate]).
assert(On:Yam Yap x=true)by(apply YSw;[exact Act|lia]).
assert(On':Yam Yap y=true)by(apply YSw;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(YjtO 3 _ _ _ _ At)).
destruct(YN5 _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjwK _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YQO s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQO y t i eq_refl eq_refl)).
destruct(YaL YI YU(dec_clock x))as(j2&W2).
destruct(classic(YbP(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkkD input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YBP x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YG1 _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbP(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkkE 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YEE _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Ygh s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y8 x).
{ destruct Drops as(_&U&P&_).
exact(Ymp(set_clock(k+3)s0)x Yb7(1+1)Mu(Qav.Yae _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YKm;exact Pc|].
rewrite Dx;change(Ybk(Ya0(more 3(dec_clock s)))pc)with(more 3(Ybk(Ya0(dec_clock s))pc));rewrite YKm;exact Fetch. }
pose proof(YkkA input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Y02 t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YG1 _ _ _ Pm(Back _(Yja _ x y l Bank Stay Fx)))|lia].
- pose proof(YBP x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YG1 _ _ _(YkS 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',Y02 t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32/\exists n',YeP t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32/\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Yi3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Yi3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlFb input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YoQ 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yja _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlFd input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YoQ 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YkS 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yja _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlFV input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YoQ 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YkS 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yja _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(YlFQ(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yja _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Ytf in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _ Pm3(Back _(Yja _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkS 3 t m3 Pm3)]|lia]]].
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkS 3 t m3 Pm3)]|lia]]].
+pose proof(YBP x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkS 3 t m3 Pm3)]|lia]]].
+apply Cheap.
assert(Poor':YL4(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ys2 x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+pose proof(YBP x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(Yja _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End QdZj.
Module QdZk.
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
Import Qei Qo3 QVc QJb Qgk QyR QT Qa2 Qnj QU Qb0 Qh7 Qan QZ Qap QbK Qye QCF Qbn QQ QB2 Qbk QeF Qi2 Qab Qao QJ Qbu Qah Qaa QN QG Qd3 QEh QC2 Qae Qam QlJ Qau Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
 
 
Definition YlJW {F}(P:state 64 F->Prop)(e:state 64 F)(ev rec hp0 st pad:word 64)x:=P x/\Yjb e x ev rec/\Yo x hp0/\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad).
Section Phrase.
Context {F:Type}(start e:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)(stmt:prog 64).
Hypothesis Cs:panSem.code start=Yh.
Hypothesis Root:reached QG.entry_call start stmt e.
Hypothesis M:mapped e.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Same:forall x z,Yy z=Yy x ->P x ->P z.
Hypothesis HS:forall site f args,(Yzi f=true \/f=strlit "charge_gas") ->YN site f args ->YcF stmt e P site f args.
Hypothesis HE:forall u z amount rv,reached QG.entry_call start Yda u ->mapped u ->P u ->Yaz u ev rec ->Yad u ev ->Y8 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yda,u)=(Some(panSem.Return rv),z) ->P z.
Hypothesis HT:forall x z,w2n hp0+32<=w2n Yz ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->Yaz x ev rec ->Yaz z ev rec ->P x ->P z.
Hypothesis Hf:w2n YG<=w2n hp0.
Hypothesis Hlim:w2n hp0<=w2n Yz.
Hypothesis As:aligned 3 st.
Hypothesis Ap:aligned 3 pad.
Hypothesis Sp:w2n st+200<=w2n pad.
Hypothesis Pf:w2n pad+136<=w2n YG.
Local Abbreviation Q:=(YlJW P e ev rec hp0 st pad).
Lemma YlJX:forall x z,Yy z=Yy x ->Q x ->Q z.
Proof.
intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YCx e x z ev rec D Bx)|]].
unfold Yo in*;rewrite G;exact(conj Hx(conj Sx Dx)).
Qed.
Lemma YlJY:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z.
Proof. intros x z D _ _;exact(YlJX x z D). Qed.
Lemma YlJZ:forall site f args,YfPH f=true ->YN site f args ->YcF stmt e Q site f args.
Proof.
pose proof YlJY as T;pose proof YlJX as T2.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfPH in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfQa x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Ykf stmt e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YFi Look)as ->.
exact(Y3S(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfQa x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Ykf stmt e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YNe Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YPg _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ykm _(YjV 1)(Yi guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfQb x z args Yda ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
Qed.
Lemma YlJa:forall site f args,effect_function YfPH 5 f=true ->YN site f args ->YcF stmt e Q site f args.
Proof using All. exact(Yo1 _ _ Q YlJY YfPH YlJZ M 5). Qed.
Lemma YlJb:forall q,YfQB q=true ->Yd0 stmt e Q q.
Proof.
pose proof YlJY as T;pose proof YlJX as T2.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfQC in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yz=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yjb e y' ev rec)by(apply(Y5C e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yo in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YQ5 stmt e Q(strlit "stack_push")).
{ unfold YQ5;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(Ykf stmt e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfQd y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(Ybx(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YDe y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Yddr(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfQc(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yo in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YPr(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YQ5 stmt e Q(strlit "pc_add")).
{ unfold YQ5;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfQa y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(Ykf stmt e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(YiV y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGI y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfQY x z r Q stmt e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
Theorem YlJc p:Yj9 YfQB(effect_function YfPH 5)p=true ->Yd0 stmt e Q p.
Proof using All. exact(YAp stmt e Q YlJY _ YlJa M YfQB YlJb p). Qed.
End Phrase.
End QdZk.
Module QdZl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnc QbRp QbRq QjD QKY QB3 QbHX QbHW QbS0 QY Qav Qfa Qan Qe7 QaJ QZ Qba Qap QbK Qps Qoo QCF QVj Qbn Qbx Qa1 QQ QaK Qbk QJ QN QG Qau Qad.
Open Scope N_scope.
Import Parameters.
Import Qei Qo3 QVc QJb Qgk QT Qa2 Qnj Qb0 Qh7 Qan QZ Qap QbK Qye Qbn QQ QB2 Qbk Qab Qao QJ Qah QN QG Qd3 QEh QC2 Qae Qam QlJ Qau Qad Qjt QbS1 QeF QU QyR Qbu QCF Qi2 Qaa.
Import Qf9 Qje Qa1 Qba QaJ Qac QbS.
Import IRLowerReadDebit(charge_call_exact,charge_never_returns).
Import QdZk.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition kstate {F}(e:state 64 F)ev rec hp0:=YlJW(fun x=>YhI e x ev rec)e ev rec hp0 Yc9 Yc8.
Definition kallow:=effect_function YfPH 5.
Lemma YlJd {F}(start e:state 64 F)stmt ev rec hp0:mapped start ->reached QG.entry_call start stmt e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yz ->Y3r e ->
(forall site f args,kallow f=true ->YN site f args ->YcF stmt e(kstate e ev rec hp0)site f args) /\
(forall p,Yj9 YfQB kallow p=true ->Yd0 stmt e(kstate e ev rec hp0)p).
Proof.
intros M Root Me Fr Gap Rlo Hf Hlim((_&_&As&Ap&Sp&Pf) &_).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
assert(HT:forall x z,w2n hp0+32<=w2n Yz ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->Yaz x ev rec ->Yaz z ev rec ->YhI e x ev rec ->YhI e z ev rec).
{ intros x z Limit G Keep Sx Sz((_&L) &B).
change(w2n Yz)with scratchStart in Limit.
assert(Cells:forall i,i<=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YrN x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YNa x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B. }
split.
- exact(YlJa start e ev rec hp0 _ _ _ stmt(proj1 M)Root Me Fr Gap Rlo(fun x z E=>YmR e x z ev rec E) (Yfh9 _ e ev rec Me Fr Gap) (YZU start e ev rec M Fr Gap)HT Hf Hlim As Ap Sp Pf).
- exact(YlJc start e ev rec hp0 _ _ _ stmt(proj1 M)Root Me Fr Gap Rlo(fun x z E=>YmR e x z ev rec E) (Yfh9 _ e ev rec Me Fr Gap) (YZU start e ev rec M Fr Gap)HT Hf Hlim As Ap Sp Pf).
Qed.
Lemma YlJe {F}(e x:state 64 F)ev rec hp0:kstate e ev rec hp0 x ->kstate x ev rec hp0 x.
Proof.
intros((A&_) & (_&Bf) &K).
exact(conj(conj A(N.le_refl _))(conj(conj(conj(proj1 A)(fun _ _=>eq_refl))Bf)K)).
Qed.
 
Lemma YlJf {F} stmt(e s t:state 64 F)ev rec hp0 key sh f es q v:mapped e ->(forall site f args,kallow f=true ->YN site f args ->YcF stmt e(kstate e ev rec hp0)site f args) ->kallow f=true ->reached stmt e(panLang.DecCall key sh f es q)s ->kstate e ev rec hp0 s ->evaluate(panLang.DecCall key sh f es q,s)=(Some(panSem.Return v),t) ->exists u last w,reached stmt e q u/\mapped u/\kstate e ev rec hp0 u/\locals u=locals s|+ (key,w) /\
evaluate(q,u)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
(forall env i,QOA.fits env s ->QOA.Y2i f(List.map(QOA.erange 6 env)es)=Some i ->exists n,w=ValWord n/\QOA.Yju1 n i).
Proof.
intros Me Calls Al Site K E.
pose proof(path_mapped _ _ _ _ Me Site)as Ms.
destruct(Yh1 stmt e s t key sh f es q _ Site E Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof(Calls(panLang.DecCall key sh f es q)f es Al(conj eq_refl eq_refl)s bd ls rt r0 z Site K Entry Body Fl0)as Kz.
destruct Cases as[(val& -> &Next&last&Tail&Ft)|(tag&ex& -> &Bad&_)];[|discriminate Bad].
exists(set_var key val(set_locals(locals s)z)),last,val.
split;[exact Next|split;[exact(path_mapped _ _ _ _ Me Next)|split;[exact Kz|split;[reflexivity|split;[exact Tail|split;[exact Ft|]]]]]].
intros env i Fit R;destruct Entry as(vs&A&L&_);exact(QMa.YjuB s z f es vs bd ls rt val env i Ms Fit A L Body R).
Qed.
Definition YlJg:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition YlJh:prog 64:=match Yrt with|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))))))=>q|p=>p end.
Definition word_cost:list(exp 64):=[panLang.Op asm.Add[panLang.Const(n2w 30);Panop Mul[panLang.Const(n2w 6);panLang.Var Local(strlit "w")]];panLang.RField 0(panLang.Var Local(strlit "x"))].
Lemma YlJi:Yrt=DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[]
(DecCall(strlit "size")(Comb[One;One;One;One])(strlit "stack_pop")[]
(DecCall(strlit "n")One(strlit "sat_word")[panLang.Var Local(strlit "size")]
(DecCall(strlit "w")One(strlit "words_of")[panLang.Var Local(strlit "n")]
(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[panLang.Var Local(strlit "start");panLang.Var Local(strlit "size")]
(DecCall(strlit "cost")One(strlit "add_sat")word_cost(Seq YlJg YlJh)))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlJj:Yj9 YfQB kallow YlJh=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.
Lemma YlJk:Yj9 YfQB kallow YlJg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjvP:QOA.Y2i(strlit "add_sat")(List.map(QOA.erange 6[(strlit "w",(0,576460752303423487))])word_cost)=Some(30,18446744073709551615).
Proof. vm_compute;reflexivity. Qed.
Lemma YlJl:kallow(strlit "stack_pop")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJm:kallow(strlit "sat_word")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJn:kallow(strlit "words_of")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJo:kallow(strlit "extend_memory_cost1")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJp:kallow(strlit "add_sat")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJq:QOA.Y2i(strlit "words_of")(List.map(QOA.erange 6[])[panLang.Var Local(strlit "n"):exp 64])=Some(0,576460752303423487).
Proof. vm_compute;reflexivity. Qed.
Local Opaque kallow YlJh Yrt.
Theorem YlJr {F}(start e y:state 64 F)ev rec v:mapped start ->reached QG.entry_call start Yrt e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->Y8 e ->Y3r e ->YhG e ev rec ->evaluate(Yrt,e)=(Some(panSem.Return v),y) ->spendable y ev+30<=spendable e ev.
Proof.
intros M Root Me Fr Gap Rlo Buf Arena Ready Live Run.
pose proof Ready as((Ste&Pde&_) &Fl).
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yz)by(change(w2n Yz)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
destruct(YlJd start e Yrt ev rec hp0 M Root Me Fr Gap Rlo Hf Hlim Ready)as(Calls&Phrases).
assert(K0:kstate e ev rec hp0 e).
{ exact(conj(conj Live(N.le_refl _))(conj(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))(conj Ptr(conj Ste Pde)))). }
lazymatch type of YlJi with _= ?b=>assert(S0:reached Yrt e b e)by(rewrite<-YlJi;exact(reached_root Yrt e))end.
rewrite YlJi in Run.
destruct(YlJf _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlJl S0 K0 Run)as(u1&l1&w1&S1&M1&K1&L1&R1&F1&_).
destruct(YlJf _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlJl S1 K1 R1)as(u2&l2&w2&S2&M2&K2&L2&R2&F2&_).
destruct(YlJf _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlJm S2 K2 R2)as(u3&l3&w3&S3&M3&K3&L3&R3&F3&_).
destruct(YlJf _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlJn S3 K3 R3)as(u4&l4&w4&S4&M4&K4&L4&R4&F4&W4).
destruct(W4[] (0,576460752303423487)ltac:(intros x i Q;discriminate Q)YlJq)as(words& -> &Wr).
destruct(YlJf _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlJo S4 K4 R4)as(u5&l5&w5&S5&M5&K5&L5&R5&F5&_).
assert(Fw:QOA.fits[(strlit "w",(0,576460752303423487))]u5).
{ intros x i Q;unfold QOA.look in Q;cbn in Q.
destruct(bool_decide(strlit "w"=x))eqn:Ex in Q;[|discriminate Q].
apply bool_decide_spec in Ex;subst x;injection Q as<-.
exists words;split;[|exact Wr];unfold Ya;rewrite L5,FLOOKUP_UPDATE;cbn;rewrite L4,FLOOKUP_UPDATE;cbn;reflexivity. }
destruct(YlJf _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlJp S5 K5 R5)as(u6&l6&w6&S6&M6&K6&L6&R6&F6&W6).
destruct(W6 _ _ Fw YjvP)as(cost& -> & (Lc&_));cbn[fst]in Lc.
destruct(YkV _ e u6 l6 _ _ _ S6 R6)as[(o&E&Bad)|(u7&E&S7&R7)].
{ injection Bad as<-;exfalso;exact(charge_never_returns _ _ _ _ E). }
assert(Site:reached Yrt e YlJg u6)by(eapply reached_child;[exact S6|apply seq_left_run]).
pose proof(Phrases _ YlJk u6 None u7 Site K6 E Logic.I)as K7.
pose proof(path_mapped _ _ _ _ Me S7)as M7.
assert(Vc:eval u6(panLang.Var Local(strlit "cost"))=Some(ValWord cost)).
{ cbn[eval];rewrite L6,FLOOKUP_UPDATE;cbn;reflexivity. }
pose proof(charge_call_exact _ cost u6 u7 ev M6 Fr(proj1(proj1(proj1(proj1(proj1 K6)))))Vc E)as Exact.
pose proof(YlJe e u7 ev rec hp0 K7)as K8.
assert(Ready7:Y3r u7).
{ destruct Ready as((_&_&Rest) &_);destruct K7 as(_&_&Hp&St&Pd);split;[exact(conj St(conj Pd Rest))|].
intros hp Hh;unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as<-;exact Hf. }
destruct(YlJd start u7 YlJh ev rec hp0 M(Yn _ _ _ _ _ _ Root S7)M7 Fr Gap Rlo Hf Hlim Ready7)as(_&Paid).
pose proof(Paid _ YlJj u7 _ l6(reached_root _ _)K8 R7 Logic.I)as K9.
pose proof(proj2(proj1 K9))as Tail.
pose proof(proj2(proj1 K6))as Before.
assert(Eq:Yl y=Yl l6)by congruence.
change(spendable(Yl y)ev+30<=spendable e ev);rewrite Eq;change(spendable l6 ev+30<=spendable e ev);lia.
Qed.
End QdZl.
Module QdZm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnk QkF QxD Q0t Qnc Qdb QbPW Qyu Qj2 Qb0 QCU QaJ Qeh QcW FrameIterationWork Qba QbD Qap QbZ Qak QbG Qa1 QQ QNC QEN QbO Qbk QaE QCq QC5 QJ Qjc Q3p QTP QN QG Qat Qa8 Qf9 Qlr Qau.
Import SourceSemantics.
Import QiD QBh QBl QAO Qch Qc8 Q2E Qxu QMR QRM QdBX QfL QVo QbSU Qcr QiR QbRr QbRy Qnc QbRp QjD QfP QB3 QbRz QbHW QbRx Qdb Qe7 Qi2 QiC Qm9 QTP QbU Qa2 Qbk QdL Qi7 QaP Qjx QaK Qac QkP QaA Qc0 Qbo Qag QbX Qae Qad Qaa Qdv Qf5 Qkz QkM QdH Qhy Qam Qao Qbg Qa6 QaU QhI Qe3 Qei Qki Qe5 QaJ Qlv QaE Qat Qbn Qah Qka QkX QiX.
Import QI0 QI2 QIA QKT QqK QdA QKl QlM.
Import Qwt QadH Qxk Q7B QdK QjC QrB QbCQ Qbe QRn Qa0 Ql8 QpY QbCS QbCR QeF Qe0 QbCV.
Import QGX Qnz Qzq Qrg Qw4 Qxb QbG Qd2 Qcc QnZ QBs QbY QHE QcW QNk QBe Qkf QbO Qgx QJg QLg QkD Qfa Qcw Qai QcM Qbx QG Qav Qa1 Qaj Qcg Qba QHF QOX QNR QCx QxX QqJ QI8 Qtm Q51 QHL Qil Qwk QbCW Quh QCS Qbu QJ9 Q9N.
Import QBq Qgk Qbt ProtectedGlobal.
Import QbCP QVb QjV Qkx.
Import Qak Qgd QaFW Qx3 FrameIterationWork QbZ Qeh Qdr.
Import QQ5 Qaw QEh QQV Qsk QaC Qyk Qa8t QB2 QeU QbCN QadG QNC QbCO QJb QdN QO6 QbCf QbCg QbCe QbCb QbCd QkJ Qgv Qt2 QEL QoF QMT QtV QBF Qnu QbCl QC2 QbCp QEN QyR QN QT QU QcL Q69 QZ QY Qap QQ QGz QnY QbK QdZ Qby Qf9 Qau Qce QbD QaY Qa5 Qih QaG QaF Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qd3 Qbb Qa8 Qar3 Q35 Q53 Q5A QJ Qaf Qab Qcx QaL Qbl QhO QcY QPT QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo3 QQd.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qjd Qjj Qia QqB QXs Q7H Q8v Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet QbBV.
Import Q93 Qe2 QdL Qrn QaF Qb4 QaK QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9.
Import Qnz QaJ QeF Qap Qpy FrameIterationWork Qje QaC QId Qbk Qei.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce Qk3 Qcl QcP Qbx Qrv Qdm QPM Qcv QdM QpK Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qcc Qqa QBK Qjr Qbf Qbg QlL Qc8 Qch Qsa.
Import QbBo QTY QbBr QbBs Qmp QbBu QbBy QbBz QbC0 QbC2 Qh7 QOI QbK QbC1 Qk5 Qby QbC3 QbC5 QbC6 Qo3 QaU Qbu Q3W QyR QbBt Qd3 QbC7 QbC8 QDl Qpi Qbe QlM Qki QiX QkX QdZ Qa2 Qka QbD QnC QbCg QiC QbC4 QbC9 QbCZ Qar5 Qar6 Qar8 Q69 QM1 QbCJ Qih QlJ Qye QVc QC2 Qwk QHL QO6 QwS QPS QoS QfQ QOd QG1 Qkk QiJ QeN Qes Qfa QbO.
Import Qbs QaV Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 Qbq QaI QaA Qbh QgJ Qaz Qbb Qk2 QqS QbBp Qaq QcK QaR Qnu Q45.
Import Ast HostMemory.
Import QbrB QbrZ QbXO Qgq QjB Qf9.
Import Qjt QbYS QbXd QbXg QbYP Qbur Qbut Qbuu Qbra QDc Qbuz Qbux QbZ3 QbXR QbYO QbkR Qbv2 Qbv3 QbXf Qtv QbhV QbhX Qee QCu QHf Qbha QiA Qcs QY QT Qa2 Qkd Qan QaJ QZ QfQ QaF QbK Qco QaU Qqv QaN QQ Qa6 QbO Qab Qai Qao QJ QaV Qac Qby Qkk Qaa QN Qaq QdC SiteTracker.
Import QcLA Qwo QbEN QjX Qj2 Qaj QG.
Import panSem.
Import QxA Qh0.
Import QeZ QKv QkL QiM QfL Qdb Qte QuH QcW FrameIterationWork Qba QbZ Qak QjB Qbx Qa1 Qje QaE Qcr QzT Qkq QON QAa Qat Qqu Qt3 Qh9 Qi4.
Import Qre QeX Qiu Qb0 Qmf QaB QC1 Qcx QaF Qbl Qby Qbm QzI Ql9 Qas QcY QhO Qae Qcp Qjh QZY Qwd QGC Qe0 Qkd Qnm QcA Qaj QnW QgB Qbn Qqv QeF QeI Qgl QkC Qad QW6 Q46 Qr1 QwN Qaz Qa6 Qwk QUf QKY QVo QBo Qgd Qj2 Qan Qe7 QaJ QtV QbS QbO Qbk Qai Qaa QG Qf9 Quh QUU Qwo.
Import Q1Z BBCopy QbK Qd3 QaK.
Import Qei Qbe QhN Qjt Qar QT QU Qap QaU QjX QrR QRZ QdV Qyw Qyh QQ QVG QP7 Qfq Qab Qih QpY QJ Qac Qah Qkx QN Qam QLP QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.
Import Qei Qjt Qpi Qar Qe0 QY QT QU Qnm Qcx QZ Qap QcA Qaj QnW QgB QaU Qbn QMD Q4S QjX QrR QpP Qsi QdV QQ QbS QeF Qab Qai QJ QeI Qgl Qbm Qaa QaI Ql9 QN QkC Qas QG Qcp Qad Qac QGC QVx Qgv Qjh Qfa.
Import alignment.
Import SourceSemantics.
Import Qjt Qap QjX QdV QbS Qku QZm QGf QGC QUf QUB QLP QMD Q1P QRe QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ QT Qoz QsP.
Import Qs8.
Import QU Qar QG QN QaK QJ.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu QbK Qau Qcw QcM Qaa Qlw QoU Qh8 Qk9 QdE QaF Qb0 QkJ Qd2 QY QaJ QZ Qac Qab Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qe7 Qjc QmP QcF Qb8.
Import QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qaj Qav QQ Qai Qox Qdb BBCopy.
Import QjD QnE Qnc QfP QgR.
Import SourceSemantics.
Import QnE.
Import Qnk BBPc Q47 QpM Qm9 QP3 QZL QpF Qoz Qi8 QRe QMD QUB Q5w Qv7 Qkv.
Import Q4a Qsk QBh QBl QAO QjN QaG Qeh Q0t QbSU Qxu QiC QbC4 Qi2 QbS0 Q48 QNt QMa QNE QdBZ.
Import QeZ QKv QkL QiM QfL Qdb Qte QuH QcW FrameIterationWork Qba QbZ Qak QjB Qbx Qa1 Qje QaE Qcr QzT Qkq QON QAa Qat Qqu Qt3 Qh9 Qi4.
Import Qre QeX Qiu Qb0 Qmf QaB QC1 Qcx QaF Qbl Qby Qbm QzI Ql9 Qas QcY QhO Qae Qcp Qjh QZY Qwd QGC Qe0 Qkd Qnm QcA Qaj QnW QgB Qbn Qqv QeF QeI Qgl QkC Qad QW6 Q46 Qr1 QwN Qaz Qa6 Qwk QUf QKY QVo QBo Qgd Qj2 Qan Qe7 QaJ QtV QbS QbO Qbk Qai Qaa QG Qf9 Quh QUU Qwo.
Import Q1Z BBCopy QbK Qd3 QaK.
Import Qei Qbe QhN Qjt Qar QT QU Qap QaU QjX QrR QRZ QdV Qyw Qyh QQ QVG QP7 Qfq Qab Qih QpY QJ Qac Qah Qkx QN Qam QLP QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qei Qjt Qpi Qar Qe0 QY QT QU Qnm Qcx QZ Qap QcA Qaj QnW QgB QaU Qbn QMD Q4S QjX QrR QpP Qsi QdV QQ QbS QeF Qab Qai QJ QeI Qgl Qbm Qaa QaI Ql9 QN QkC Qas QG Qcp Qad Qac QGC QVx Qgv Qjh Qfa.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qh8 Qjt Qb0 QaJ Qap QaF QbK Qaj QjX QdV QQ QbS Qbk Qfq Qab Qku Qai QJ Qaa QN QZm QGf QG QGC QUf QUB QLP QMD Q1P QRe QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ QT Qoz QsP QnE Qs8 QjD Qnc QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaK QJ Qba.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbk.
Import Qba Qnu QbK Qau Qcw QcM Qaa Qlw QoU Qh8 Qk9 QdE QaF Qb0 QkJ Qd2 QY QaJ QZ Qac Qab Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qe7 Qjc QmP QcF Qb8.
Import QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qaj Qav QQ Qai Qox Qdb BBCopy.
Import QjD QnE Qnc QfP QgR.
Import SourceSemantics.
Import Qi4 QfL QnE.
Import Qnk BBPc Q47 Q48 QpM Qm9 Qxu QP3 QZL QzT Qcr Qt3 QpF Qh9 QeX Qoz Qi8 QRe QMD QUB Q5w Qv7 Qkv.
Import Q4a Qsk QNt Qeh QBh QBl QAO.
Import Qbe QbHX QbUC QbUE QbZ0 QbrQ QbrS Qc6A QbrR QbHn QiA QUo QLY Qd2 Qvl QbU QbNM Qh2 QpQ QbNL QcK0 QdT QhC Qa8 QcJy QbNt QbNu Qwd QU Qes QZ Qbn Q5K QbDA QbCw QbS4 Qbu QaS Qd3 Qcx Qby QDl QbS8 Qko Qa7 QCC QcJz Qah QZm QrR QVx QGf QgK QeH Qav QaT Qc4 Qdx Qmp Qb7 Qbi QbBn Qc9 QbBm QBo QbMS QbMR QbHz Qfa QbHy QbHd QbHx QbHr QbHm Qag QUe QRq QayV QayU QayX Qwo Qaww QdE Qaf Qc2 Q8D QaV QJe.
Import Qjp QZ4 QbMV QbHl Qb8 Qac SiteTracker Qao.
Import QcI Qaq Qwk QiM QKY QVo QbSR Qar QJ9 QT Qkd Qgd Qan Qe7 QnW QbSS QgB QaU QtV Qqv QbS QbO Qbk QCS Qil Qaa QkC Qf9 Quh Qad.
Import QbHq QGZ QAS QGc FirstDirectRows QB3 QaI Qbv Qaz QaD Qa6.
Import Qh8 QbRW Qi8 BBCopy Qdb Qte QuH QcKM Qj2 Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak QaF QbK Qaj QaM QcM QRe QcNl QjB QcL4 QcNb QcKL QcK1 QcJv Qbx Qa1 QQ QaK Qje Qab Qai QaE QJ QeX QN Q7L QAa QG Qat Qqu QpF Qh9 Qau.
Import QeZ QcPj QUV QcPV QcPk QY QjX.
Import HostMemory.
Import QeZ QKv QkL QiM QfL Qdb Qte QuH QcW FrameIterationWork Qba QbZ Qak QjB Qbx Qa1 Qje QaE Qcr QzT Qkq QON QAa Qat Qqu Qt3 Qh9 Qi4.
Import Qre QeX Qiu Qb0 Qmf QaB QC1 Qcx QaF Qbl Qby Qbm QzI Ql9 Qas QcY QhO Qae Qcp Qjh QZY Qwd QGC Qe0 Qkd Qnm QcA Qaj QnW QgB Qbn Qqv QeF QeI Qgl QkC Qad QW6 Q46 Qr1 QwN Qaz Qa6 Qwk QUf QKY QVo QBo Qgd Qj2 Qan Qe7 QaJ QtV QbS QbO Qbk Qai Qaa QG Qf9 Quh QUU Qwo.
Import Q1Z BBCopy QbK Qd3 QaK.
Import Qei Qbe QhN Qjt Qar QT QU Qap QaU QjX QrR QRZ QdV Qyw Qyh QQ QVG QP7 Qfq Qab Qih QpY QJ Qac Qah Qkx QN Qam QLP QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qei Qjt Qpi Qar Qe0 QY QT QU Qnm Qcx QZ Qap QcA Qaj QnW QgB QaU Qbn QMD Q4S QjX QrR QpP Qsi QdV QQ QbS QeF Qab Qai QJ QeI Qgl Qbm Qaa QaI Ql9 QN QkC Qas QG Qcp Qad Qac QGC QVx Qgv Qjh Qfa.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qh8 Qjt Qb0 QaJ Qap QaF QbK Qaj QjX QdV QQ QbS Qbk Qfq Qab Qku Qai QJ Qaa QN QZm QGf QG QGC QUf QUB QLP QMD Q1P QRe QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ QT Qoz QsP QnE Qs8 QjD Qnc QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaK QJ Qba.
Import FrameIterationWork.
Import SourceSemantics.
Import Qbk.
Import Qba Qnu QbK Qau Qcw QcM Qaa Qlw QoU Qh8 Qk9 QdE QaF Qb0 QkJ Qd2 QY QaJ QZ Qac Qab Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qe7 Qjc QmP QcF Qb8.
Import QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qaj Qav QQ Qai Qox Qdb BBCopy.
Import QjD QnE Qnc QfP QgR.
Import SourceSemantics.
Import Qi4 QfL QnE.
Import Qnk BBPc Q47 Q48 QpM Qm9 Qxu QP3 QZL QzT Qcr Qt3 QpF Qh9 QeX Qoz Qi8 QRe QMD QUB Q5w.
Import QbrP QbSV QcaC QXZ Qv7 Qkv Q4a Qco0 Qsk QMa QOA QT2 QdBc QNt QQU QNE QUg QCU Q3p QbG QbV Qh5 QpS Qjc Qjo Qi1 QRE Q0t QUa QbM Qat QaE Qpn QQI QUE QAi QdKp QdKq QEQ.
Open Scope N_scope.
Import ListNotations.
Import QdYD QdYC Qps Qoo QCF QVj QbS1 QdZl.
Local Opaque evaluate Yh guestAst dispatcher Yrt.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YlJs input ctxt s0 k(x y:S)pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y8 x ->w2n b=32 ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->YlFZ start x y pc b.
Proof.
intros D start Ax Byte Fetch;unfold YlFZ;set(en:=Ybk(Ya0(dec_clock x))pc)in*;intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
assert(Op:w2w b=(n2w 32:word 64))by(unfold w2w;rewrite Byte;reflexivity).
rewrite Op in Fetch|- *.
assert(Ae:Y8 en)by exact Ax.
pose proof(YcE en ev rec(proj1 Al))as Low.
pose proof(YSl start en M(Qav.Yae guestAst _ s0 D)Site)as Ready.
split;[exact(YfYL input ctxt s0 k en u ev rec D Site Fetch Me Fr Gap Low(proj1 Al)Buf Ae Ready Call)|].
pose proof(Yfh5 start en u _ _ _ YfYH YfYG Site Fetch Me Call)as Hit.
intros z rv Disp;refine(YlFX en z _ _ _ rv ev YfYH YfYG Me _ Disp).
intros v t Body.
pose proof(YlJr start _ t ev rec v M Hit Me Fr Gap Low Buf Ae Ready Al Body)as Drop.
change(spendable t ev+30<=spendable en ev)in Drop;lia.
Qed.
Theorem YlJt input ctxt s0 k(x y:S)n j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y8 x ->reached QG.entry_call start Yb7 x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->YbS start x ->YkE x ->YeP x n ->source_work YI YU(dec_clock x)=Some j ->~YbP(dec_clock x)y j ->w2n b=32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
(exists m,YeP y m/\m+5<=n) \/QdXy.cold y.
Proof.
intros D start Ax Loop On Run Bank Meter Pot W NC Byte Pc Fetch.
exact(YlFa input ctxt s0 k b x y n j pc D ltac:(rewrite Byte;discriminate)Pc Fetch Bank Meter Loop On Run Pot W NC(YlJs input ctxt s0 k x y pc b D Ax Byte Fetch)).
Qed.
End QdZm.
Module QdZn.
Import QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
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
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QwZ QdXy QdXz QdY0 QTP QdY1 QdY3 QdY4 QdY8 QdYA Q1R QdYB QdYD QdYH.
 
Import QdZj.
Definition money {F} dear deposit last(s:state 64 F)q:=exists n l b,YeP s n/\frames s l/\(b=last \/b=0/\cold s) /\q=dear*n+deposit*N.of_nat l+b.
Lemma money_data {F} dear deposit last(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->money dear deposit last s q ->money dear deposit last t q.
Proof.
intros Me G(n&l&b&Pn&Fs&B& ->);exists n,l,b.
split;[exact(YL6 s t n G Me Pn)|split;[exact(YQO s t l Me G Fs)|split;[|reflexivity]]].
destruct B as[B|(B&C)];[left;exact B|right;split;[exact B|]].
intros ev rec A R;unfold YF in A;rewrite G in A,R;pose proof(C ev rec A R)as V;unfold Ygh,Qa8.Ybj,Yj in*;rewrite Me;exact V.
Qed.
 
Definition hash_split root(start:S)rate cheap:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->room t<=room s/\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32] /\~YbP s t k/\Yzk s t b j/\k<=139+j) \/YbP s t k).
 
Definition whole_bytes:=[84;85;240;245].
Definition whole_split root(start:S)rate high:=forall s t k b j,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->~YbP s t k ->List.In(w2n b)whole_bytes ->Yzk s t b j ->k+rate*room t<=high+rate*room s.
Theorem priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwJ(set_clock(k+3)s0)1 ->YYR QG.entry_call start ->cheap<=dear ->five<=dear*5 ->middle<=last ->cheap<=middle ->middle+deposit<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->hash_split QG.entry_call start rate cheap ->five_split QG.entry_call start rate five ->YlJV QG.entry_call start rate five ->139+QdZi.storage_cheap<=cheap ->139+create_cheap<=cheap ->YRm QG.entry_call start rate middle ->
(forall s t j,reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbP s t j ->j+rate*room t<=clean+rate*room s) ->whole_split QG.entry_call start rate high ->QdZg.paid_rounds QG.entry_call start(money dear deposit last)rate.
Proof.
intros D start Prem Pay Lm1 Lm2 Lm3 Lm4 Lm5 Lm6 Lm7 Lm8 Split Hash Five Cs Cc Medium CleanPrice Done s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(QdZi.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Status& ->);pose proof(YG9 s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Loss:forall m' g,m'+g<=c ->dear*m'+dear*g<=dear*c)by(intros m' g A;rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact A).
assert(More:deposit*N.of_nat(Datatypes.S l)=deposit*N.of_nat l+deposit)by(rewrite Nat2N.inj_succ,N.mul_succ_r;reflexivity).
assert(Stays:forall m' g Q,YeP t m' ->frames t l ->bal=last ->m'+g<=c ->Q<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat l+last),Q;pose proof(Loss m' g A).
split;[exists m',l,last;auto 6|split;[lia|exact W']]. }
assert(Opens:forall m' g Q,YeP t m' ->frames t(Datatypes.S l) ->bal=last ->m'+g<=c ->Q+deposit<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat(Datatypes.S l)+last),Q;pose proof(Loss m' g A).
split;[exists m',(Datatypes.S l),last;auto 6|split;[lia|exact W']]. }
assert(Stops:forall Q,frames t l ->bal=last ->cold t ->Q<=last ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros Q Fq Eb Cold B W';exists(dear*m+deposit*N.of_nat l+0),Q;pose proof(Loss m 0 ltac:(lia)).
split;[exists m,l,0;auto 7|split;[lia|exact W']]. }
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtK 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMO;[exact Run|discriminate]).
assert(On:Yam Yap x=true)by(apply YSw;[exact Act|lia]).
assert(On':Yam Yap y=true)by(apply YSw;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(YjtO 3 _ _ _ _ At)).
destruct(YN5 _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjwK _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YQO s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQO y t i eq_refl eq_refl)).
destruct(YaL YI YU(dec_clock x))as(j2&W2).
destruct(classic(YbP(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkkD input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YBP x _ _ Fx Fa)as ->.
exists(dear*m+deposit*N.of_nat l'+last),clean;split;[exists m,l',last;pose proof(Back _ Fb);auto 6|split].
{ pose proof(Loss m 0 ltac:(lia))as Lo;rewrite Nat2N.inj_succ,N.mul_succ_r;lia. }
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbP(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkkE 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=last).
{ destruct Status as[B|(_&C)];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YEE _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Ygh s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
assert(Arena:Y8 x).
{ destruct Drops as(_&U&P&_).
exact(Ymp(set_clock(k+3)s0)x Yb7(1+1)Mu(Qav.Yae _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YKm;exact Pc|].
rewrite Dx;change(Ybk(Ya0(more 3(dec_clock s)))pc)with(more 3(Ybk(Ya0(dec_clock s))pc));rewrite YKm;exact Fetch. }
pose proof(YkkA input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2)as Level.
assert(Cheap:j+rate*room t<=cheap+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intro Low;destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- refine(Stays m 1 cheap Pm(Back _(Yja _ x y l Bank Stay Fx))Funded _ _ Low);lia.
- pose proof(YBP x _ _ Fx Fa)as<-.
refine(Opens m2 98 cheap(YkS 3 t m2 Pm2) (Back _ Fb)Funded _ _ Low);lia. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[exact(Cheap Low)| |contradiction].
assert(Whole:List.In(w2n b)whole_bytes ->j+rate*room t<=high+rate*room s).
{ intro Wb;exact(Done _ _ _ b i Iter M Heap Run W NC Wb Op). }
assert(Which:w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=middle+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Yi3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]].
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Hash _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Yi3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(QdZm.YlJt input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(YoQ 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(Yja _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Ytf in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Yi3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlFb input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YoQ 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(Yja _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlFd input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YoQ 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(Yja _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlFV input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YoQ 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(Yja _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(YlFQ(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stops middle(Back _(Yja _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Ytf in Mem;cbn[List.In]in Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In]in In2|-*;tauto).
destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stays m3 98 high Pm3(Back _(Yja _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in In2,Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In];destruct Which as[H|H];rewrite H;auto 6).
destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+refine(Stays m3 98 high(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+pose proof(YBP x _ _ Fx Fa)as<-.
refine(Opens m3 196 high(YkS 3 t m3 Pm3) (Back _ Fb)Funded _ _(Whole Wb));lia.
+apply Cheap.
assert(Poor':YL4(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ys2 x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+refine(Stays m3 98 middle(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
+pose proof(YBP x _ _ Fx Fa)as<-.
refine(Opens m3 98 middle(YkS 3 t m3 Pm3) (Back _ Fb)Funded _ _ Mid);lia.
+refine(Stops middle(Back _(Yja _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
Qed.
End QdZn.
Module QdZo.
Import QciE QcUz Qxr QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciD.
Import Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):evaluate(YfX,Ya0(dec_clock x))=(None,a) ->evaluate(QdY.epilogue_call,a)=(None,ep) ->evaluate(YfN,ep)=(None,b) ->eval(YcQ(dec_clock x)b(strlit "done"))Yap=eval x Yap.
Proof.
intros Sel Epi Arm.
pose proof(YeJ(strlit "go") (YfX,Ya0(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "go") (QdY.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeJ(strlit "go") (YfN,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcQ(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcQ;cbn[set_locals locals];rewrite YcLT;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(YgA(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import QiD Qa8 QdZb.
End QdZo.
Module QdZp.
Import QkI QZ Qad QcM.
Import pan_commonProps.
Import QaM.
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
Import Qi8 QoU Q9w Qd4z QW9 Qj6 Qd51 QOf Qyy Qd53 Qd52 Qd54 QxE Qai QdF Qh6 QJ QHN Qk6 QcUm Qw8 Qnv Qdt QN QG Qfy QpV QlA.
Open Scope N_scope.
Import ListNotations.
Import QuC Qcb Qxi.
Local Opaque evaluate Yh guestAst.
Import QkI QaF QlL Qlp Qd3h QaK Qbx Qba Qa1 QcM.
Import QdBg Qd3o QoN Qxc QkA Qwj QoR Qac QQ Qaj Qab FrameIterationWork Qcg Qaa QaM QbG.
Import Parameters.
Import QZ QdBl QdZd Qap QY QiD Qa8.
Import Qav Qc8 Qch Qai Qek Qel Qe4 Qim QdZe QdZb Qpe QdKv QdA5 Qd7v Qfa QdZo Qd3o QbO QbV Qct QU Qat QaE QdZf.
End QdZp.
Module QdZq.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT Qau Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import words.
Import Qto QwF QY QbR Qat QbM QJ Qa1 QfN Qyi QiD Qfe QBO QP1 QbV Q5Y Qct QRE QcT Qsz Qxs QoP Qju Qa8 QFX Qba.
Import QaK QaE QcS Qpn QQ FrameIterationWork QV4.
Import QdKs Qfg QeO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Q0p Qa8.
 
Import QdZg.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Hypothesis Steps:YYR root start.
Hypothesis Rounds:QdZg.paid_rounds root start P rate.
Hypothesis Dear:Yb3 rate root start YU terminal.
 
Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->YeP s n ->P s p ->has_heap s ->evaluate(YU,dec_clock s)=(None,u) ->~YlV u ->rebate u<=4*(n-1)+p.
Theorem refund_loop:forall n p s r t k,YeP s n ->P s p ->has_heap s ->reached root start Yb7 s ->mapped s ->YlV s ->evaluate(Yb7,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yb7 s=Some k ->k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(YaxU s n Pot)as Positive.
assert(Idle:forall x h,~YlV x ->has_heap x ->evaluate(Yb7,x)=(r,t) ->source_work YI Yb7 x=Some h ->h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkjN x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yb7 in E,W;rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YU,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI YU(dec_clock s))as[j J].
assert(Inside:reached root start YU(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ya7,J in W;change(YI(While Yap YU))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Yb7 u=Some h ->evaluate(Yb7,u)=(r,t) ->4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9W _ _ _ B)]).
assert(Next:reached root start Yb7 u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YQ _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YlV u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Cost&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Active Rest NT H)as(Sum&Ha);split;[|exact Ha].
lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[|exact Ha].
pose proof(Final s u n p Site M On C Pot Second Heap B Off)as Cap.
destruct(idle_loop_end u r t Off Rest)as[(-> & ->)| ->];lia. }
destruct(YaL YI Yb7 u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yk8]in W;try solve[apply YkjK in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9W _ _ _ B)];change(While Yap YU)with Yb7 in E,W;rewrite H in W;change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k;apply Go;auto.
Qed.
End Ledger.
End QdZq.
Module QdZr.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT Qau Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import words.
Import Qto QwF QY QbR Qat QbM QJ Qa1 QfN Qyi QiD Qfe QBO QP1 QbV Q5Y Qct QRE QcT Qsz Qxs QoP Qju Qa8 QFX Qba.
Import QaK QaE QcS Qpn QQ FrameIterationWork QV4.
Import QdKs Qfg QeO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Import Q0p QdZa QdY1 QdZb Qbx Qek QcM QdZg QdZq QdZn Qel QG.
Section Spend.
Context {F:Type} (root:prog 64)(start head:state 64 F)(dear deposit last terminal rate:N).
Local Definition tracked(x:state 64 F)p:=money dear deposit last x p/\ Qbx.driver_prefix head x.
Hypothesis Steps:YYR root start.
Hypothesis Rounds:QdZg.paid_rounds root start(money dear deposit last)rate.
Hypothesis Dear:Yb3 rate root start YU terminal.
Lemma YlJu:QdZg.paid_rounds root start tracked rate.
Proof using Rounds.
intros x u n p k R M A C G(B&Pre)H E On Work.
destruct(Rounds x u n p k R M A C G B H E On Work)as(q&g&Q&Pay).
exists q,g;split;[split;[exact Q|]|exact Pay]. eapply prefix_next;[exact Pre| |exact E].
destruct A as(w&Eval&NZ). unfold Yam;rewrite Eval;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
now rewrite(proj2(N.eqb_neq _ _)C).
Qed.
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,Qbx.driver_prefix head s ->reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->evaluate(YU,dec_clock s)=(None,u) ->~YlV u ->left u<=liquid s ev.
Theorem YlJv s t k n p gas:Qbx.driver_prefix head s ->YeP s n ->money dear deposit last s p ->n<=gas+2 ->p<=dear*(gas+2)+deposit+last ->has_heap s ->reached root start Yb7 s ->mapped s ->YlV s ->evaluate(Yb7,s)=(None,t) ->source_work YI Yb7 s=Some k ->k+rate*room t<=4+8+terminal+2*dear+deposit+last+(4+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Close left.
intros Prefix Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yb7 x ->mapped x ->YlV x ->clock x<>0 ->YeP x m ->tracked x q ->has_heap x ->evaluate(YU,dec_clock x)=(None,y) ->~YlV y ->
(4+dear)*left y<=4*(m-1)+q).
{ intros x y m q R Map Run Time G(Bank&Past)Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
pose proof(Close x y ev Past R Map Run Time Global Mem Step Stop)as Rem.
destruct Bank as(m1&l&v&Pm&_&_& ->).
pose proof(YG9 _ _ _ G Pm)as<-.
assert(S:liquid x ev+1<=m).
{ destruct G as(e0&rec0&c0&E0&R0&Ch& ->).
rewrite Global in E0;injection E0 as<-.
inversion Ch;subst;unfold liquid,Ygt;cbn[List.fold_right];unfold YG0;cbn[fst snd];lia. }
nia. }
destruct(QdZq.refund_loop root start tracked terminal rate Steps YlJu Dear(fun y=>(4+dear)*left y)Final n p s None t k Pot(conj Q Prefix)Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _ dear A);nia.
Qed.
End Spend.
End QdZr.
Module QdZs.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT Qau Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import words.
Import Qto QwF QY QbR Qat QbM QJ Qa1 QfN Qyi QiD Qfe QBO QP1 QbV Q5Y Qct QRE QcT Qsz Qxs QoP Qju Qa8 QFX Qba.
Import QaK QaE QcS Qpn QQ FrameIterationWork QV4.
Import QdKs Qfg QeO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Import Q0p QdZa QdY1 QdZb Qbx QdZf Qek QcM QdZg QdZn QdZp Qel QG.
Import QdZr QuW QaY QeP Qcg Qaa QRE.
End QdZs.
Module QdZt.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT Qau Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import words.
Import Qto QwF QY QbR Qat QbM QJ Qa1 QfN Qyi QiD Qfe QBO QP1 QbV Q5Y Qct QRE QcT Qsz Qxs QoP Qju Qa8 QFX Qba.
Import QaK QaE QcS Qpn QQ FrameIterationWork QV4.
Import QdKs Qfg QeO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Import Q0p QdZa QdY1 QdZb Qbx QdZf Qek QcM QdZg QdZn QdZp Qel QG.
Import QdZr QuW QaY QeP Qcg Qaa QRE QdZs Qq5 Qf9 QUP.
 
End QdZt.
Module QdZu.
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 Qmh QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI.
Open Scope N_scope.
Import ListNotations.
Import QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QWu.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdZX QIW Qbi Qax QVO QbC.
End QdZu.
Module QdZv.
Import QcUk.
Import Base.
Import extra.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QkD Qcc QjA QZ QlN QjW QaF QbK Qaj QmZ QqP Qiz QoB Qrd QbG QaU QQ QbS QaK QnA Qdj Qk1 Qab Qai QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qh6 Qmh QJ Qac Qil Qb4 QmL Qct Qaa QN QG Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM.
Import HostMemory.
Import QeZ QkQ Qi8 BBCopy QtP QqY Qqm Qdb Qav Qb0 Qaj Qta QQ Qai QtR QeX Que QN QjE QG QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO.
Import Parameters SourceSemantics.
Import Qre QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU Qar.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu QbK Qcw QcM Qlw QoU Qh8 Qk9 QdE Qb0 QkJ Qd2 QaJ QZ Qac Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qdb QjD QnE Qnc QfP QgR.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD Qkv QvX QvY.
Import Qi4 QRQ QqG QaF Qah Qap QbMA QbIQ QbIN QbPj QbI5 QbI6 QbIC Qaa QJ Qao Qaf QG QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb QaF6 Qau Qya Q7n QbX QZs QbNw Qc7 QbY Q6f QaK Qfe Qai QdL QbPs QbPq Qul QYa Q94 QX5 QNZ QNJ QcR QcUd QXw QjM QcUc QCM QtK Qvr Q1p Qbt Qcc Qag QDU.
Import panSem.
Import Qa9d Qbl Qcc QJ Qac Qaa Qaf QN QT Qbu QQ Qao QJs Qam QtK Qvr Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import Qga Q1p QVq QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QNJ QNZ QtK QXw QCM QcUd.
Import ffi.
Import lemmas.
Import QBW QbU QwF Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav QfZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUT QQB QaA5 Qbl Qa9d Qq5 Qbu Qah QQ QT QdN Qn3 Q89 QgI Qdj QN QJ Qac Qab QZ Qak QaG QaL Qdd QcY Q9h Qaf Qam QY QU Qbe QcD.
Import SourceSemantics.
Import QcUV QcUZ QcUa QcUY QcUb Qa9d QoL QaA7 QqG QKd Qga QaF QQ QG Qac Qaj Qav QbY Qao Qch Qc8 QcUi QcUW QdF Qh6 QvW Qjz Qai Qau QcUj QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 Qmh QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI.
Open Scope N_scope.
Import ListNotations.
Import QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QWu.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdZu.
Definition YlJw(sys post:S)ev rec gas:=exists u work,reached Yai sys(Seq preparation prepared)u/\evaluate(preparation,u)=(None,post) /\
source_work YI preparation u=Some work/\YiSb u ev rec gas.
Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yai sys ->
(forall proc msg,lower<=clock proc ->reached Yai sys Ycj proc ->Ya proc(strlit "msg")msg ->YbQU proc msg/\Ybj proc msg 40<=budget) ->lower<=clock s ->reached Yai sys prepared s ->exists ev rec gas,Yjo ev rec[] /\gas<=budget/\YlJw sys s ev rec gas.
Proof.
intros D start Top Fund Time Site0;pose proof(YOk start sys Top _ _ Site0)as Site;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
destruct(Ykz4 start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YOk start sys Top _ _ At0)as At;pose proof(YOk start sys Top _ _ Enter0)as Enter.
destruct(Ykz5 start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbQV proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybj en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybj,Yj;rewrite Memory;exact Amount. }
pose proof(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(Yez input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(Yez input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiSa en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yy v=Yy z ->YiSb v child rec gas).
{ intros v Eq;apply(YiSc v child rec gas(YyX z v _ _ _ Eq Credit)).
unfold spendable,Ybj,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaL YI preparation u)as(work&W).
exists child,rec,gas;split;[exact Geo|split;[exact Bound|]].
exists u,work;exact(conj At0(conj Prep(conj W(Copy u Back)))). }
Qed.
Theorem YlJx input ctxt s0 k lower(sys post:S)cap child rec gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower+1<=clock post ->cap<=200000000 ->YjWi start lower cap ->reached QG.entry_call start Yai sys ->Yjo child rec[] ->gas<=cap ->YlJw sys post child rec gas ->Qq5.root_credit post child rec gas/\
exists u,reached Yai sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord child).
Proof.
intros D start U P Cut Cap Cases Top Geo Gas(u&work&To&Prep&Work&Meter).
pose proof(YOk start sys Top _ _ To)as Ready.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(At:reached QG.entry_call start preparation u)by(exact(reached_child _ _ _ _ _ _ Ready(seq_left_run _ _ _))).
destruct Meter as((Ev&Cur&Tag) &Value&_).
split;[|exists u;split;[exact(reached_child _ _ _ _ _ _ To(seq_left_run _ _ _))|exact Ev]].
assert(Fund:Qq5.root_credit u child rec gas)by(split;[exact(conj Ev(conj Cur(spill_root u child rec Tag)))|lia]).
destruct(YBp u post work(YP _ _(proj1 M)_ _ At)Prep Work)as[(Same&_)|(en&fin&ret&j&_&Same&Done&Grade&End&Price&Dom&Visit)].
- exact(YyX u post _ _ _ Same Fund).
- assert(Time:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
destruct(YcCs QG.entry_call start lower(lower+1)ltac:(lia)U P)as[U1 P1].
destruct(Yd9K input ctxt s0 k lower u D U1 P1 At Time)as(actual&R&Low).
rewrite Cur in R;injection R as<-.
destruct(Yd9I input ctxt s0 k u child lower D U1 P1 At Time Ev)as(msg&Link&Ext).
assert(L:Yj en child 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst Same:memory en=memory u);exact Link).
pose proof(Ywm _ _ _ _ Visit)as ToDepth;rewrite Prep in ToDepth;cbn in ToDepth.
exact(YyX fin post _ _ _ End(Cases u en fin child rec msg gas ret ltac:(lia)At Time ltac:(rewrite Prep;exact Cut)Visit Same(Yn _ _ _ _ _ _ At Visit)ltac:(lia)Geo Low L Ext(YyX u en _ _ _ Same Fund)Done)).
Qed.
Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->YZp start lower ->Yif start lower ->reached QG.entry_call start Yai sys ->budget<=16777216 ->
(forall proc msg,lower<=clock proc ->reached Yai sys Ycj proc ->Ya proc(strlit "msg")msg ->Ybj proc msg 40<=budget) ->forall h,lower<=clock h+1 ->reached Yai sys driver h ->exists ev rec gas,gas<=budget/\ Qq5.root_credit h ev rec gas/\
exists u,reached Yai sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev).
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YL3 start lower M(Yae _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcP u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YNj start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjWk input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjWh input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Ykys sys h(Ykyu start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YOk start sys Top _ _ At0)as At.
destruct(Ykyt sys x(Ykyu start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:exists ev rec gas,Yjo ev rec[] /\gas<=budget/\YlJw sys post ev rec gas).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj1C start proc msg lower M Sources Warm Deploy Child Cut(YOk start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct Meter as(ev&rec&gas&Geo&Cap&Setup).
destruct(YlJx input ctxt s0 k lower sys post budget ev rec gas D U P ltac:(lia)ltac:(lia)Depth Top Geo Cap Setup)as(Fund&Link).
pose proof(YbOH z x ev rec w gas(YyX post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Yez input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yi guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yi guestFn_frame_start)entry).
{ refine(reached_child _ _ Qb4.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:Qq5.root_credit last ev rec gas).
{ apply(Yj0m entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(YjR x ev))as[Quiet|Busy].
- apply(YyX x t _ _ _);[|exact Launch].
exact(YdAF x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj0o e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yl e));rewrite Frame;exact Mx).
assert(Ce:Qq5.root_credit e ev rec gas)by(exact(YyX x e _ _ _(f_equal(@Yy _)Frame)Launch)).
exact(YyX e t _ _ _(Yj0p e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YBh _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (Yn _ _ _ _ _ _ Act Inside)Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(conj(YyX last h _ _ _ End Final)Link)).
Qed.
End QdZv.
Module QdZw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QoV QaN Qcf Qbf Qbp Qah QJ Qaa Qa4 Qc5 Qam QaK QN QT QU Qak QY Qto Qau QQ.
Open Scope N_scope.
Definition open_mark:=Yfd "child".
Definition root_open:=DecCall(strlit "child")One(strlit "frame_open") [loc "msg";Const(n2w 0)]
(Seq Skip(Seq preparation prepared)).
Example YaxM:prefix_target open_mark[strlit "msg"]Ycj=Some root_open.
Proof. reflexivity. Qed.
Local Opaque Ycj preparation prepared Yh evaluate.
Local Lemma root_lookup tab(msg:word 64)pc ls sh:FLOOKUP tab(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)) ->lookup_code tab(strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->pc=Yi guestFn_frame_open/\FLOOKUP ls(strlit "msg")=Some(ValWord msg) /\FLOOKUP ls(strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
Import QcUf Qe9 QbD.
End QdZw.
Module QdZx.
Import QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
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
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi.
Open Scope N_scope.
Import ListNotations.
Import QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QdZv QdZt Qa8 QY QaK Qq5 QaV.
Import QdZw QdZY QdZX QdZu QbG Qb4 Qab Qa4 Qat QaE.
Import Parameters.
Import words.
End QdZx.
Module QdZy.
Import QlM QdA Qfu QiY QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 QAc QBJ Qzp Qd9 Qbw QDG QB7 QbX Qbt QzF Qmt QcH QEt Qaa.
Import QaM Q2J Qzz QaCr QaCs QpN Quk Q50 Qhm Qe8.
Import Qvu Qbz QPV QEx Qch Qc8 QaI Qap Qcz Qab Qan Qao Qai QaQ Qaj Qav QjG Qiz QcoD Qo9 Qw3 Qdg Qdm Qaw QC0 Qkr Qeb QayM Qfw QFL QxN QbP QjF Qag QbF QiG QQw QaX QaN QQ QiV QdJ Qfn QmT Qbr QuT QJ Qc0 QN Qae Qbo Qbf QtD Qad QrL QA9 QYi Qb33 QQO QhQ Q7B QqS QT0 Qmi QaR QdB QcGF QcGN QcGH Qac Qdz QKZ QaD QcGB QcGE QcGA QcGO QZi Qb3o QTJ QbQT Qah QcGP QcGr QOm QZ QY QU Qtn QcGD.
Import panSem.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import QDp Qb3P Qaj QiI QM4 QUu QcGs QDD Qaz.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf Qm1 Qla Qas Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe QHr Quk Qw3 Qgo QbT QcoF QcoE QwJ QagX QCR QiL QRv QcoG QGy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yi guestFn_account_deployable).
 
Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),
(Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\
(w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n log+YJ<=w2n arr+128/\w2n arr+128<=floor) /\
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\
w2n msg+176<=w2n packet/\
YCe mid bs tx log msg fence first(Yah base packet stop) /\
Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yah base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yeor s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(YhpM s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold Ybt in*;now rewrite Gl|].
split;[apply(YhpH s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yj in*;now rewrite Mem|].
split;[apply(YII s t msg);[unfold Yj;now rewrite Mem|exact Loc]|].
exact(Yg5S s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
 
Lemma range_below_output {F}(start en:state 64 F)p:code start=Yh ->Yfc Yh2 Y1N Yvc p=false ->reached QG.entry_call start p en ->Ygl start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Yn9(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry Yh2 creation_child_mark before_creation)(functions guestAst)=true/\
Yfc Yh2 creation_child_mark before_creation QG.entry_call=true/\
Yfc Yh2 creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start creation_body en ->Ygl start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YDS deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\memory mid(msg+n2w 48)%w=memory caller(msg+n2w 48)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qav.Yae _ _ _ D)as B.
destruct(Yj0u start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YP _ _ C _ _ W)as Cw.
pose proof(YaE _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbdX _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YIt start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yj w msg 24=Word ptr)by(unfold Yj;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj0t w caller msg ptr Cw Mw(Y0i u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:YpF u msg).
{ apply(Ybdn start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y0i u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YK8 w caller YdG hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(Yz9 key(Reflected key In)w caller YdG hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yo in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbD _ _ _ _ At),(YbD _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yj u msg 24=Word(n2w 0)).
{ pose proof(Yj0v w caller msg Cw Mw RegionW Path)as Z;unfold Yj in*;now rewrite<-Mem. }
assert(Zero:Yj caller msg 24=Word(n2w 0)).
{ unfold Yj in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YLy(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y6P u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base
Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yao caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YdY caller bs tx msg fence first(Yah base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(Y9b start w C W)as(d&Init&From).
pose proof(YP _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yal _ _ JK _ _ _ _ Codeq StableJ(Yn _ _ _ _ _ _ From Branch))),
<-(proj2(Yal _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiTp input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(Yn _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Ygl start deploy x).
{ destruct(range_below_output start w Ybf C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(YhpL u caller(locals u)target bs tx msg fence first hp stop base(YP _ _ C _ _ At)
(Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yeoq u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhpP u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhpQ u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg5S u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj0z input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 48)%w)x mid val hp stop
D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a ->;lia)Incl
ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YB;lia])
(conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(YhpC caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a ->;lia)
(Ygb caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
 
Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\
QJ.entry_call b(strlit "account_deployable")YDS deploy ls rt/\
evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yy v=Yy mid.
Proof.
intros Map Site Msg;destruct(YeG _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho en creation_call v)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVo en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdG u)by(exact(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Prefix))).
rewrite(proj2 Yq1)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Yq1)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YJw c)in Bind.
change(child_run YJw c creation_call z)in Guard.
destruct(Yma _ _ _ _ _ _ _ _ b c YbVw(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJw in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCL Ys6 panLang.Skip,_)=(None,_) |- _=>apply YbVv in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qci.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YDS p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->memory mid(m+n2w 48)%w=memory s(m+n2w 48)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body en ->lower<=clock s ->memory s(m+n2w 48)%w=memory en(m+n2w 48)%w.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qci.entry_body s _ _ _ _ _(YP _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbdX _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbD _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YP _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data)
(eq_trans(YbD _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&
(Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 48)%w=w2n m+48)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj11 input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 48)%w)en s packet stop
D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YB;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End QdZy.
Module QdZz.
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 Qmh QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI.
Open Scope N_scope.
Import ListNotations.
Import QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX.
Local Opaque evaluate Yh guestAst.
Import QWu QdZY QdZy.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yai sys).
Hypothesis Sources:Y9O start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcP u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YNj start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")ptr ->YXr s ptr.
Proof. intros T R N;exact(proj1(Yj0k start s ptr lower Map Sources(fun z=>Warm z ptr)T(YOk _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yai sys Yho wrapper)
(NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Ybj s msg 48=Ybj wrapper base 48.
Lemma route_low s ptr:lower<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlJM _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")msg ->YXr s msg/\low s msg) ->reached Yai sys(Yrb(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_no])Yho entry(Yrb(strlit "process_message"))last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YVo entry u p C Prefix)as(Slot& ->);apply YbS9 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpF entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7v entry u _ msg C Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybj,Yj in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last ->
(forall s m,clock last<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")m ->YXr s m) ->reached Yai sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yai sys Yho en/\Ya en(strlit "msg")msg/\Yj last msg 48=Yj en msg 48.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YOk _ _ Top _ _ At0)as At.
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho en creation_call last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVo en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdG u)by(exact(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Prefix))).
rewrite(proj2 Yq1)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Yq1)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YP _ _(proj1 Map)_ _ Inside)|rewrite(YbD _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YJw c)in Bind.
change(child_run YJw c creation_call z)in Guard.
destruct(Yma _ _ _ _ _ _ _ _ b c YbVw(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJw in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCL Ys6 panLang.Skip,_)=(None,_) |- _=>apply YbVv in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:YpF en msg)by(exists hp,fp,sp;auto).
pose proof(Yd7v en b _ msg(YP _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yj;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yai sys Ye5 s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yai sys creation_body en/\Ya en(strlit "msg")msg/\Yj s msg 48=Yj en msg 48.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YOk _ _ Top _ _ R0)as R.
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ R)|rewrite(YbD _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Ymc _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtK _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj17 _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yj;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yai sys Ycj s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Ykyz start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Ykyz start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yj en msg 48=Yj v msg 48)by(unfold Yj;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybj in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybj,Yj in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdZz.
Module Qda0.
Import Qc2z.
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
Import QT Qag QU Qca Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiB.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qaj Qav QQ QaK QaF Qaa Qac Qct Qam Qab QaM QU Qer QdF Qan Qaz Qbv Qej Qey QaB QkF Qch QvN QbQ1 QwX Qvp Qv5 Qia Qjd Qjj QmX Qjv Qet Qb2 QbW Qdw Qa7 Qb7 Qaq Qdp Qex Qfr Qi8 QbRV QbRU QtP Qca Qwm QfJ Q0u QcE3 QZK QiB QpT QXD Q6u QpE QPI QIL QcFt QSM Qlg Qqt QRv QcG3 QcG4 QwI QJp Qur QGe QcHC Q4F QcHD QbWe QJi QcHI QMy QTK QcHK QcHL QcHM QcHN Qc2y QND QcHO QcC6 QbXK QcBt QaD Qa4 QHr QcHP QlA QBL QdX QY.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Import QdE2.
Definition range_payload_catalogs {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,Yk44 start pl/\YNj start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n arr+128) /\
Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs.
Theorem range_payload_for input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YhsX eligible start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yhs0 input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekR input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9p input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(YhpB input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexl input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yga b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YQx b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh9l start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXx start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXN input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yal _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yal _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm Yoc=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj8,b)=(None,bret) ->lower+1<=clock bret ->
(Yga b bo arr pl rows n bs ws b/\YjT b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws bret/\YjT bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj8 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y2u input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkM b Yjs h ->evaluate(Ygx,h)=(None,hret) ->lower+1<=clock hret ->
(Yga b bo arr pl rows n bs ws h/\YjT h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws hret/\YjT hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjs h Ygx h).
{ change(reached(Seq Ygx YhQ)h Ygx h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y2u input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->lower+1<=clock init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(YhsG input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yexz b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo)by(intros init R;pose proof(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhs1 start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfH start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yai x ->lower+1<=clock x ->Yga b bo arr pl rows n bs ws x/\YjT x bs bo).
{ intros x Rx Tx.
exact(Yexy start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Yga b bo arr pl rows n bs ws u ->Yga b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yey6 start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yai pre ->lower+1+1<=clock pre ->YkJ bo arr pl rows n bs(fun c=>c=ws)pre ->YjT pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhs5 input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
destruct(Yqa input ctxt s0 k b(lower+1)D U P Tb Rb)as(pl' &hdr' &bo' &count' &_&Nibble&Front&Payload&_).
unfold Ya in Pl,Payload;rewrite Pl in Payload;injection Payload as<-.
pose proof Cat as((_&_&PlBs&_) &_).
exists bo,arr,pl,rows,n,bs,ws,bo;split;[destruct(OriginBeaconDispatchWorld.beacon_payload_world input ctxt s0 k b(lower+1)pl D U P Rb Tb Pl)as(? & ? & ? &O);exact O|].
split;[exact Wc|split;[lia|split;[exact JB|split;[exact Nibble|split;[exact Front|lia]]]]].
Qed.
Theorem range_payload_package input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yhp start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros D start U P Res.
refine(range_payload_for input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTL input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQv YkW sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhiA input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qda0.
Module Qda1.
Import QlM QdA Qfu QiY QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 QAc QBJ Qzp Qd9 Qbw QDG QB7 QbX Qbt QzF Qmt QcH QEt Qaa.
Import QaM Q2J Qzz QaCr QaCs QpN Quk Q50 Qhm Qe8.
Import Qvu Qbz QPV QEx Qch Qc8 QaI Qap Qcz Qab Qan Qao Qai QaQ Qaj Qav QjG Qiz QcoD Qo9 Qw3 Qdg Qdm Qaw QC0 Qkr Qeb QayM Qfw QFL QxN QbP QjF Qag QbF QiG QQw QaX QaN QQ QiV QdJ Qfn QmT Qbr QuT QJ Qc0 QN Qae Qbo Qbf QtD Qad QrL QA9 QYi Qb33 QQO QhQ Q7B QqS QT0 Qmi QaR QdB QcGF QcGN QcGH Qac Qdz QKZ QaD QcGB QcGE QcGA QcGO QZi Qb3o QTJ QbQT Qah QcGP QcGr QOm QZ QY QU Qtn QcGD.
Import panSem.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import QDp Qb3P Qaj QiI QM4 QUu QcGs QDD Qaz.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf Qm1 Qla Qas Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe QHr Quk Qw3 Qgo QbT QcoF QcoE QwJ QagX QCR QiL QRv QcoG QGy QdE2 Qda0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yi guestFn_account_deployable).
 
Definition YlJy(start s:S)(a:word 64):Prop:=
(forall pl,Yk44 start pl ->w2n pl<=w2n a) /\ 88<=w2n a/\
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n a+24<=w2n bs).
Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),Yk44 start pl/\ (Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\
(w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n log+YJ<=w2n arr+128/\w2n arr+128<=floor) /\
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\
w2n msg+176<=w2n packet/\
YCe mid bs tx log msg fence first(Yah base packet stop) /\
Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yah base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Origin|].
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yeor s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(YhpM s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold Ybt in*;now rewrite Gl|].
split;[apply(YhpH s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yj in*;now rewrite Mem|].
split;[apply(YII s t msg);[unfold Yj;now rewrite Mem|exact Loc]|].
exact(Yg5S s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
 
Lemma range_below_output {F}(start en:state 64 F)p:code start=Yh ->Yfc Yh2 Y1N Yvc p=false ->reached QG.entry_call start p en ->Ygl start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Yn9(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry Yh2 creation_child_mark before_creation)(functions guestAst)=true/\
Yfc Yh2 creation_child_mark before_creation QG.entry_call=true/\
Yfc Yh2 creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start creation_body en ->Ygl start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YDS deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\forall a,YlJy start caller a ->memory mid a=memory caller a.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qav.Yae _ _ _ D)as B.
destruct(Yj0u start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YP _ _ C _ _ W)as Cw.
pose proof(YaE _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbdX _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YIt start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yj w msg 24=Word ptr)by(unfold Yj;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj0t w caller msg ptr Cw Mw(Y0i u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Origin&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:YpF u msg).
{ apply(Ybdn start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y0i u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YK8 w caller YdG hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(Yz9 key(Reflected key In)w caller YdG hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yo in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbD _ _ _ _ At),(YbD _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yj u msg 24=Word(n2w 0)).
{ pose proof(Yj0v w caller msg Cw Mw RegionW Path)as Z;unfold Yj in*;now rewrite<-Mem. }
assert(Zero:Yj caller msg 24=Word(n2w 0)).
{ unfold Yj in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YLy(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y6P u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base
Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yao caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YdY caller bs tx msg fence first(Yah base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(Y9b start w C W)as(d&Init&From).
pose proof(YP _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yal _ _ JK _ _ _ _ Codeq StableJ(Yn _ _ _ _ _ _ From Branch))),
<-(proj2(Yal _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiTp input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(Yn _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Ygl start deploy x).
{ destruct(range_below_output start w Ybf C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(YhpL u caller(locals u)target bs tx msg fence first hp stop base(YP _ _ C _ _ At)
(Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yeoq u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhpP u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhpQ u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg5S u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
pose proof Regs as(? & ? & ? & ? &_&_&_&BX&XF&FM&_&_&Bkey&_).
destruct(Yj0z input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(YlJy start caller)x mid val hp stop
D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a(L&_);exact(L pl Origin))Incl
ltac:(intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia])
(conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(YhpC caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a(_&_&H);specialize(H bs Bkey);lia)
(Ygb caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact Keep].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[exact Origin|].
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
 
Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\
QJ.entry_call b(strlit "account_deployable")YDS deploy ls rt/\
evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yy v=Yy mid.
Proof.
intros Map Site Msg;destruct(YeG _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho en creation_call v)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVo en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdG u)by(exact(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Prefix))).
rewrite(proj2 Yq1)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Yq1)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YJw c)in Bind.
change(child_run YJw c creation_call z)in Guard.
destruct(Yma _ _ _ _ _ _ _ _ b c YbVw(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJw in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCL Ys6 panLang.Skip,_)=(None,_) |- _=>apply YbVv in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qci.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YDS p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->forall a,YlJy start s a ->memory mid a=memory s a.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body en ->lower<=clock s ->forall a,YlJy start en a ->memory s a=memory en a.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qci.entry_body s _ _ _ _ _(YP _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbdX _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbD _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YP _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data)
(eq_trans(YbD _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin&
(Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_&Bkey&_).
refine(Yj11 input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(YlJy start en)en s packet stop
D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg).
- intros a(L&_);exact(L pl Origin).
- intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia].
- intros a(_&_&H);specialize(H bs Bkey);lia.
- intros a(_&_&H);specialize(H bs Bkey);lia.
Qed.
End Qda1.
Module Qda2.
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 Qmh QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI.
Open Scope N_scope.
Import ListNotations.
Import QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX.
Local Opaque evaluate Yh guestAst.
Import QWu QdZY Qda1.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yai sys).
Hypothesis Sources:Y9O start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcP u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YNj start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")ptr ->YXr s ptr.
Proof. intros T R N;exact(proj1(Yj0k start s ptr lower Map Sources(fun z=>Warm z ptr)T(YOk _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yai sys Yho wrapper)
(NameWrap:Ya wrapper(strlit "msg")base).
Context(a:word 64) (Bound:w2n a+8<=w2n base+176)
(Band:forall q u,reached Yai sys q u ->YlJy start u a).
Definition low(s:S)msg:=msg=base/\memory s a=memory wrapper a.
Lemma route_low s ptr:lower<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlJM _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")msg ->YXr s msg/\low s msg) ->reached Yai sys(Yrb(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_no])Yho entry(Yrb(strlit "process_message"))last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YVo entry u p C Prefix)as(Slot& ->);apply YbS9 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpF entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7v entry u _ msg C Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Keep.
unfold low in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last ->
(forall s m,clock last<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")m ->YXr s m) ->reached Yai sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yai sys Yho en/\Ya en(strlit "msg")msg/\memory last a=memory en a.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YOk _ _ Top _ _ At0)as At.
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho en creation_call last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVo en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdG u)by(exact(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Prefix))).
rewrite(proj2 Yq1)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Yq1)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YP _ _(proj1 Map)_ _ Inside)|rewrite(YbD _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YJw c)in Bind.
change(child_run YJw c creation_call z)in Guard.
destruct(Yma _ _ _ _ _ _ _ _ b c YbVw(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJw in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCL Ys6 panLang.Skip,_)=(None,_) |- _=>apply YbVv in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:YpF en msg)by(exists hp,fp,sp;auto).
pose proof(route_low en msg ltac:(lia)At0 Me)as Gas.
pose proof(Yd7v en b _ msg(YP _ _(proj1 Map)_ _ At)Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
specialize(Keep a(Band _ _(Yn _ _ _ _ _ _ At0(YdJ _ _ _ _ _ Prefix)))).
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yai sys Ye5 s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yai sys creation_body en/\Ya en(strlit "msg")msg/\memory s a=memory en a.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YOk _ _ Top _ _ R0)as R.
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ R)|rewrite(YbD _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Ymc _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtK _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj17 _ _ _ Path)Time a(Band _ _ R0))as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
exact Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yai sys Ycj s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Ykyz start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Ykyz start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Transfer).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:memory en a=memory v a)by(now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Transfer.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End Qda2.
Module Qda3.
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
Import QMt Qb2 QT Qca Qai QJ QeT Qaa QN QG Qlg.
Import words.
Import Q7d Qahn QqW Qsh Qlg Qany Qane Qu7 QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qca Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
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
Import QkQ QkF QmO Qul Qvp Qjd Qte QuH Qb5i Qzu QPI Qet QjB Qch Qjv Qjj QxT Qv5 Qia Qwm QjE QwX Qqu QvN QmX Qt3 Qh9 Q66 QCj QqZ Qcdk QQN QCR QOe.
Import QcJa QcJT Qcdu Qcdm Qyb.
Import Qi4 QHo Q0J QrN QgS Qv7 Q4a Qco0 Qco1 Qco2 Qco3 Qwn Qco4 Qco5 Qkv Qcnz Q33 Qco6 QGy QHp.
Import QcYa QbK QpG QON Qfo.
Import QaA Qey QfL QiE Qb5 Qhr Qdz QhU QaJ FrameIterationWork Qba QoG Qa1 Qcg Qcr Qej Qer QdF QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 QkG Qct QaR Qcu.
Import QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW QKC Qoq QJd QsJ QvZ Qdt Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ QdX Qlc QMv QbF QdY QcZJ QbV QcVK QtC QZe QeN QjT Qcv Qiq QoR Qwf Qlz QrJ Qm4 Qid QrC.
Import BBCopy.
Import QeZ Qr6 Qln QuZ QrA QjD QfP QgR Qbx QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw QcM Qkq QkO Qwb Qv0 Qwi QuI Quv Qup Qus QBT Qanx Q5j Q6R Qie Qj3 QkN QcN QhQ QMu Q9w Qgo Qcd8.
Import QRI QLK QbXK QcBt Qc2z QbWe QcdD QJp QpT Qur Qb7 QcHI QWS QpE Qqt QXD Qaz QcHL QcHP QSM Qlg Q81 Q62 Qc2y Q4F QGe QcHD QlA Qcdv QiB QHr Qzw Qcdz Qcdy QXW Qcb QaiD Q7C QcC6 QUW QmU QT9 QcoJ Q5F Q6S QcoK QcoL QcoM QkI.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qmm QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbv QaZ QaT Qaj Qav QaB.
Import QgG.
Import Qcz.
Import QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QWW QWK Q0l QNl Q1v Q0W Qii Q1M QWh QeR QvV Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qlo QgF Qbq QaP Qud QT Qag QU Qca Qan QQ Qaf QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QoY Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qn7 Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qce3 QnM Qqw QLD Qnp QeE QZ3 QaK QaF QwI QcoQ Qb1N QBL QfJ QND QcoR Q1C QRp Qcov Qu2 Qtt Qcop Qc5Z QcpJ Qj6 QTZ QRv QMX Qxt Qex QMy Qdw QIL QGR QoO QNx Qc2 QbW Qq9 Qmr Qd9 QTK.
Import QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QjR Qc2 QD3 QvV Qud QGR Qvi Q2Y Qcot Qcu9 QcuB QcsJ QcH4 Qdt QaiD QLL Qc5Z QcuF QdDl QdDn QdDo QdDp QdDz Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qcq QOc QEU Qmw QJ Qav QaM Qai Qem QaL QQ QG QN QT Qaf Qab Qcw Qau Qdu Qbv Qd7 QaS Qru Qk2 QNh QkS.
Import QcoY Qtz Q5E Qcgk Qcu2 Q62 QBL QfJ QcoR QRp Qcov QcpI.
Import Qca QcuG QND QaH Qac Qad QaI QgT Ql7 Qcp QY QU Qbh QjS QeQ Qa3 Qank QbOb QaQ QbOc Qa9 Qbd QbQ Qb1 QnF Qib Qas Qae QanV Qu7 Qane QanX Qjv QbOd QdE0 QdE3.
Import QiB Qcoy QwI Qcow Qb2 Qex QgV Qck QbN Qaq QZ Qan QdD Qcz QlU ProtectedGlobal Q4u Qag Qjg Qii.
Import QcoQ Qb1N Qc2x Qc2b Qc2k.
Import SiteTracker QcpJ Qtt Q1C Qq9.
Import QW9 QUN QBE Qu2 Qj6 QuA QTK Qlg QdE4 QdE5 QdE6 QdDj Qcoo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition low_kept(start:S)(cell:word 64)(b u:S):=forall a,Yk4C start a ->w2n a<=w2n cell+16 ->memory u a=memory b a.
Definition low_count(start b u:S)bo arr pl rows n bs cell:=count_state start u bo arr pl rows n bs cell/\low_kept start cell b u.
 
Definition beacon_low_words(start:S)lower:=forall b sys v z cell,reached QG.entry_call start YaV b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->YyB YkW b sys ->reached YaV b sysbody sys ->evaluate(sysbody,sys)=(Some(panSem.Return v),z) ->lower<=clock z ->low_kept start cell b z.
Definition transaction_low_words(start:S)lower:=forall bo arr pl rows n bs cell en last v,YJY start bo arr pl rows n bs cell ->reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return v),last) ->lower<=clock last ->count_state start en bo arr pl rows n bs cell ->low_kept start cell en last.
Definition beacon_entered(b:S)lower:=exists sys,reached YaV b sysbody sys/\lower<=clock sys.
Lemma low_kept_trans(start b s t:S)cell:low_kept start cell b s ->low_kept start cell s t ->low_kept start cell b t.
Proof. intros A B a L W;exact(eq_trans(B a L W)(A a L W)). Qed.
Lemma low_spot_88(start:S)a:YdN start a ->88<=w2n a.
Proof. intros(L&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia. Qed.
Section Steps.
Variables(start:S)(bo arr pl rows:word 64)(n:word 64)(bs cell:word 64)(b:S).
Hypothesis CellBs:w2n cell+24<=w2n bs.
Hypothesis BlockLow:w2n bs+80<=w2n bo.
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Local Abbreviation W s:=(count_state start s bo arr pl rows n bs cell).
Local Abbreviation V s:=(low_count start b s bo arr pl rows n bs cell).
Lemma low_count_step s t:(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->V s ->W t ->V t.
Proof.
intros K(_&L)Wt;split;[exact Wt|];intros a Spot Le.
pose proof(low_spot_88 start a(proj1 Spot)).
rewrite(K a ltac:(lia)ltac:(lia));exact(L a Spot Le).
Qed.
Lemma low_count_frame s t:mapped s ->Yl t=Yl s ->V s ->V t.
Proof.
intros M E Vs;refine(low_count_step s t _ Vs(count_frame start bo arr pl rows n bs cell BlockLow KeyLo s t M E(proj1 Vs))).
intros a _ _;exact(f_equal(fun u:S=>memory u a)E).
Qed.
Lemma low_count_ancestor s t:mapped s ->evaluate(Ys8,s)=(None,t) ->V s ->V t.
Proof.
intros M Run Vs;refine(low_count_step s t _ Vs(Yj4t start bo arr pl rows n bs cell BlockLow KeyLo s t M Run(proj1 Vs))).
destruct(Yj4q start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(hp&H&Lim&Room&Low&Bs).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yi guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
intros a _ Hi;exact(proj2(YXs en last bs(n2w 1)a v AtBs Offset Fit ltac:(left;lia)Body)).
Qed.
Lemma low_count_balance_index s t:mapped s ->evaluate(YNq,s)=(None,t) ->V s ->V t.
Proof.
intros M Run Vs;refine(low_count_step s t _ Vs(Yj4s start bo arr pl rows n bs cell BlockLow KeyLo s t M Run(proj1 Vs))).
change YNq with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
reflexivity.
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YD QG.entry_call start lower.
Hypothesis Saved:YC QG.entry_call start lower.
Lemma low_count_fresh s t:lower<=clock t ->reached QG.entry_call start Qc2.fresh_tx_call s ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->V s ->V t.
Proof.
intros Cut At Run Vs;refine(low_count_step s t _ Vs(Yj4u start bo arr pl rows n bs cell BlockLow KeyLo lower Mapped Base Paired Saved s t Cut At Run(proj1 Vs))).
destruct(Yj4q start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(q&Hq&_&Room&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YtW start s t lower Mapped Base At Paired Saved ltac:(lia)Run)as(hp&H&_&_&_&_&Keep).
unfold Yo in H,Hq;rewrite H in Hq;injection Hq as<-.
intros a Lo Hi;exact(Keep a Lo ltac:(lia)).
Qed.
Lemma low_count_decoder s t v:lower<=clock t ->reached QG.entry_call start Ynh s ->evaluate(Ynh,s)=(Some(panSem.Return v),t) ->V s ->V t.
Proof.
intros Cut At Run Vs;refine(low_count_step s t _ Vs(Yj4v start bo arr pl rows n bs cell BlockLow KeyLo lower Mapped Base Paired Saved s t v Cut At Run(proj1 Vs))).
destruct(Yj4q start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(hp&H&_&Room&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeCP start s t lower v hp Mapped Base Paired Saved ltac:(lia)At H ltac:(lia)Run)as(_&_&_&_&Words&_).
intros a Lo Hi;exact(Words a Lo ltac:(lia)).
Qed.
Lemma low_count_transactions s t:
(forall en last v,reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return v),last) ->lower<=clock last ->V en ->V last) ->reached QG.entry_call start Yek s ->evaluate(Yek,s)=(None,t) ->lower<=clock t ->V s ->V t.
Proof.
intros Tx At Run Cut C.
set(inv:=fun u:S=>mapped u/\V u).
assert(Frame:forall u v,Yl v=Yl u ->inv u ->inv v).
{ intros u v Eq(Mu&Cu);split;[change(mapped(Yl v));now rewrite Eq|exact(low_count_frame u v Mu Eq Cu)]. }
assert(Decode:forall u v ret,reached QG.entry_call start Ynh u ->evaluate(Ynh,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YQ _ _ _ _ Eval Mu)|exact(low_count_decoder u v ret Time Site Eval Cu)]. }
assert(Body:forall u v ret,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YQ _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time Cu)]. }
exact(proj2(YeCM inv Frame start lower Decode Body s t Mapped At Run Cut(conj(path_mapped _ _ _ _ Mapped At)C))).
Qed.
End Steps.
Section Block.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let root:=QG.entry_call.
Let lower:=high+1.
Hypothesis U0:YD root start high.
Hypothesis P0:YC root start high.
Hypothesis Seeds:YbY start high.
Hypothesis Txs:YfQ start lower.
Hypothesis BeaconLow:beacon_low_words start lower.
Hypothesis TxLow:transaction_low_words start lower.
Local Lemma M:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)). Qed.
Local Lemma U:YD root start lower.
Proof. intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(unfold lower in Time;lia)A0). Qed.
Local Lemma P:YC root start lower.
Proof. intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(unfold lower in Time;lia)X Y). Qed.
Local Lemma Systems:YmZ start lower.
Proof. exact(Yy1 input ctxt s0 k high D U0 P0 Seeds). Qed.
 
Lemma beacon_return b ret cell:reached root start YaV b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->evaluate(Yj8,b)=(None,ret) ->lower<=clock ret ->beacon_entered b lower/\low_kept start cell b ret.
Proof.
intros Rb Ws Run Time.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&_&Eq).
assert(Fn:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(rewrite Eq in Time;exact Time).
pose proof(evaluate_clock _ _ _ _ Body)as Tick.
set(sys:=set_locals ls(dec_clock b))in*.
assert(Rs:reached YaV b sysbody sys).
{ assert(Rc:reached YaV b Yj8 b)by(change YaV with(Seq Yj8 YoZ);eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite(proj2 beacon_call_shape)in Rc;eapply reached_child;[exact Rc|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look(YkH _ _ _ _ Run))). }
split;[exists sys;exact(conj Rs(N.le_trans _ _ _ Tm Tick))|].
intros a Spot Le;rewrite Eq;change(memory mid a=memory b a).
exact(BeaconLow b sys rv mid cell Rb Ws ltac:(exists vs,sysbody,ls,rt;exact(conj Vals(conj Look eq_refl)))Rs Body Tm a Spot Le).
Qed.
Lemma witness_room b cell bs:reached root start YaV b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->beacon_entered b lower ->w2n cell+128<=w2n bs/\Yk4A start(w2n cell+40).
Proof.
intros Rb Ws Bs(sys&Rs&Time).
destruct(Yk4D input ctxt s0 k b sys lower D U P Rb Rs Time)as(w&bs1&lo&hi&Ws1&Bs1&Room&_).
rewrite Ws in Ws1;injection Ws1 as<-;rewrite Bs in Bs1;injection Bs1 as<-.
split;[exact Room|].
intros b1 w1 Rb1 Ww;pose proof(YfH start b b1(proj1 M)Rb Rb1)as<-.
rewrite Ws in Ww;injection Ww as<-;lia.
Qed.
 
Lemma history_entry_low b h hargs ls rt vs:reached root start YaV b ->QUW.history_cache_origin b h hargs ->reached root start Yjs h ->extra.OPT_MMAP(eval h)hargs=Some vs ->lookup_code(panSem.code h)(strlit "process_unchecked_system_transaction")vs=Some(sysbody,(ls,rt)) ->clock h<>0 ->forall v z,evaluate(sysbody,set_locals ls(dec_clock h))=(Some(panSem.Return v),z) ->lower<=clock z ->let sys:=set_locals ls(dec_clock h)in
reached root start sysbody sys/\beacon_entered b lower/\exists bo arr pl rows n bs cell,Yk3E s0 k b bo arr pl rows n bs cell/\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
low_count start b sys bo arr pl rows n bs cell/\low_count start b z bo arr pl rows n bs cell.
Proof.
intros Rb Origin Rh Vals Look Fuel v z Run Cut sys.
destruct(Yi0R input ctxt s0 k lower D U P Systems b h hargs ls rt vs Rb Origin Rh Vals Look Fuel v z Run Cut)as(Rs&bo&arr&pl&rows&n&bs&cell&Facts&Cs&Cz).
pose proof Facts as(_&Places&_).
pose proof Places as(b1&Rb1&_&Ws&Bs&_).
pose proof(YfH start b b1(proj1 M)Rb Rb1)as<-.
pose proof Origin as(_&_&z0&RunB&Thz&Fr).
pose proof(evaluate_clock _ _ _ _ Run)as Tick.
destruct(beacon_return b z0 cell Rb Ws RunB ltac:(change(clock z<=clock h-1)in Tick;lia))as(Entered&LowB).
destruct(witness_room b cell bs Rb Ws Bs Entered)as(Room&Top).
assert(LowS:low_kept start cell b sys).
{ intros a Spot Le;change(memory h a=memory b a).
exact(eq_trans(f_equal(fun u:S=>memory u a)Fr)(LowB a Spot Le)). }
split;[exact Rs|split;[exact Entered|]].
exists bo,arr,pl,rows,n,bs,cell;split;[exact Facts|split;[exact Ws|split;[exact Bs|split;[exact(conj Cs LowS)|split;[exact Cz|]]]]].
refine(low_kept_trans start b sys z cell LowS _).
intros a Spot Le.
exact(Yk4B input ctxt s0 k high D U0 P0 Seeds(Yk48 input ctxt s0 k high D U0 P0 Seeds)bo arr pl rows n bs cell sys z v Places Rs Run Cut(proj1 Cs)(w2n cell+40)ltac:(lia)Top a(proj1 Spot)ltac:(lia)).
Qed.
End Block.
End Qda3.
Module Qda4.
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
Import QMt Qb2 QT Qca Qai QJ QeT Qaa QN QG Qlg.
Import words.
Import Q7d Qahn QqW Qsh Qlg Qany Qane Qu7 QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qca Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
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
Import QkQ QkF QmO Qul Qvp Qjd Qte QuH Qb5i Qzu QPI Qet QjB Qch Qjv Qjj QxT Qv5 Qia Qwm QjE QwX Qqu QvN QmX Qt3 Qh9 Q66 QCj QqZ Qcdk QQN QCR QOe.
Import QcJa QcJT Qcdu Qcdm Qyb.
Import Qi4 QHo Q0J QrN QgS Qv7 Q4a Qco0 Qco1 Qco2 Qco3 Qwn Qco4 Qco5 Qkv Qcnz Q33 Qco6 QGy QHp.
Import QcYa QbK QpG QON Qfo.
Import QaA Qey QfL QiE Qb5 Qhr Qdz QhU QaJ FrameIterationWork Qba QoG Qa1 Qcg Qcr Qej Qer QdF QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 QkG Qct QaR Qcu.
Import QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW QKC Qoq QJd QsJ QvZ Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ QdX Qlc QMv QbF QdY QcZJ QbV QcVK QtC QZe QeN QjT Qcv Qiq QoR Qwf Qlz QrJ Qm4 Qid QrC.
Import BBCopy.
Import QeZ Qr6 Qln QuZ QrA QjD QfP QgR Qbx QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw QcM Qkq QkO Qwb Qv0 Qwi QuI Quv Qup Qus QBT Qanx Q5j Q6R Qie Qj3 QkN QcN QhQ QMu Q9w Qgo Qcd8.
Import QRI QLK QbXK QcBt Qc2z QTZ QbWe QcdD QJp QpT Qur QIL Qb7 QcHI QWS QMy QpE QoO Qqt QXD Qaz QcHL QcHP QSM Qlg Q81 Q62 Qc2y Q4F QGe QcHD QlA Qcdv QiB QHr Qzw Qcdz Qcdy QXW Qcb Q7C QcC6 QUW QmU QT9 QcoJ Q5F Q6S QTK QNx QcoK QcoL QcoM QkI.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qmm QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbv QaZ QaT Qaj Qav QaB.
Import QgG.
Import Qcz.
Import QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QWW QWK Q0l QNl Q1v Q0W Qii Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QoY Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qn7 Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qce3 QnM Qqw QLD Qnp QeE QZ3 QaK QaF QwI QcoQ Qb1N QBL QfJ QND QcoR Q1C QRp Qcov Qu2 Qtt Qcop Qj6 Qcu9 QcuB QcsJ QcH4 Qdt QaiD QLL Qc5Z Qcu2 QcuF QcuG QdDl QdDn QdDo QdDp QdDz.
Import QdDo.TopKept QdDp.TopOpusRangeRequestReturn.
Import QbXK QcBt Qc2z QJi QbWe QMu Qdw Qc33 QcoJ Q6S QN6 QcI Qqw Qb9 Qcj QaZ QaV Q64 Qc28 QaD0 QbN Qav Qlg Qca QND.
Import QdDo QdEF QdEG QdEJ QdE6 Qda3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
 
Theorem beacon_low_words_hold input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->beacon_low_words start(high+1).
Proof.
intros D start U0 P0 Seeds b sys rv fin cell Rb Wn Entry Site Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(U:YD QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call E0 Time A0;exact(U0 p st f args bd ls sh Full R Call E0 ltac:(lia)A0). }
assert(P:YC QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Site)as Root.
assert(Tsys:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Tb:high+1<=clock b)by exact(N.le_trans _ _ _ Tsys(YaE _ _ _ _ Site)).
destruct(Yhp5 input ctxt s0 k b sys(high+1)D Rb Site Tsys U P)as(bo&arr&pl&rows&n&bs&ws&Ws&Pl&Sw&Low&Cat).
rewrite Wn in Ws;injection Ws as<-.
destruct(YhTZ input ctxt s0 k b sys(high+1)bo arr pl rows n bs cell D Rb Pl Root Entry Tsys U P Cat Sw Low)as(_&Frame&_).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YyU b sys bo arr pl rows n bs cell Mb Frame Cat)as Prior.
pose proof(proj1(proj1 Prior))as Bs.
assert(Gs:globals sys=globals b)by exact(f_equal(fun st:state 64 HostMemory.HostMemory=>globals st)Frame).
assert(Ready:system_entry_ready start sys).
{ destruct(Yj1U input ctxt s0 k sys(high+1)D U P Root Tsys)as(b1&first&B1&F1&Fr1&Rd&_).
pose proof(YfH start b b1(proj1 M)Rb B1)as<-.
destruct Rd as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&Ent1&Key1&Fit1&Same1).
assert(Eq:Yl sys=Yl first)by exact(eq_trans Frame(eq_sym Fr1)).
exists bo1,arr1,pl1,rows1,n1,bs1,c1.
split;[exact(YyU first sys bo1 arr1 pl1 rows1 n1 bs1 c1(path_mapped _ _ _ _ Mb F1)Eq Cat1)|].
split;[|exact(conj Key1(conj Fit1 Same1))].
change(YdW start(Yl sys)bs1 arr1);rewrite Eq;exact Ent1. }
destruct(Yj1g input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys Ready)as(_&Seed&Index).
pose proof(Index bs Bs)as Link.
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct Ready as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&_&Key1&_).
pose proof(proj1(proj1 Cat1))as Bs1;rewrite Bs in Bs1;injection Bs1 as<-;exact Key1. }
assert(Bsb:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by exact(proj1(proj1 Cat)).
assert(Cache:YdW start sys bs arr).
{ change(YdW start(Yl sys)bs arr);rewrite Frame.
exact(YiOH input ctxt s0 k b sys(high+1)bs arr D U P Rb Site Tsys Bsb). }
pose proof(Yk4i input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys)as Miss.
destruct(QMt.placed_cache_at_beacon input ctxt s0 k sys(high+1)D Root Tsys U P)as(b0&hp&w0&bs0&bo0&item&At0&_&H&_&Bs0&Early&_&Held&_).
pose proof(YfH start b b0(proj1 M)Rb At0)as<-.
rewrite Bsb in Bs0;injection Bs0 as<-.
pose proof Held as(W0& (_&Ptr0) &_&Above&R0).
rewrite Wn in W0;injection W0 as<-.
assert(Live:forall w q,YaC sys w q ->q=item).
{ intros w q L;change(YaC(Yl sys)w q)in L;rewrite Frame in L;change(YaC b w q)in L.
destruct L as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
rewrite Wn in W;injection W as<-.
refine(Ya8 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
rewrite Ptr0 in Ptr;now injection Ptr. }
destruct(Yk4D input ctxt s0 k b sys(high+1)D U P Rb Site Tsys)as(w1&bs1&_&_&W1&Bs1&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Bsb in Bs1;injection Bs1 as<-.
set(top:=w2n cell+40).
assert(TopBs:top<=w2n bs)by(unfold top;lia).
assert(TopSys:Yk3K sys top)by(intros w q L;rewrite(Live w q L);unfold top;lia).
assert(TopWs:forall w,FLOOKUP(globals sys)(strlit "ws")=Some(ValWord w) ->top<=w2n w+40).
{ intros w Now;rewrite Gs,Wn in Now;injection Now as<-;unfold top;lia. }
assert(Order:forall key,FLOOKUP(globals sys)YbC=Some(ValWord key) ->forall w q,YaC sys w q ->YiK bs key q).
{ intros key _ w q L c len Seg;rewrite(Live w q L)in Seg;left;exact(Early c len Seg). }
pose proof(Yk4h input ctxt s0 k b sys fin high bs pl rows n bo arr cell rv top
D Rb Pl Site U0 P0 Cut Run TopBs TopSys Prior Cache KeyLo Low Miss Seeds Link Seed Order)as Kept.
destruct(YXx start b(high+1)M(Yae _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&_).
destruct(YXN input ctxt s0 k(high+1)D U P before Rbefore
ltac:(pose proof(YaE _ _ _ _ ToB);lia))as(be&hpe&Be&_).
rewrite Be in BeB.
pose proof(YhTL input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB)as Room.
pose proof(YgQv YkW sys input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)as Band.
destruct(Yk4k top input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)TopBs TopWs)as(_&_& (_&Join&_& (en&mark&Seen&Inc&Words)) &_).
pose proof(YP _ _(proj1 M)_ _ Root)as Csys.
assert(After:forall e,reached sysbody sys Yfb e ->forall a,w2n YG<=w2n a ->Ybc start a ->w2n a+24<=top ->memory fin a=memory e a).
{ destruct Join as(e1&m1&last&packet&tx&log&buf&dir&floor&msg&fence&tab&stop&Seen1&Out&Inc1&Mark&Exit&Geo&_&Pk&_).
pose proof(YGo sys e1 en Csys Seen1 Seen)as ->.
rewrite Inc in Inc1;injection Inc1 as<-.
intros e At a Sa Na Fa.
pose proof(YGo sys e en Csys At Seen)as ->.
assert(Visit:reached sysbody sys YoN mark)by(eapply reached_child;[exact Seen|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(YhL _ _ _ _ Inc);exact Out).
assert(Ends:high+1<=clock last).
{ pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Mark in T;cbn[snd]in T;exact(N.le_trans _ _ _ Cut T). }
refine(eq_trans(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Exit:memory fin a=memory last a)_).
refine(eq_trans _(Words a(or_intror(conj Fa(conj Sa Na))))).
refine(YhRW start mark last(high+1)packet a rv M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Root Visit)OutM _ Ends Mark).
pose proof Prior as(_& (_&_&_&_&_&_&_&_&_&_&_&_&_&BoArr&_) &_);lia. }
intros a(Spot&_)Aw.
refine(eq_trans _(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Frame:memory sys a=memory b a)).
refine(Yk3v input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell rv top
D Rb Pl Root Site U P Cut Run Prior KeyLo Kept(ex_intro _ en Seen)After a Spot ltac:(unfold top;lia)ltac:(unfold top in TopBs;lia)).
Qed.
End Qda4.
Module Qda5.
Import Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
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
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import Qde QgC Qey QbO QbV Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU Qar.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu Qau Qcw QcM Qlw QoU Qh8 Qk9 QdE QkJ QaJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QbK QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh QJ Qac Qil Qb4 QmL Qct Qaa Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qaj Qta QQ Qai Que QN QjE QG QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR.
Import panSem.
Import Qyy Qch Qmq Qpe Qek Qel Qe4 Qim QhT Qc8 Qaj QQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QAC QuA Qcu0 Qd0n QdB QaR QcN Qaq.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import QgK QeH Qag Qav QaJ QaT Qaj Qc4 Qdx Qmp QaD Qb7 Qbi QbBn QcJv QQ Qc9 Qaf QJ QaI QN QG Qaz Qbv QbBm Qad Qte.
 
Definition YlJz(owns:word 64->N->Prop)(bs b:word 64)(len:N):Prop:=owns b len \/(88<=w2n b/\24<=len/\w2n b+len<=w2n bs+80).
Lemma YlK0 {F}(s:state 64 F)bs tx msg fence first owns:owns(n2w 88:word 64)(w2n bs+80-88) ->Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first(YlJz owns bs).
Proof.
intros Area(hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|(Lo0&Wd&Hi)]Piece;[exact(Away b len c k Owner Piece)|].
pose proof(Away _ _ c k Area Piece)as Gap.
unfold YV in*;change(w2n(n2w 88:word 64))with 88 in Gap;destruct Gap;[left;lia|right;lia].
- intros b len[O|(Lo0&Wd&Hi)];[exact(Bounds b len O)|pose proof(Bounds _ _ Area)as(_&_&End);change(w2n(n2w 88:word 64))with 88 in End;lia].
Qed.
Lemma YlK1 k owns bs key:Yb6 k owns key ->Yb6 k(YlJz owns bs)key.
Proof. intros(Fit&Own);split;[exact Fit|intros a Q;destruct(Own a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]]. Qed.
Example driver_after_init_checked:Yfc Yd4 YeYX YeYW driver=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YlK2 input ctxt s0 k(s:state 64 HostMemory.HostMemory)bs log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n(YE bs)+64<=w2n log.
Proof.
intros D start Site Bs Jn.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init driver_after_init_checked Site)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(YAU start st M(Yae _ _ _ D)Visit)as(buf&log0&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
destruct journal_globals_fixed as[J0 _];destruct J0 as[Stable All].
rewrite(proj2(Yal _ _ All _ _ _ _ Cs Stable From)),J in Jn;injection Jn as<-;exact Pre.
Qed.
Theorem YlK3 input ctxt s0 k c(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start c ->YC QG.entry_call start c ->YbY start c ->YqL start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~YnR s ->Yra s c ->exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
forall W:word 64->N->Prop,(forall b len,W b len ->YdN start b/\88<=w2n b/\24<=len/\w2n b+len<=w2n bs) ->YfM W s ->forall x,Qbx.driver_prefix s x ->Yam Yap x=true ->c<clock x ->forall b len a,W b len ->YB b len a ->memory x a=memory s a.
Proof.
intros D start U P Seeds Heads At Low Open Meter.
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
pose proof H10 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
exists bs;split;[exact Bs|];intros W Reg ClearW.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88))by(apply H6;left;left;right;right;right;right;right;auto).
assert(KeyBo:w2n(YE bs)+64<=w2n log+QaD.YJ).
{ pose proof(proj1(H9 _(Qcg.YaxJ s)))as Jn;change(FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))in Jn.
pose proof(YlK2 input ctxt s0 k s bs log D At Bs Jn);lia. }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
destruct Init as((Heap&Links) &Placed).
pose proof(YTI s c(fun s:state 64 HostMemory.HostMemory=>(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first(YlJz owns bs)packet(w2n stop-w2n packet) /\Yax s) /\Ycl s)Meter)as Fuel.
refine(YjLV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(YlJz owns bs)sel W input ctxt s0 k s c
D U P Seeds Code At H1 H2 H3 H4 H5 _ H7 H8 H9(YlK0 s bs tx msg fence first owns Area H10)_ H12 H13 H14 H15(or_introl H16)H17 _ H19
Fuel Nib Under _ _ Cover ClearSel _ Sizes KeyBo _ ClearW).
- intros x len M;left;exact(H6 x len M).
- intros key K;exact(YlK1 20 owns bs key(H11 key K)).
- intros ev Ev;destruct(H18 ev Ev)as(cu&ta&A1&A2&A3&A4);exists cu,ta;exact(conj A1(conj A2(conj A3(YlK1 20 owns bs ta A4)))).
- intros b len M;left;exact(SubR b len M).
- exact(conj(conj(conj(YlK0 s bs tx msg fence first owns Area(proj1 Heap))(proj2 Heap))Links)Placed).
- intros p len M;left;exact(Incl p len M).
- intros b len M;destruct(Reg b len M)as(R1&R2&R3&R4);split;[right;repeat split;[exact R2|exact R3|lia]|split;[exact R3|right;exact(conj R1 R4)]].
Qed.
End Qda5.
Module Qda6.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d QfU QBM Qdy QfF QcQ Qly QeW QqE QhS Qp5 Qg8 QZ Qae QaH Qad QY QaZ QfH QaEe QaEf Qbb Q4g QaP QsK QeA Qcd Qua QaEh.
 
Definition YlK4(order:word 64)(cap:N):N:=w2n order+(cap+1)*8.
Lemma YlK5 {F}(s t:state 64 F)tab keys nodes order cap rows(top:word 64):YK6 s tab keys nodes order cap rows ->YlK4 order cap<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->YK6 t tab keys nodes order cap rows.
Proof.
unfold YlK4;intros Index Top Dom Endian Keep.
set(u:=set_memory(fun a=>if w2n a+8<=?w2n top then memory t a else memory s a)s).
assert(Low:forall a,w2n a+8<=w2n top ->memory u a=memory t a).
{ intros a La;change((if w2n a+8<=?w2n top then memory t a else memory s a)=memory t a).
rewrite(proj2(N.leb_le _ _)La);reflexivity. }
assert(Iu:YK6 u tab keys nodes order cap rows).
{ apply(Ybmq s u tab keys nodes order cap rows Index eq_refl eq_refl).
intros a La;change((if w2n a+8<=?w2n top then memory t a else memory s a)=memory s a).
destruct(N.leb_spec(w2n a+8)(w2n top));[apply Keep;assumption|reflexivity]. }
assert(U1:memaddrs t=memaddrs u)by exact Dom;assert(U2:be t=be u)by exact Endian.
clearbody u.
assert(Du:memaddrs t=memaddrs u/\be t=be u ->YK6 t tab keys nodes order cap rows).
{ intros(Dom' &En');destruct Iu as[(Rows&Empty&Lay)|(pos&next&Ready&Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay))as(Lo&R&Hi).
pose proof(proj1(proj2(proj1 Lay)))as K1;pose proof(proj1(proj2(proj2(proj1 Lay))))as K2.
assert(Header:forall off,off<88 ->Yj t tab off=Yj u tab off).
{ intros off O;unfold Yj;symmetry;apply Low;rewrite Yq by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold Yd7;rewrite Header by lia;exact Empty|].
apply(Ybc7 u t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Lay].
intros off w Small _(D&V);split;[rewrite Dom';exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(Ybmi u t tab keys nodes order 32 32 cap pos next top 18446744073709551616 Ready);[left;unfold YbYz;lia| |exact Dom'|exact En'].
intros a[Good|Bad];[symmetry;apply Low;exact Good|exfalso;pose proof(w2n_lt a)as B;change(w2n a<18446744073709551616)in B;lia]. }
apply Du;split;assumption.
Qed.
End Qda6.
Module Qda7.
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
Import QaY Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfT Qa0X QaC Qa0 QbJ Qa18 Qa0n QaO Qa5 Qa1D QdRv.
Definition residual(hp:word 64):N:=(2952790016-w2n hp)/8.
Lemma funded_frame(hp next:word 64)f fs fp sp:Ybz next fp sp ->w2n hp+8*(Ya9w f+2)<=w2n next ->Yoj(residual next) (f::fs)2<Yoj(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold Yoj,residual;cbn[chain_work];lia.
Qed.
Theorem YlK6 {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s YbL root ->Ya s Ygn(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YkK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaK t hp' fp sp' /\ Ybz hp' fp sp' /\ Ya t YbL root' /\
Ya t Ygn(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
(mode=2 \/mode=0) /\
Yoj(residual hp')fs' mode<Yoj(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHd s Mode)in E.
destruct(Yhf _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbL root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaK z next fp sp ->Ybz next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHe entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var Ygn(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcQ s(set_var Ygn(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcI;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;reflexivity.
- unfold Yoj,residual;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHf entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAG entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHJ entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaK u next fp q);unfold YaK;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcI;[discriminate|exact Top']|split;[apply YcI;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;reflexivity|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End Qda7.
Module Qda8.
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
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB QdRx QdRw QdRy QeO Qfg.
Import QdIv QdYV Qda7 QcS.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)Ygn with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma YlK7 {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)Ygn)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd YkK with If _ _ b=>b|_=>panLang.Skip end.
Definition YlK8:N:=21287455584669.
Lemma YlK9:YdL(YaW capped_prices)other=Some YlK8.
Proof. vm_cast_no_check(eq_refl(Some YlK8)). Qed.
Print YlK8.
Lemma YlKA {F}(s t:state 64 F)j w:Ya s Ygn w ->w<>n2w 1 ->mapped s ->evaluate(snd YkK,s)=(None,t) ->source_work YI(snd YkK)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local Ygn)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YkK,s)=evaluate(other,s))by(apply YnW;exact G).
rewrite A in E.
destruct(YaL YI other s)as[k K].
assert(B:@Yci F YI other YlK8)by exact(Ye8 _(capped_prices_sound F)_ _ YlK9).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YI(If(Cmp Equal(Var Local Ygn)(panLang.Const(n2w 1)))YaHc other)s=Some j)in W.
rewrite Ya7 in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite Ya7 in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+YlK8);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End Qda8.
Module Qda9.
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
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB QdRx QdRw QdRy QeO Qfg Qda8.
Lemma YlKB {F}(s t:state 64 F)hp fp sp root fs mode j:Yw8 s hp fp sp root fs mode ->evaluate(snd YkK,s)=(None,t) ->source_work YI(snd YkK)s=Some j ->j<=105000000000000 ->j+slow t<=63500000000000+slow s.
Proof.
intros(M&Ptr&O&Top&Md&Ch&Own&_)E W L.
destruct(bool_decide(n2w mode= (n2w 1:word 64)))eqn:A.
- apply(proj1(bool_decide_spec _))in A;rewrite A in Md.
destruct(Qda7.YlK6 s t hp fp sp root fs M Ptr O Top Md Ch Own E)as(a&b&c&d&m&_&_&_&_&Next&_&_& [->| ->] &_);unfold slow;unfold Ya in Md,Next;rewrite Md,Next;change(j+0<=63500000000000+41500000000000);lia.
- assert(D:n2w mode<>(n2w 1:word 64))by(intro H;pose proof(proj2(bool_decide_spec _)H);congruence).
pose proof(YlKA s t j _ Md D M E W);pose proof(YlK7 t);lia.
Qed.
Lemma scan_floor:floor_ok(snd YkK)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yci F YI(snd YkK)price.
Hypothesis Fits:price<=105000000000000/\ 8000000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(8*n+8).
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d+slow s.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(YAd s hp H(proj2 B));apply N.mul_le_mono_l.
change(w2n Yz)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold Yoj,residual;lia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YI witness_scan s=Some k ->k+owed C r t<=YI witness_scan+price+n.
Proof.
intros Start E Nt W.
refine(Yl5S C _ _ funded_inv price bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YgT _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
assert(Exit:j+owed C res u<=bank(Yoj(residual hp)frames mode)+slow z+price).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHv _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
pose proof(YlKB(dec_clock z)u hp fp sp root frames mode j Config Body J ltac:(lia))as Bill.
change(slow(dec_clock z))with(slow z)in Bill.
exists(bank d+slow u);fold witness_scan;split;[unfold bank;nia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*assert(S:YI witness_scan<=100)by(vm_compute;discriminate);unfold bank;nia.
Qed.
End Funding.
End Qda9.
Module QdaA.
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
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB QdRx QdRw QdRy QeO Qfg.
Import panProps.
Import Qda9 Qda8 QcS.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n:
(forall v,eval s e=Some v ->Yff C(set_var key v s)q n) ->Yff C s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ya7 in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:Yff C s p a ->Yff C s(Seq p(panLang.Return e)) (1+(a+YI(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YI(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YI(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YI(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QAG QdIv QdYV.
Definition witness_rate:N:=8000000000000.
Definition body_allowance C:=YI witness_scan+decoder_row+24*C+41500000000000.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaK s hp fp sp ->Ybz hp fp sp ->Yff C s(Yi guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yci F YI(snd YkK)decoder_row)by exact(Ye8 _(capped_prices_sound F)_ _ YkaL).
assert(Fits:(decoder_row<=105000000000000/\ 8000000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yff C s(Yi guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->Yff C s(Yi guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yi;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yff _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(Yoj(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yw8;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbL(n2w 0) /\ Ya entry Ygn(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(Yoj(residual hp) []1)+slow entry))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(YAd s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yz)with 2952790016.
pose proof(YlK7 entry);unfold bank,Yoj,residual,body_allowance in*;cbn[chain_work]in L;nia.
- exact(fun R=>proj2(YgT witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YI ?p] =>let x:=eval vm_compute in(YI p)in change(YI p)with x end;lia.
Qed.
End QdaA.
Module QdaB.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qc8 Qav Qch.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa Qcw Qau QeO QdaA Qek Qel Qe4.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yi guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>Yb3 C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(YbT _ _ _(Yav _ _ YgS YcZ)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:Y8 u).
{ refine(YkO scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdaB.
Module QdaC.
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
Import QaY Qa1B Qa1A Qa0b Qa10 QbJ Qa1D Qa1I Qa1E Qa18 QfT Qa0Z Qa0X Qa19 QnG Qa0Y Qa0 QfN Qa1J QbR Qat QaE Qoe QbM QcB QdRx QdRw QdRy QeO Qfg.
Import panProps.
Import QdRz QcS QkE QdIv QdaA.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaW capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdaB Qek Qel QJ QG.
Definition from_base:N:=343849698409456.
Definition decode_base:N:=343849698409350.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base);
(strlit "_decode_witness_node",337679252378161);(strlit "_decode_witness_node_mpt",337679252378128);
(core_name,337679252378107)].
Lemma core_lookup:FLOOKUP Yh core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>Yea witness_rate QG.entry_call(set_clock k s0) (Ycn funded_prices)).
Proof.
refine(YbT _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Ykgm witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ye1;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YHG.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdaC.
Module QdaD.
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
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN QH9 QdaC QdaA.
Definition ws_prices:=paid_table(over Yl5w)funded_prices Yl5y.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>Yea witness_rate QG.entry_call(set_clock k s0) (Ycn ws_layers)).
Proof.
refine(YbT _ _ _(Yav _ _ Yl5x funded_environment)).
intros input ctxt s0 k(E&R).
exact(Ykgm witness_rate _ _ _ Yl5y E _ _ R ws_checked).
Qed.
Import QeO QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdLI QdIu.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over Yl5w)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>Yea witness_rate QG.entry_call(set_clock k s0) (Ycn hot_layers)).
Proof.
refine(YbT _ _ _(Yav _ _ Yl5x ws_environment)).
intros input ctxt s0 k(E&R).
refine(Ykgm witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply YHG;[exact R|].
intros ps p sh L;rewrite QdIu.alloc_lookup in L;injection L as _<- _;apply QdLI.alloc_paid.
Qed.
Definition sstore:=Eval vm_compute in match Ycn hot_layers(strlit "op_sstore")with Some p=>p|None=>0 end.
Definition sload:=Eval vm_compute in match Ycn hot_layers(strlit "op_sload")with Some p=>p|None=>0 end.
Print sstore. Print sload.
Lemma hot_prices_checked:Ycn hot_layers(strlit "op_sstore")=Some sstore/\
Ycn hot_layers(strlit "op_sload")=Some sload.
Proof. vm_compute;split;reflexivity. Qed.
Import Qn2.
Definition hot_rows:list Ydi:= [(strlit "op_sstore",([],sstore));(strlit "op_sload",([],sload))].
End QdaD.
Module QdaE.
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
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8.
Import Qn2 QrK Qxh Qgt QOU Qlq QeO.
Import Qde.
Import words.
Import QPj QyP QdTI QnX QdJl Qa6h Qa6q QdWW QdTM.
 
Import QdWX QdWo QdX3 Qwl QwK QdJo QdX8 Ql4 QSV QaN Qa6A Qbp Qa6Z.
Definition fee_rate:N:=67000000000000.
Definition pair_plan:=QdX3.take_cost trial_text(YH1,YJv) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdX3.cost_good F trial_text(trial_text_ok F)).
split;[exact YUM|exact YWm].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YH1 YJv 400(before_mark charge_cut blue_pair) [].
Import QdWB QdW8.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@QbR.Yci F YI(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YH1 YJv 400(before_mark charge_cut blue_pair) []2329 s YUM YWm front_ok M(knows_none F s)r t k).
Qed.
Import Qn2 QdLv.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yff fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YUM|exact YWm]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(Yl8n fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(Yff fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(Qn2.at_seq _ _ _ _ _ _ _ _).
+exact(Yl8n fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End QdaE.
Module QdaF.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbJ QT3 Qvy QUb QUw QUc QUd Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa2i Qa6T Qa5 Qvy Qa0h Qa1b Qa24 QaG Qa5m Qa6U QCG Qa6d QQJ Qa6e Qa6f Qay QZ Qdr.
Import alignment.
Import QA2 Qpm Qbb QtN Qa6C QbM QCt QdP Qdf Qsw Qa0t Qa5B Qa2j.
Import QaN QJ Qa6g Qa6h Qa6j Qak QN Qa2u.
Import Qa6n Qa6k QoK QU QT QQ Qbk Qaa Qah QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE QcS Qat QcL QT QN QQ QbR QmB Qau QcT QbM QyA QJ QoK Qa6h Qa6j Qa6A Qbp QSV Qa6i Qa6C Qa2u QaN QcB QjZ QtN Qa5U QUR Qx8 Qa6e Qa2j Qa5p Qbk Qa5B QU Qa5o Ql4.
Import QcY Qap QjU Qzz QY Qak MessageFields.
Import Qa6o.
Import panSem.
Import QN QT QU Qak QY Qah QQ Qay QaN Qdr Qgd QaY QJ Qsk Ql4 QcY Qab Qa6g Qa6h QoK Qa6p Qa6q.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdaE QdWo QdXD QdW8 QjJ Qgt QdXC.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,YaTE in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YWL entry(Yfs(strlit "ev")64)_ v(YdC entry _ ev 64 V)Loaded)as DM;pose proof(YeI entry ev 64 gas V DM G)as Gas;destruct(Y05 entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yi body]in P.
destruct(Yb5F _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YWL s(Yfs(strlit "ev")112)_ v(YdC s _ ev _ Ev)Read).
pose proof(YeI s ev 112 msg Ev DM Msg)as M.
pose proof(Y0R _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5F _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YWL st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybe st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybe st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Y0R _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlEl _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb53 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdXD.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlEl _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Y0R _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yy in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yh).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YSF _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yy in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yj in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(Yey x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdaF.
Module QdaG.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8.
Import Qn2 QrK Qxh Qgt QOU Qlq QeO.
Import Qde.
Import words.
Import QPj QyP QdTI QnX QdJl Qa6h Qa6q QdWW QdTM.
 
Import QdWX QdWo QdX3 Qwl QwK QdJo QdX8 Ql4 QSV QaN Qa6A Qbp Qa6Z QdaF QdaE QdW8 QcS QaE.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yff fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3Q _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YHn fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaL YI charge_tail u)as(j&J).
destruct(Yao2 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YSF _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qfg.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdaG.
Module QdaH.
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
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8.
Import Qn2 QrK Qxh Qgt QOU Qlq QeO.
Import Qde.
Import words.
Import QPj QyP QdTI QdJo QnX QdJl Qa6h Qa6q QdWW QdTM.
 
Import QdaG QdWo QdaE QdX8.
Definition lean_rate:N:=67000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YA1 root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YG5 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yc7 Yht)sharp_rows.
Definition curves:rows_fun:=known YH1 YJv.
Definition digits:rows_fun:=least base_rows(known(fst YlEQ) (snd YlEQ)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yi guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yff lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(Yl8n lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yh f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yff lean_rate s p n) ->YdS lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yh f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdS lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydi:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydi:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfY(grown base_rows(Yi guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YfY(grown base_rows(Yi guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YfY(grown base_rows(Yi guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlEj)(snd YlEj)).
Lemma check_p256:YfY(grown point_rows(Yi guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YfY(grown digits(Yi guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.
Lemma new_computed:YfY(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
Lemma pair_decl:FLOOKUP Yh(strlit "pre_alt_bn128_pairing_check")=Some([],(Yi guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yi guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yh(strlit "pre_ecrecover")=Some([],(Yi guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yh(strlit "pre_sha256")=Some([],(Yi guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yh(strlit "pre_ripemd160")=Some([],(Yi guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yh(strlit "pre_p256verify")=Some([],(Yi guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yh(strlit "pre_bls_g1_msm")=Some([],(Yi guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yh(strlit "pre_bls_g2_msm")=Some([],(Yi guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yh(strlit "pre_bls_pairing")=Some([],(Yi guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yh(strlit "pre_modexp")=Some([],(Yi guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)Yht.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylv root start Yht Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YH1 YJv YUM YWm)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YlEQ).
{ exact(YlER F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=QdXk.YlF9 root start/\ forall s,reached root start blue_pair s->mapped s->QdW8.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(YdS lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygv _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygv _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygv _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(Ygv _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlEk F))(proj2(YlEk F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(QU0.YKr QdXi.fee_rate lean_rate s(QdXc.msm true)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdXj.YlF8 true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(QU0.YKr QdXi.fee_rate lean_rate s(QdXc.msm false)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(QdXj.YlF8 false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygv _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdS lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yb3 lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start Yn3 s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb3 lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (Ygv _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YHn lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdaH.
Module QdaI.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Lemma pre_entry {F} root(start:state 64 F)n:Yb3 lean_rate root start run_body n ->YdS lean_rate root start(YhP n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QGI.run_decl)). subst body.
exact(P s R M H).
Qed.
End QdaI.
Module QdaJ.
Import Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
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
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import Qde QgC Qey QbO QbV Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU Qar.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu Qau Qcw QcM Qlw QoU Qh8 Qk9 QdE QkJ QaJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QbK QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh QJ Qac Qil Qb4 QmL Qct Qaa Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qaj Qta QQ Qai Que QN QjE QG QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR.
Import panSem.
Import Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qaj QQ Qh2.
Import QaJ Qde FrameIterationWork QbZ QpK Qcg.
Import QAj QzB QBI QAC QzR.
Open Scope N_scope.
Import QBy Qli.
Import QfP Qe7 Qf9 Qa8 Qf1 QzR QzB QAC QpK SiteTracker QHO QjK Q2c Qzr IRBackCapBuilderShift Qt7.
Import Qa6h QdWB QdWX QdWY QdWZ QdTQ QdTR QdWf QdWi QdWn QdW8.
Local Opaque evaluate Yh guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->QdaH.pairs_funded YU s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ QdXk.YlFA QdX2.done_pairs_hold)QdTn.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End QdaJ.
Module QdaK.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdaH.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Yb3 QdaA.witness_rate root start p n ->Yb3 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdaA.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YgT p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers) ->List.Forall(YdS lean_rate root start)QdaD.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdaD.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdaD.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdaI QUF QBR.
Definition split_rows price m:=Yii lean_rate(known m sharp_rows)YgN 200 YTp(QdaD.hot_rows++Yl8o lean_rate m[YhP price]).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YA1 root start f args out) ->List.Forall(YdS lean_rate root start)R ->YFG lean_rate m R split_all=Some n ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl6T s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YRa(YT2 lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YT2 in Q.
destruct(walk_ok lean_rate _ YgN R root start A(YmH root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Yc7 Ypw in YFG lean_rate m(split_rows price m)split_all.
 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaW(Yc7 Ypw)) [(dispatch_name,done_flat)]YfX with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaW(Yc7 Ypw)) [(dispatch_name,done_flat)]YfX=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:YdS lean_rate root start(YhP price) ->
(let m:=Yc7 gs in YFG lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(YbU root start)gs ->Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers) ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Ylv _ _ _ G)_ Check).
unfold split_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Yl8o;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=Yii lean_rate(known m sharp_rows)YgN 200 Y3c[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)YgN(exit_rows m)200[]Ybu.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YmW)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yc7 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfY(exit_cost(Yc7 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yc7 YaW Ybu walk known YgN.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YbU root start)lower_given ->Yb3 lean_rate root start Ybu revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ YgN _ root start(Ylv _ _ _ G)
(YmH root start)_ 200%nat _[]_ s(Ygv _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdTn.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff lean_rate s YU price).
Theorem finished_dear:YtU YU(Yi guestFn_destroy_storage)YmW ->YoP Yht ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbT _ _ _(Yav _ _(Yav _ _(Yav _ _ Given QdaJ.done_pairs_hold) (Yav _ _ Sm scratch_inside_rounds)) (Yav _ _ QdaD.hot_environment(Yav _ _ Yl6H undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbU YU s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yea QdaA.witness_rate YU s(QkE.Ycn QdaD.hot_layers)).
{ intros f ps body rt n D Q;exact(Ylh _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yea lean_rate YU s(QkE.Ycn[(dispatch_name,done_flat)])).
{ apply YHG.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yke1 in D;injection D as _<- _;exact(marked_dispatch _ _ Ypw pre_new done_flat(QdaI.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YOl _ _ _ Gm)as Env.
assert(GU:List.Forall(YbU YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YgH _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbU YU s)new_given).
{ constructor;[|exact G].
refine(YgH _ _ "incorporate_child_on_success" YYa scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbU YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YgH _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbU YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq YfX Ybu) (Ya0 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfX Ybu)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfX Ybu) (1+(28+revert_exit_flat))eq_refl _).
refine(Yl62 _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya0 s)))Hu).
Qed.
End QdaK.
Module QdaL.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdaH.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Yb3 QdaA.witness_rate root start p n ->Yb3 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdaA.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YgT p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers) ->List.Forall(YdS lean_rate root start)QdaD.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdaD.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdaD.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdaI QUF QBR QdaK QPF QP5.
Definition restore_given:=List.app QPF.new_given[(strlit "state_restore",YMj)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YmW)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yc7 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfY(exit_cost(Yc7 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yc7 YaW Ybu walk known YgN.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YbU root start)lower_given ->Yb3 lean_rate root start Ybu revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ YgN _ root start(Ylv _ _ _ G)
(YmH root start)_ 200%nat _[]_ s(Ygv _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdTn.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff lean_rate s YU price).
Theorem finished_dear:YtU YU(Yi guestFn_destroy_storage)YmW ->YoP Yht ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbT _ _ _(Yav _ _(Yav _ _(Yav _ _ Given QdaJ.done_pairs_hold) (Yav _ _ Sm scratch_inside_rounds)) (Yav _ _ QdaD.hot_environment(Yav _ _ Yl6H undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbU YU s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yea QdaA.witness_rate YU s(QkE.Ycn QdaD.hot_layers)).
{ intros f ps body rt n D Q;exact(Ylh _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yea lean_rate YU s(QkE.Ycn[(dispatch_name,done_flat)])).
{ apply YHG.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yke1 in D;injection D as _<- _;exact(marked_dispatch _ _ Ypw pre_new done_flat(QdaI.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YOl _ _ _ Gm)as Env.
assert(GU:List.Forall(YbU YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YgH _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbU YU s)new_given).
{ constructor;[|exact G].
refine(YgH _ _ "incorporate_child_on_success" YYa scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbU YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YgH _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbU YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq YfX Ybu) (Ya0 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfX Ybu)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfX Ybu) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(Yl62 _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya0 s)))Hu).
Qed.
End QdaL.
Module QLt.
Import Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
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
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import Qde QgC Qey QbO QbV Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU Qar.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu Qau Qcw QcM Qlw QoU Qh8 Qk9 QdE QkJ QaJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QbK QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh QJ Qac Qil Qb4 QmL Qct Qaa Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qaj Qta QQ Qai Que QN QjE QG QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR.
Import panSem.
Import Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qaj QQ Qh2.
Import QaJ Qde FrameIterationWork QbZ QpK Qcg.
Import QAj QzB QBI QAC QzR.
Open Scope N_scope.
Import QBy Qli.
Import QfP Qe7 Qf9 Qa8 Qf1 QzR QzB QAC QpK SiteTracker QHO QjK Q2c Qzr IRBackCapBuilderShift Qt7.
Import Qa6h QdWB QdWX QdWY QdWZ QdTQ QdTR QdWf QdWi QdWn QdW8.
Local Opaque evaluate Yh guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yjg 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):YkE x ->Yl s=Yl x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydw s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(Yl8u x ev credit Act Pot)as Low.
split;[apply(YrN x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybj,Yj in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yi(YaA op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds(Yav _ _ Yr1 Yl8v))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yi(YaA(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds(Yav _ _ Yr1 Yl8v))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Yfj d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds Yr1)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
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
 
Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_alt_bn128_pairing_check"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(Yws(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YU=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>Yjg 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YU h ->evaluate(YU,h)=(None,t) ->pairs_ok YU h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yjg 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(YbT _ _ _(Yav _ _ covered_ground_holds(Yav _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(YAC start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yh)by exact(YjC start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YsZ(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YU h Yn3 e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yh)by exact(YjC h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(Yl8t f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->pairs_funded YU s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YkhR 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YGx 3 _ _ _ _ At)(YN4 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YGx 3 _ _ _ _ He))as V.
exact V.
Qed.
End QLt.
Module QdaM.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaI.
Import QyP.
 
Import Q1E.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=Ykdz trie_given(YOJ trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaW leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaW leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app Ypw[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate(known(Yc7 extras)sharp_rows)YgN 100%nat[] (Yi guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=Yii lean_rate(known(Yc7 extras)sharp_rows)YgN 200 names[(strlit "ws_get_account_optional",([top],66322741437990));YhP pre_new].
End QdaM.
Module QdaN.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdaH.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Yb3 QdaA.witness_rate root start p n ->Yb3 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdaA.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YgT p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers) ->List.Forall(YdS lean_rate root start)QdaD.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdaD.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdaD.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=Yii lean_rate(known m sharp_rows)YgN 200 YTp(QdaD.hot_rows++Ykka lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YA1 root start f args out) ->List.Forall(YdS lean_rate root start)R ->YFG lean_rate m R split_all=Some n ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl6T s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YRa(YT2 lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YT2 in Q.
destruct(walk_ok lean_rate _ YgN R root start A(YmH root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Yc7 Ypw in YFG lean_rate m(split_rows m)split_all.
 
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q:
(let m:=Yc7 gs in YFG lean_rate m(split_rows m)split_all=Some q) ->List.Forall(YbU root start)gs ->Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers) ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Ylv _ _ _ G)_ Check).
unfold split_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykkc _ _ _ _ G)].
Qed.
Definition exit_rows m:=Yii lean_rate(known m sharp_rows)YgN 200 Y3c[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)YgN(exit_rows m)200[]Ybu.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YmW)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yc7 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfY(exit_cost(Yc7 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yc7 YaW Ybu walk known YgN.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YbU root start)lower_given ->Yb3 lean_rate root start Ybu revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ YgN _ root start(Ylv _ _ _ G)
(YmH root start)_ 200%nat _[]_ s(Ygv _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor].
- intros x a v A;discriminate A.
Qed.
Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaW(Yc7 Ypw)) [(dispatch_name,mark_flat)]YfX=Some mark_select.
Proof. vm_compute;reflexivity. Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YtU YU(Yi guestFn_destroy_storage)YmW ->YoP Yht ->YF9 lean_rate YU revert_exit.
Proof.
intros Sm Given;refine(YbT _ _ _(Yav _ _(Yav _ _ Given(Yav _ _ Sm scratch_inside_rounds)) (Yav _ _ QdaD.hot_environment(Yav _ _ Yl6H undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(YbU YU s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yea QdaA.witness_rate YU s(QkE.Ycn QdaD.hot_layers)).
{ intros f ps body rt n D Q;exact(Ylh _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yea lean_rate YU s(QkE.Ycn[(dispatch_name,mark_flat)])).
{ apply YHG.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yke1 in D;injection D as _<- _;exact(marked_dispatch _ _ Ypw mark_flat mark_checked Gm B). }
pose proof(YOl _ _ _ Gm)as Env.
assert(GU:List.Forall(YbU YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YgH _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbU YU s)new_given).
{ constructor;[|exact G].
refine(YgH _ _ "incorporate_child_on_success" YYa scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbU YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YgH _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbU YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq YfX Ybu) (Ya0 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfX Ybu)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfX Ybu) (1+(mark_select+5))eq_refl _).
refine(Yl62 _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya0 s)))Hu).
Qed.
End QdaN.
Module QdaO.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdaH.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Import QdaI QUF QBR QdaK QPF QP5.
Import QdaL QcW Qfg QdTn.
Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbP s t j ->j+rate*room t<=price+rate*room s).
End QdaO.
Module QdaP.
Import QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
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
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QwZ QdXy QdXz QdY0 QTP QdY1 QdY3 QdY4 QdY8 QdYA Q1R.
Theorem priced_rounds input ctxt s0 k rate cheap dear:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwJ(set_clock(k+3)s0)1 ->YYR QG.entry_call start ->YlFW QG.entry_call start rate cheap ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->YRm QG.entry_call start rate(dear*32) ->
(forall s t j,reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbP s t j ->j+rate*room t<=dear*32+rate*room s) ->Q1R.ledger_rounds QG.entry_call start Y02 cheap dear rate.
Proof.
intros D start Prem Pay Split Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YG9 s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtK 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMO;[exact Run|discriminate]).
assert(On:Yam Yap x=true)by(apply YSw;[exact Act|lia]).
assert(On':Yam Yap y=true)by(apply YSw;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(YjtO 3 _ _ _ _ At)).
destruct(YN5 _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjwK _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YQO s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQO y t i eq_refl eq_refl)).
destruct(YaL YI YU(dec_clock x))as(j2&W2).
destruct(classic(YbP(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkkD input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YBP x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YG1 _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbP(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkkE 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YEE _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Ygh s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y8 x).
{ destruct Drops as(_&U&P&_).
exact(Ymp(set_clock(k+3)s0)x Yb7(1+1)Mu(Qav.Yae _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YKm;exact Pc|].
rewrite Dx;change(Ybk(Ya0(more 3(dec_clock s)))pc)with(more 3(Ybk(Ya0(dec_clock s))pc));rewrite YKm;exact Fetch. }
pose proof(YkkA input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Y02 t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YG1 _ _ _ Pm(Back _(Yja _ x y l Bank Stay Fx)))|lia].
- pose proof(YBP x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YG1 _ _ _(YkS 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',Y02 t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/(p'+98<=c+64*N.of_nat l+32/\exists n',YeP t n' /\n'+98<=c) \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[first[solve[right;symmetry in H;auto 10]|left;cbn[List.In];tauto]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Yi3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Kill|[In2|[Which|Which]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlFV input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YoQ 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[exact(YkS 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yja _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(YlFQ(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(Yja _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Ytf in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _ Pm3(Back _(Yja _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkS 3 t m3 Pm3)]|lia]]].
+exfalso;pose proof(Yi3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Ytf in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkS 3 t m3 Pm3)]|lia]]].
+pose proof(YBP x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _ Fb))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YkS 3 t m3 Pm3)]|lia]]].
+apply Cheap.
assert(Poor':YL4(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ys2 x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(YoQ 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _(Yja _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+pose proof(YBP x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YG1 _ _ _(YkS 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(Yja _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End QdaP.
Module QdaQ.
Import QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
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
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi.
Open Scope N_scope.
Import ListNotations.
Import QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QY5 QC4 QkE QdVm Q0p QdY1 QdY4 QdYA QdaO QdY9 QdaP Q1R.
Theorem hot_frames_from rate cheap dear terminal middle high clean:middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->covered_starts(fun _ _ s0 k=>YRm QG.entry_call(set_clock k s0)rate middle) ->cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>YlFW QG.entry_call(set_clock k s0)rate cheap) ->YF9 rate YU terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff rate s YU high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->Yb3 rate Yai sys(Yi guestFn_run_frames) (ledger_total cheap dear terminal YDh(YDh+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS(Yav _ _ Split(Yav _ _ Med Cl)))(Yav _ _(Yav _ _(Yav _ _ Dear Done)Ykz7)
(Yav _ _ YcZ(YkjQ _ 3(Yav _ _ YcZ Yfy)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold YfC in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ Y02 cheap dear terminal rate _ _(Ylh rate _ _ Yai sys YU terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdaP.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(Yn _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(YlFH s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YG1 _ _ _ P L)_)));lia.
Qed.
End QdaQ.
Module QdaR.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaI.
Import QyP QdaM.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match Yk9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YfY(Yk9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdaR.
Module QdaS.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaI.
Import QyP QdaM.
Local Opaque grow Yk9 Yc7 known Yii.
Import Q1E.
Lemma leaf_given {F} root(start:state 64 F):YbU root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YbU root start)trie_given).
{ constructor;[refine(YgH _ _ "trie_lookup" _ _ _(Ye1 _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Yke5 root start trie_given(YOJ trie_given)(strlit "ws_account_leaf")
(Y1u root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(YbU root start)extras ->YdS lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yi guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Ylv root start extras G) (YmH root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import QdaR QdY1 QdY4 QdYA.
Theorem quick_given quick_price(checked:YfY(Yk9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YoP Yht ->covered_starts(fun _ _ s0 k=>YlFW QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(YbT _ _ _(Yav _ _ G(Yav _ _ YES QdaJ.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbU YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YgH _ _ "calculate_blob_gas_price" _ _ _(Ye1 _ _ _ _(QdXw.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Yl8p YU s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price
Gm _(Ygv _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ysc;[exact(Ylv _ _ _ Gm)|apply YmH|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdaS.
Module QdaT.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaI.
Import QyP QdaM.
Definition quick_price:N:=Eval vm_compute in match Yk9 account_rates lean_rate extras[84;85;240;245]YNX with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YfY(Yk9 account_rates lean_rate extras[84;85;240;245]YNX)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdaT.
Module QdaU.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaI.
Import QyP QdaM.
Local Opaque grow Yk9 Yc7 known Yii.
Import Q1E.
Lemma leaf_given {F} root(start:state 64 F):YbU root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YbU root start)trie_given).
{ constructor;[refine(YgH _ _ "trie_lookup" _ _ _(Ye1 _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Yke5 root start trie_given(YOJ trie_given)(strlit "ws_account_leaf")
(Y1u root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(YbU root start)extras ->YdS lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yi guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Ylv root start extras G) (YmH root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:YfY(Yk9 account_rates lean_rate extras[84;85;240;245]YNX)quick_price=true):YoP Yht ->covered_starts(fun _ _ s0 k=>YRm QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(YbT _ _ _(Yav _ _ G(Yav _ _ YES QdaJ.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbU YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YgH _ _ "calculate_blob_gas_price" _ _ _(Ye1 _ _ _ _(QdXw.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Yl8p YU s account_rates lean_rate extras[84;85;240;245]YNX quick_price
Gm _(Ygv _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ysc;[exact(Ylv _ _ _ Gm)|apply YmH|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdaU.
Module QdaV.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb Qy2 QT Qaw Qay QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaK QPF QP5 QdaL QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH QdaI QyP QdaM QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdaH QdaN QdaI QdaK QdaQ Q0p QdaR QdaS QdaL Q1R QdaO.
Import QdaM QdaT QdaK QdaO Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import list.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import words alignment.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
 
Definition quick_low:Yos:=YsM|+(strlit"u256_divmod",Yl9q)|+(strlit"u256_div",Yl9s)|+(strlit"u256_mod",Yl9w)|+(strlit"u256_mulmod",Y0c)|+(strlit"u256_addmod",Y0c)|+(strlit"fn_mul",YlA2)|+(strlit"trie_lookup",Q1E.trie_lookup_price).
Lemma quick_low_env F:@Ydt F(YaW quick_low).
Proof.
unfold quick_low.
refine(YIV _ _ _ _ _);[|refine(named "trie_lookup" (Yi guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(Q1E.trie_lookup_work F)]].
refine(YIV _ _ _ _ _);[|refine(named "fn_mul" (Yi guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(YlA3 F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_addmod" (Yi guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(YlA1 F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_mulmod" (Yi guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(YlA0 F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_mod" (Yi guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Yl9x F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_div" (Yi guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(Yl9t F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_divmod" (Yi guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(Yl9r F)]].
exact(@YMM F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");Do(Row 400 "memeq" [top;top;(0,0)]);Do(Row 400 "memeq" [top;top;(8,8)]);Do(Row 400 "memeq" [top;top;(16,16)]);Do(Row 400 "memeq" [top;top;(20,20)]);Do(Row 400 "memeq" [top;top;(32,32)]);Do(Row 400 "memeq" [top;top;(40,40)]);Do(Row 400 "memeq" [top;top;(48,48)]);Do(Row 400 "memeq" [top;top;(52,52)]);Do(Row 400 "memeq" [top;top;(56,56)]);Do(Sink 300 "memeq");Do(Sink 300 "htab_has");Do(Sink 300 "is_warm_address");Do(Sink 300 "access_gas_cost");Do(Sink 300 "trap_with");Do(Sink 300 "alloc");Do(Row 400 "memcpy" [top;top;(0,0)]);Do(Row 400 "memcpy" [top;top;(1,1)]);Do(Row 400 "memcpy" [top;top;(3,3)]);Do(Row 400 "memcpy" [top;top;(8,8)]);Do(Row 400 "memcpy" [top;top;(12,12)]);Do(Row 400 "memcpy" [top;top;(20,20)]);Do(Row 400 "memcpy" [top;top;(21,21)]);Do(Row 400 "memcpy" [top;top;(24,24)]);Do(Row 400 "memcpy" [top;top;(28,28)]);Do(Row 400 "memcpy" [top;top;(32,32)]);Do(Row 400 "memcpy" [top;top;(40,40)]);Do(Row 400 "memcpy" [top;top;(44,44)]);Do(Row 400 "memcpy" [top;top;(48,48)]);Do(Row 400 "memcpy" [top;top;(52,52)]);Do(Row 400 "memcpy" [top;top;(56,56)]);Do(Row 400 "memcpy" [top;top;(64,64)]);Do(Row 400 "memcpy" [top;top;(76,76)]);Do(Row 400 "memcpy" [top;top;(80,80)]);Do(Row 400 "memcpy" [top;top;(88,88)]);Do(Row 400 "memcpy" [top;top;(96,96)]);Do(Row 400 "memcpy" [top;top;(112,112)]);Do(Row 400 "memcpy" [top;top;(144,144)]);Do(Row 400 "memcpy" [top;top;(160,160)]);Do(Row 400 "memcpy" [top;top;(184,184)]);Do(Row 400 "memcpy" [top;top;(192,192)]);Do(Sink 300 "memcpy");Do(Sink 300 "htab_grow");Do(Sink 300 "htab_new_node");Do(Sink 300 "htab_new_leaf");Do(Sink 300 "htab_first_diff");Do(Sink 300 "htab_new_internal");Do(Sink 300 "htab_set");Do(Sink 300 "htab_get");Do(Sink 300 "record_pre_state_read");Do(Sink 300 "heap_mark");Do(Row 400 "memzero" [top;(8,8)]);Do(Row 400 "memzero" [top;(12,12)]);Do(Row 400 "memzero" [top;(16,16)]);Do(Row 400 "memzero" [top;(20,20)]);Do(Row 400 "memzero" [top;(24,24)]);Do(Row 400 "memzero" [top;(32,32)]);Do(Row 400 "memzero" [top;(63,63)]);Do(Row 400 "memzero" [top;(64,64)]);Do(Row 400 "memzero" [top;(80,80)]);Do(Row 400 "memzero" [top;(88,88)]);Do(Row 400 "memzero" [top;(96,96)]);Do(Row 400 "memzero" [top;(104,104)]);Do(Row 400 "memzero" [top;(120,120)]);Do(Row 400 "memzero" [top;(128,128)]);Do(Row 400 "memzero" [top;(136,136)]);Do(Row 400 "memzero" [top;(176,176)]);Do(Row 400 "memzero" [top;(192,192)]);Do(Row 400 "memzero" [top;(200,200)]);Do(Row 400 "memzero" [top;(248,248)]);Do(Row 400 "memzero" [top;(256,256)]);Do(Row 400 "memzero" [top;(280,280)]);Do(Sink 300 "memzero");Do(Sink 300 "keccak_f1600");Do(Sink 300 "keccak_absorb_block");Do(Row 400 "keccak256" [top;(20,20);top]);Do(Row 400 "keccak256" [top;(24,24);top]);Do(Row 400 "keccak256" [top;(32,32);top]);Do(Row 400 "keccak256" [top;(64,64);top]);Do(Sink 300 "keccak256");Do(Row 400 "key_to_nibbles" [top;(20,20);top]);Do(Row 400 "key_to_nibbles" [top;(32,32);top]);Do(Sink 300 "key_to_nibbles");Do(Sink 300 "mpt_fail");Do(Sink 300 "trie_walk");Do(Sink 300 "trie_lookup");Do(Sink 300 "heap_release");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_fail");Do(Sink 300 "rlp_read_length");Do(Sink 300 "rlp_item_header");Do(Sink 300 "scratch_mark");Do(Sink 300 "scratch_release");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "rlp_list_count");Do(Sink 300 "rlp_item");Do(Sink 300 "rlp_decode_fully");Do(Sink 300 "rlp_item_total_unchecked");Do(Sink 300 "rlp_list_to_slices");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "acct_new");Do(Sink 300 "acct_empty");Do(Sink 300 "get_account");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "acct_copy");Do(Sink 300 "u256_is_zero");Do(Sink 300 "acct_is_empty");Do(Sink 300 "add_sat");Do(Sink 300 "bswap64");Do(Sink 300 "address_to_u256");Do(Sink 300 "bit_length64");Do(Sink 300 "be_top_bit");Do(Sink 300 "block_env");Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);Do(Sink 300 "buffer_read");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "sk_make");Do(Sink 300 "nodedb_lookup");Do(Sink 300 "ws_get_code");Do(Sink 300 "get_code");Do(Sink 300 "ext_code_of");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "calculate_message_call_gas");Do(Sink 300 "ceil32");Do(Sink 300 "charge_gas");Do(Sink 300 "charge_state_gas");Do(Sink 300 "sat_word");Do(Sink 300 "words_of");Do(Sink 300 "mul64x64");Do(Sink 300 "memory_gas_cost");Do(Sink 300 "extend_memory_cost1");Do(Sink 300 "frame_mem_alloc");Do(Sink 300 "extend_memory");Do(Sink 300 "charge_with_memory");Do(Sink 300 "check_gas");Do(Sink 300 "scratch_alloc");Do(Sink 300 "msg_new_scratch");Do(Sink 300 "child_message");Do(Sink 300 "code_imm");Do(Sink 300 "compact_to_nibbles");Do(Sink 300 "rlp_be_len");Do(Sink 300 "rlp_put_be");Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_header_len");Do(Sink 300 "rlp_list_header_len");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "compute_create2_contract_address");Do(Sink 300 "compute_jumpdests");Do(Sink 300 "stack_pop");Do(Sink 300 "pc_add");Do(Sink 300 "copy_from_buffer");Do(Sink 300 "jset");Do(Sink 300 "set_account");Do(Sink 300 "htab_item");Do(Sink 300 "htab_del");Do(Sink 300 "jdel");Do(Sink 300 "destroy_storage");Do(Sink 300 "destroy_account");Do(Sink 300 "modify_state_commit");Do(Sink 300 "set_code");Do(Sink 300 "create_finish");Do(Sink 300 "min");Do(Sink 300 "credit_state_gas_refund");Do(Sink 300 "decode_single");Do(Sink 300 "decode_witness_to_mpt");Do(Sink 300 "u256_to_digits");Do(Sink 300 "digits_len");Do(Sink 300 "digits_to_u256");Do(Sink 300 "div64by32");Do(Sink 300 "nlz32");Do(Sink 300 "divmnu");Do(Sink 300 "digits_divmod");Do(Sink 300 "st_be32");Do(Sink 300 "st_be64");Do(Sink 300 "u256_to_be32");Do(Sink 300 "lst_push");Do(Sink 300 "log_append");Do(Sink 300 "emit_transfer_log");Do(Sink 300 "extend_memory_cost2");Do(Sink 300 "state_restore");Do(Sink 300 "refill_frame_state_gas");Do(Sink 300 "frame_halt");Do(Sink 300 "htab_truncate");Do(Sink 300 "rollback_child_access");Do(Sink 300 "incorporate_child_on_error");Do(Sink 300 "set_retdata");Do(Sink 300 "stack_push");Do(Sink 300 "htab_union_into");Do(Sink 300 "incorporate_child_on_success");Do(Sink 300 "frame_mem_release");Do(Sink 300 "frame_exception");Do(Sink 300 "frame_mem_mark");Do(Sink 300 "lst_new_scratch");Do(Sink 300 "htab_new_scratch");Do(Sink 300 "htab_count");Do(Sink 300 "frame_new");Do(Sink 300 "frame_open");Do(Sink 300 "u256_lt");Do(Sink 300 "u256_sub");Do(Sink 300 "u256_add");Do(Sink 300 "move_ether");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "state_snapshot");Do(Sink 300 "mark_account_created");Do(Sink 300 "increment_nonce");Do(Sink 300 "warm_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "stor_lookup");Do(Sink 300 "ws_storage_trie");Do(Sink 300 "ws_get_storage");Do(Sink 300 "get_storage");Do(Sink 300 "get_storage_original");Do(Sink 300 "get_transient_storage");Do(Sink 300 "htab_new");Do(Sink 300 "is_valid_jumpdest");Do(Sink 300 "is_warm_storage_key");Do(Sink 300 "iso_horner_fp");Do(Sink 300 "iso_horner_fp2");Do(Sink 300 "iso_map_g1");Do(Sink 300 "iso_map_g2");Do(Sink 300 "swu_sqrt_division_fp2");Do(Sink 300 "swu_g2");Do(Sink 300 "map_fp2_to_g2");Do(Sink 300 "swu_sqrt_division_fp");Do(Sink 300 "swu_g1");Do(Sink 300 "map_fp_to_g1");Do(Sink 300 "max");Do(Sink 300 "node_new_branch");Do(Sink 300 "node_new_ext");Do(Sink 300 "node_new_hashed");Do(Sink 300 "node_new_leaf");Do(Sink 300 "op_add");Do(Sink 300 "u256_add_carry");Do(Sink 300 "udivmod");Do(Sink 300 "u256_divmod");Do(Sink 300 "u256_mod");Do(Sink 300 "u256_addmod");Do(Sink 300 "op_addmod");Do(Sink 300 "op_address");Do(Sink 300 "op_and");Do(Sink 300 "to_address_masked");Do(Sink 300 "warm_after_charge");Do(Sink 300 "op_balance");Do(Sink 300 "op_basefee");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_blobhash");Do(Sink 300 "track_ancestor_access");Do(Sink 300 "op_blockhash");Do(Sink 300 "u256_limb");Do(Sink 300 "u256_byte");Do(Sink 300 "stack_push_word");Do(Sink 300 "op_byte");Do(Sink 300 "op_calldatacopy");Do(Sink 300 "op_calldataload");Do(Sink 300 "op_calldatasize");Do(Sink 300 "op_caller");Do(Sink 300 "op_callvalue");Do(Sink 300 "op_chainid");Do(Sink 300 "u256_bit_length");Do(Sink 300 "op_clz");Do(Sink 300 "op_codecopy");Do(Sink 300 "op_codesize");Do(Sink 300 "op_coinbase");Do(Sink 300 "require_not_static");Do(Sink 300 "op_stop");Do(Sink 300 "u256_mul");Do(Sink 300 "op_mul");Do(Sink 300 "op_sub");Do(Sink 300 "u256_div");Do(Sink 300 "op_div");Do(Sink 300 "u256_neg");Do(Sink 300 "u256_abs");Do(Sink 300 "u256_sdiv");Do(Sink 300 "op_sdiv");Do(Sink 300 "op_mod");Do(Sink 300 "u256_smod");Do(Sink 300 "op_smod");Do(Sink 300 "u256_mul_full");Do(Sink 300 "u256_mulmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_byte_length");Do(Sink 300 "u256_bit");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_shl");Do(Sink 300 "u256_or");Do(Sink 300 "u256_not");Do(Sink 300 "u256_and");Do(Sink 300 "u256_signextend");Do(Sink 300 "op_signextend");Do(Sink 300 "stack_push_bool");Do(Sink 300 "op_lt");Do(Sink 300 "u256_gt");Do(Sink 300 "op_gt");Do(Sink 300 "u256_slt");Do(Sink 300 "op_slt");Do(Sink 300 "u256_sgt");Do(Sink 300 "op_sgt");Do(Sink 300 "u256_eq");Do(Sink 300 "op_eq");Do(Sink 300 "op_iszero");Do(Sink 300 "op_or");Do(Sink 300 "op_xor");Do(Sink 300 "op_not");Do(Sink 300 "op_shl");Do(Sink 300 "u256_shr");Do(Sink 300 "op_shr");Do(Sink 300 "u256_sar");Do(Sink 300 "op_sar");Do(Sink 300 "op_keccak");Do(Sink 300 "op_origin");Do(Sink 300 "op_gasprice");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_returndatasize");Do(Sink 300 "op_returndatacopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_timestamp");Do(Sink 300 "op_number");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_gaslimit");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_slotnum");Do(Sink 300 "op_pop");Do(Sink 300 "op_mload");Do(Sink 300 "op_mstore");Do(Sink 300 "op_mstore8");Do(Sink 300 "warm_storage_key");Do(Sink 300 "op_sload");Do(Sink 300 "set_storage");Do(Sink 300 "op_sstore");Do(Sink 300 "op_jump");Do(Sink 300 "op_jumpi");Do(Sink 300 "op_pc");Do(Sink 300 "op_msize");Do(Sink 300 "op_gas");Do(Sink 300 "op_jumpdest");Do(Sink 300 "op_tload");Do(Sink 300 "set_transient_storage");Do(Sink 300 "op_tstore");Do(Sink 300 "op_mcopy");Do(Sink 300 "op_push");Do(Sink 300 "op_dup");Do(Sink 300 "stack_swap_positions");Do(Sink 300 "op_swap");Do(Sink 300 "op_log");Do(Sink 300 "op_dupn");Do(Sink 300 "op_swapn");Do(Sink 300 "op_exchange");Do(Sink 300 "op_return");Do(Sink 300 "op_revert");Do(Sink 300 "op_selfdestruct");Do(Sink 300 "rmd_f");Do(Sink 300 "rmd_k");Do(Sink 300 "rmd_kp");Do(Sink 300 "st_le32");Do(Sink 300 "st_le64");Do(Sink 300 "u256_fits_word");Do(Sink 300 "u256_from_word")].
Definition fixed:state2:=List.fold_left(Ykbp trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply Ykbr;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YVO F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known Yc7 all_loops YlAA.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(Yc7 P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in YlAA(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(YbU root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Ylv root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YG5 root start op_loops.
Proof.
exact(Ykbg root start _(YlAB F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End QdaV.
Module QdaW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb Qad QbI QTs QSz.
Import List.
Import words alignment.
Import panSem panProps.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh.
Import Qbb Qy2 QT Qaw Qay QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaK QPF QP5 QdaL QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH QdaI QyP QdaM QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdaH QdaN QdaI QdaK QdaQ Q0p QdaR QdaS QdaL Q1R QdaO.
Import QdaM QdaT QdaK QdaO Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QTN Qrc QvG QdaV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Section Tags.
Definition no_calls(f:funname):bool:=false.
Definition trap_calls(f:funname):bool:=YgP f(strlit "trap_with").
Definition grow_calls(f:funname):bool:=YgP f(strlit "alloc")||YgP f(strlit "memcpy").
Lemma body_at f(vs:list(panSem.v 64))b ls sh p:option_map(fun d=>fst(snd d)) (FLOOKUP Yh f)=Some p ->lookup_code Yh f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[q rt]]|];[|discriminate D];injection D as<-;destruct(andb _ _)in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit "trap_with"))=Some(Yi guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit "alloc"))=Some(Yi guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit "memcpy"))=Some(Yi guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaAT.YQL evm_tag F(Yi guestFn_trap_with).
Proof. refine(@QaAT.YLE evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,trap_calls f=true ->lookup_code Yh f vs=Some(b,(ls,rt)) ->@QaAT.YQL evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(Yey f(strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,grow_calls f=true ->lookup_code Yh f vs=Some(b,(ls,rt)) ->@QaAT.YQL evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as[A|A].
- destruct(Yey f(strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaAT.YLE evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
- destruct(Yey f(strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaAT.YLE evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaAT.YQL evm_tag F(Yi guestFn_htab_grow).
Proof. refine(@QaAT.YLE evm_tag grow_calls(@grow_calls_free)F _ _);vm_compute;reflexivity. Qed.
End Tags.
Lemma odd_nodes(c:word 64):32<=w2n(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32)).
Proof.
unfold word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;change(2 mod 18446744073709551616)with 2;change(1 mod 18446744073709551616)with 1;change(32 mod 18446744073709551616)with 32.
set(a:=w2n c);assert(Q:exists q r,(a*2)mod 18446744073709551616=2*q/\r=q)by(exists(((a*2)mod 18446744073709551616)/2),(((a*2)mod 18446744073709551616)/2);split;[|reflexivity];lia).
destruct Q as(q&_& -> &_);lia.
Qed.
Lemma alloc_entry:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Section Even.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition even s:=exists c,FLOOKUP(locals s) (strlit "ncap")=Some(ValWord(word_mul c(n2w 2))).
Definition eats(I:state 64 F ->Prop)p d:=forall s t r,I s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t+d<=room s/\has_heap t.
Lemma eats_dec I J key sh e q d:eats J q d ->(forall s v,I s ->eval s e=Some v ->J(set_var key v s)) ->eats I(Dec key sh e q)d.
Proof.
intros Q K s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;exact(Q(set_var key v s)z o(K s v Is Ev)M H B S).
Qed.
Definition still(p:prog 64):bool:=match p with panLang.Store _ _|panLang.Call(Some(None,None))_ _=>true|_=>false end.
Lemma still_locals p s t:still p=true ->evaluate(p,s)=(None,t) ->locals t=locals s.
Proof.
intros O E;destruct p;try discriminate O;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
- destruct o as[[[k|] [h|]]|];try discriminate O.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
Qed.
Lemma eats_seq p q b:still p=true ->QeO.floor_ok p=true ->eats even q b ->eats even(Seq p q)b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);pose proof(YlAH p s u _ St L S)as X;discriminate X.
- destruct(YgT p s u None Fl M H L eq_refl)as(X&Y).
assert(Iu:even u)by(destruct Is as(c&C);exists c;rewrite(still_locals p s u O L);exact C).
destruct(Q u t r Iu(YQ _ _ _ _ L M)Y E S)as(X2&Y2);split;[lia|exact Y2].
Qed.
Lemma eats_alloc key sh e q a b:key<>strlit "ncap" ->(forall s w,even s ->eval s e=Some(ValWord w) ->a<=w2n w) ->eats even q b ->eats even(DecCall key sh(strlit "alloc") [e]q) (a+b).
Proof.
intros Kn P Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:Ev;[|discriminate Args];injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_entry in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct v as[[w]| |];try discriminate Hs.
injection L as Lb Ll Lr.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
rewrite<-Lb,<-Ll in B.
match type of B with evaluate(_,?en)=_=>destruct(YlAK en z w _(M:mapped en)H ltac:(unfold Ya;cbn;reflexivity)B)as(X&Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;assert(Ie:even en)by(destruct Is as(c&C);exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);destruct(Q en y o Ie(YQ _ _ _ _ B(M:mapped(set_locals _(dec_clock s))))Y Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w0+_<=_=>change(room w0)with(room y)end;lia|exact Y2].
Qed.
Lemma eats_floor I p:QeO.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(YgT p s t r Ok M H E(Y4p r S));split;[lia|assumption]. Qed.
Lemma grow_eats:eats(fun _=>True) (Yi guestFn_htab_grow)32.
Proof.
refine(eats_dec _(fun _=>True)_ _ _ _ _ _(fun _ _ _ _=>I)).
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v _ Ev;cbn in Ev;destruct(FLOOKUP(locals s) (strlit "nodecap"))as[[[c]| |]|];cbn in Ev;try discriminate Ev.
injection Ev as<-;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v(c&C)_;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact C]. }
change 32 with(0+(32+0)).
apply eats_alloc;[discriminate|intros;lia|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_alloc;[discriminate| |apply eats_floor;vm_compute;reflexivity].
intros s w(c&C)Ev;cbn[eval]in Ev.
replace w with(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32));[apply odd_nodes|].
cbn in Ev;rewrite C in Ev;cbn in Ev;injection Ev as<-;rewrite ?WORD_ADD_0;reflexivity.
Qed.
Definition grow_flat:N:=Eval vm_compute in match YaW YsM(strlit "htab_grow")with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@Yci F YI(Yi guestFn_htab_grow)grow_flat.
Proof. refine(Ykdp YsM "htab_grow" _ _ YMM _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root(start:state 64 F):Ydd lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yi guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(Yey m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End QdaW.
Module QdaX.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc.
Import QdSb QdSc.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Lemma YlKC {F} (s:state 64 F)y o x:x<>y ->FLOOKUP(res_var(locals s) (y,o))x=FLOOKUP(locals s)x.
Proof. intro D;destruct o;cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite finite_map.DOMSUB_FLOOKUP_THM];destruct(decide _);first[congruence|reflexivity]. Qed.
Lemma YlKD {F} (s:state 64 F)y v:FLOOKUP(locals(set_kvar Local y v s))y=Some v.
Proof. change(set_kvar Local y v s)with(set_var y v s);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YlKE {F} (s:state 64 F)y v x:x<>y ->FLOOKUP(locals(set_kvar Local y v s))x=FLOOKUP(locals s)x.
Proof. intro D;change(set_kvar Local y v s)with(set_var y v s);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YlKF c n k:k=n ->Yl7d c k(addc c n).
Proof. intros ->;apply Yl7f. Qed.
Section Sound.
Variable G:mlstring ->spec.
Variable J:list zenv.
Variable B:N.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Hypothesis Gs:forall f,@spec_ok F f(G f).
Lemma YlKG s f(vs:list(panSem.v 64))body ls rt r t k:mapped s ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->
(exists ps,FLOOKUP Yh f=Some(ps,(body,rt))) /\(forall n,fst(G f)=Some n ->k<=n) /\(forall z v,snd(G f)=Some z ->r=Some(panSem.Return v) ->zeroish v ->k<=z).
Proof.
intros M L E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yh f)as[[ps[b sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-.
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
split;[exists ps;reflexivity|].
refine(Gs f ps b sh D vs(set_locals _(dec_clock s))r t k M eq_refl _ E Nt W).
clear -Sh;induction Sh;constructor;assumption.
Qed.
Section Loop.
Variable q:prog 64.
Variable e:exp 64.
Variable W:zenv ->cost ->option(list(zenv*cost)).
Hypothesis Ws:forall l c out s r t k,W l c=Some out ->mapped s ->holds l s ->evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YI q s=Some k ->concl B c out r t k.
Hypothesis St:stable J W e=true.
Lemma YlKH s r t k:evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e q)s=Some k ->
(exists v,eval s e=Some v/\forall w,v<>ValWord w) \/eval s e=None \/exists w,eval s e=Some(ValWord w) /\
((w=n2w 0/\r=None/\t=s/\k=YI(While e q)) \/
(w<>n2w 0/\clock s<>0/\exists o u j,evaluate(q,dec_clock s)=(o,u) /\source_work YI q(dec_clock s)=Some j/\o<>Some TimeOut/\
((Yk8 o=true/\exists h,evaluate(While e q,u)=(r,t) /\source_work YI(While e q)u=Some h/\k=YI(While e q)+(j+h) /\clock u<clock s) \/
(Yk8 o=false/\(o=Some panSem.Break \/r=o) /\t=u/\k=YI(While e q)+j)))).
Proof.
intros E Nt Wk;rewrite Ya7 in Wk;cbn[work_layer]in Wk;unfold Yam in Wk.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|right;left;reflexivity].
destruct v as[[w]| |];[|left;eexists;split;[reflexivity|intros w X;discriminate X]..].
right;right;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in*.
- left;apply bool_decide_spec in Z;injection Wk as<-;injection E as<- <-;split;[exact Z|split;[reflexivity|split;[reflexivity|lia]]].
- right;split;[intro X;pose proof(proj2(bool_decide_spec(w=n2w 0))X);congruence|].
destruct(N.eqb_spec(clock s)0)as[C0|C0];cbn[negb]in*;[injection E as<- _;contradiction|split;[exact C0|]].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(q,dec_clock s))as[o u]eqn:Q.
rewrite<-?Ya7 in Wk.
destruct(YaL YI q(dec_clock s))as[j Jq];rewrite Jq in Wk.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
exists o,u,j;split;[reflexivity|split;[exact Jq|split;[exact Good|]]].
assert(Ck:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Q)as Lk;cbn in Lk;lia).
destruct o as[[]|];cbn[Yk8]in*;first[left;split;[reflexivity|];destruct(YaL YI(While e q)u)as[h Hh];exists h;split;[exact E|split;[exact Hh|split;[|exact Ck]]];change(source_work YI(While e q)u)with(source_work YI(While e q)u)in Wk;rewrite Hh in Wk;injection Wk as<-;lia|right;split;[reflexivity|];injection E as<- <-;split;[first[left;reflexivity|right;reflexivity]|split;[reflexivity|injection Wk as<-;lia]]].
Qed.
Lemma steady n:forall s r t,clock s<n ->mapped s ->(exists j,List.In j J/\holds j s) ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->concl B None(jexits J e)r t 0.
Proof.
induction n as[|n IH]using N.peano_ind;[intros;lia|];intros s r t Ck M(j&Ij&H)E Nt.
destruct(YaL YI(While e q)s)as[k Wk].
pose proof(proj1(List.forallb_forall _ _)St j Ij)as Sj;cbv beta in Sj.
destruct(YlKH s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> &_)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false j,None);split;[|split;[exact(rf_ok j s e _ H Ev)|exact I]].
unfold jexits;apply List.in_map_iff;exists j;split;[reflexivity|apply List.filter_In;split;[exact Ij|]].
destruct(gk e j)as[[]|]eqn:Gk;try reflexivity;pose proof(gk_ok j s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
- pose proof(rf_ok j s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true j) (dec_clock s))by(exact(Yl7a _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps,W(rf e true j)None=Some ps/\List.forallb(fun b=>inJ J(fst b))ps=true).
{ destruct(gk e j)as[[]|]eqn:Gk;[|pose proof(gk_ok j s e _ _ H Ev Gk);congruence|];(destruct(W(rf e true j)None)as[ps|];[exists ps;split;[reflexivity|exact Sj]|discriminate Sj]). }
destruct Ps as(ps&Wp&In0).
pose proof(Ws _ _ _(dec_clock s)o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp&h2&E2&_&_&Ck2)|(Rp&Ro& -> &_)].
+destruct o as[[]|];try discriminate Rp;cbn[concl]in C;[destruct C|].
destruct C as(a&Ia&Ha&_).
refine(IH u r t ltac:(lia) (YQ _ _ _ _ Q(M:mapped(dec_clock s))) (inJ_ok J _ _ Ha(proj1(List.forallb_forall _ _)In0 a Ia))E2 Nt).
+destruct o as[[]|];try discriminate Rp;cbn[concl]in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn[concl];try exact I.
intro Z;destruct(C Z)as(x&X&_);discriminate X.
Qed.
Lemma YlKI n:forall l c out s r t k,unroll J W e(YI(While e q))n l c=Some out ->mapped s ->holds l s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e q)s=Some k ->concl B c out r t k.
Proof.
induction n as[|n IH];intros l c out s r t k U M H E Nt Wk;[discriminate U|cbn[unroll]in U].
destruct(YlKH s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> & ->)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false l,addc c(YI(While e q)));split;[|split;[exact(rf_ok l s e _ H Ev)|apply Yl7f]].
destruct(gk e l)as[[]|]eqn:Gk.
+pose proof(gk_ok l s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
+injection U as<-;left;reflexivity.
+destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|];[|discriminate U];injection U as<-;left;reflexivity.
- pose proof(rf_ok l s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true l) (dec_clock s))by(exact(Yl7a _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps xs,W(rf e true l) (addc c(YI(While e q)))=Some ps/\every(fun b=>if inJ J(fst b)then Some(jexits J e)else unroll J W e(YI(While e q))n(fst b) (snd b))ps=Some xs/\forall a,List.In a xs ->List.In a out).
{ destruct(gk e l)as[[]|]eqn:Gk;[|pose proof(gk_ok l s e _ _ H Ev Gk);congruence|];(destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|]eqn:Ex;[|discriminate U];injection U as<-;exists ps,xs;split;[reflexivity|split;[exact Ex|intros a Ia;first[exact Ia|right;exact Ia]]]). }
destruct Ps as(ps&xs&Wp&Ex&Sub).
pose proof(Ws _ _ _(dec_clock s)o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp&h2&E2&W2& -> &Ck2)|(Rp&Ro& -> & ->)].
+apply Yl7h.
destruct o as[[]|];try discriminate Rp;cbn[concl]in C;[destruct C|].
destruct C as(a&Ia&Ha&La);destruct(Yl7k _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(YQ _ _ _ _ Q(M:mapped(dec_clock s)))as Mu.
refine(Yl7j B _ oo out r t _(fun b Ib=>Sub b(Sb b Ib))_).
refine(Yl7i B _(snd a)h h2 oo r t La _).
destruct(inJ J(fst a))eqn:Ij.
*injection Go as<-;pose proof(steady(clock u+1)u r t ltac:(lia)Mu(inJ_ok J _ _ Ha Ij)E2 Nt)as Sd.
destruct r as[[]|];cbn[concl]in Sd|-*;try exact Sd.
-- intro Z;destruct(Sd Z)as(x&X&_);discriminate X.
-- destruct Sd as(b&Ib&Hb&_);exists b;split;[exact Ib|split;[exact Hb|]].
unfold jexits in Ib;apply List.in_map_iff in Ib as(j& <- &_);exact I.
*exact(IH _ _ _ u r t h2 Go Mu Ha E2 Nt W2).
+apply Yl7h;destruct o as[[]|];try discriminate Rp;cbn[concl]in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn[concl];try exact I.
exact C.
Qed.
End Loop.
Theorem zw_ok fuel:forall p l c out s r t k,zw G J B fuel l c p=Some out ->mapped s ->holds l s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->concl B c out r t k.
Proof.
induction fuel as[|fuel IH];intros p l c out s r t k Q M H E Nt Wk;[discriminate Q|cbn[zw]in Q].
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- injection Q as<-;rewrite Ya7 in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;injection Wk as<-.
exists(l,addc c(YI panLang.Skip));split;[left;reflexivity|split;[exact H|apply YlKF;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p)as[ps|]eqn:Qp;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
rewrite Ya7 in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;exact I].
rewrite<-?Ya7 in Wk.
change(set_locals(locals s|+ (y,v))s)with(set_var y v s)in*.
destruct(evaluate(p,set_var y v s))as[o z]eqn:Bd;injection E as<- <-.
destruct(YaL YI p(set_var y v s))as[j Jq];rewrite Jq in Wk;injection Wk as<-.
apply Yl7h.
assert(H2:holds(killx y l) (set_var y v s)).
{ apply(Yl7Z l s);[exact H|intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]. }
assert(H3:holds(match ef l e with Some f=>((y,None),f)::killx y l|None=>killx y l end) (set_var y v s)).
{ destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;cbn[kexp eval set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;destruct(decide _);[|congruence];injection U as<-;exact(ef_ok l s e f v H Fe Ev)]. }
pose proof(IH p _ _ _(set_var y v s)o z j Qp M H3 Bd Nt Jq)as C.
destruct o as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(a&Ia&Ha&La);exists(killx y(fst a),snd a);split;[apply List.in_map_iff;exists a;split;[reflexivity|exact Ia]|split;[|exact La]].
apply(Yl7Z(fst a)z);[exact Ha|intros x Dx;exact(YlKC _ y _ x Dx)].
- destruct vk;injection Q as<-;rewrite Ya7 in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
(destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I]);(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;exact I]);injection E as<- <-;injection Wk as<-;
(eexists;split;[left;reflexivity|split;[|apply YlKF;first[reflexivity|apply N.add_0_r]]]);cbn[fst].
+assert(H2:holds(killx y l) (set_kvar Local y v s)).
{ apply(Yl7Z l s);[exact H|intros x Dx;exact(YlKE s y v x Dx)]. }
destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;change(FLOOKUP(locals(set_kvar Local y v s))y=Some u)in U;rewrite YlKD in U;injection U as<-;exact(ef_ok l s e f v H Fe Ev)].
+apply(Yl7a _ s);[reflexivity|exact H].
- injection Q as<-;rewrite Ya7 in Wk;cbn[work_layer]in Wk;injection Wk as<-.
assert(R:r=None \/r=Some panSem.Error).
{ clear -E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto. }
destruct R as[->| ->];[|exact I].
destruct(Yl7c l s t d e M H E)as(_&Hs);eexists;split;[left;reflexivity|split;[exact Hs|apply YlKF;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p1)as[ps|]eqn:Q1;[|discriminate Q].
rewrite Ya7 in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:L1;rewrite<-?Ya7 in Wk;destruct(YaL YI p1 s)as[j Jq];rewrite Jq in Wk.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p1 _ _ _ s o u j Q1 M H L1 No Jq)as C.
destruct o as[o|].
+injection E as<- <-;injection Wk as Kk;assert(Xk:YI(Seq p1 p2)+(j)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply Yl7h;destruct o;cbn[concl]in C|-*;try exact C;destruct C.
+destruct(YaL YI p2 u)as[h Hw];rewrite Hw in Wk;injection Wk as Kk;assert(Xk:YI(Seq p1 p2)+(j+h)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply Yl7h.
destruct C as(a&Ia&Ha&La);destruct(Yl7k _ _ _ Q a Ia)as(oo&Go&Sb).
refine(Yl7j B _ oo out r t _ Sb(Yl7i B _(snd a)j h oo r t La _)).
exact(IH p2 _ _ _ u r t h Go(YQ _ _ _ _ L1 M)Ha E Nt Hw).
- rewrite Ya7 in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:Ev;try solve[injection E as<- <-;exact I].
rewrite<-?Ya7 in Wk.
pose proof(rf_ok l s e w H Ev)as Hr;pose proof(gk_ok l s e w)as Gk.
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
+destruct(YaL YI p2 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply Yl7h.
destruct(gk e l)as[[]|];[pose proof(Gk true H Ev eq_refl)as X;discriminate X|exact(IH p2 _ _ _ s r t j Q M Hr E Nt Jq)|].
destruct(zw _ _ _ _ _ _ p1)as[x|];[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|]eqn:Q2;[|discriminate Q];injection Q as<-.
exact(Yl7j B _ z _ r t j(fun a Ia=>List.in_or_app _ _ _(or_intror Ia)) (IH p2 _ _ _ s r t j Q2 M Hr E Nt Jq)).
+destruct(YaL YI p1 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply Yl7h.
destruct(gk e l)as[[]|];[exact(IH p1 _ _ _ s r t j Q M Hr E Nt Jq)|pose proof(Gk false H Ev eq_refl)as X;discriminate X|].
destruct(zw _ _ _ _ _ _ p1)as[x|]eqn:Q1;[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|];[|discriminate Q];injection Q as<-.
exact(Yl7j B _ x _ r t j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia)) (IH p1 _ _ _ s r t j Q1 M Hr E Nt Jq)).
- destruct(stable _ _ _)eqn:Sb;[|discriminate Q].
exact(YlKI p e(fun l0 c0=>zw G J B fuel l0 c0 p) (fun l0 c0 out0 s0 r0 t0 k0 Q0=>IH p l0 c0 out0 s0 r0 t0 k0 Q0)Sb 5%nat l c out s r t k Q M H E Nt Wk).
- assert(Kd:exists tgt,kind=Some tgt)by(destruct kind;[eauto|discriminate Q]);destruct Kd as([dst hd] & ->).
rewrite Ya7 in Wk;cbn[work_layer]in Wk;unfold YhX in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(YlKG s f vs body ls rt o z j M L Bd Good Jq)as((ps&D) &Fl&Ze).
pose proof(YQ _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;try solve[injection E as<- <-;exact I].
+assert(Wk':k=YI(panLang.Call(Some(dst,hd))f args)+j)by(destruct hd as[[? [? ?]]|];injection Wk as<-;lia);subst k;clear Wk.
destruct(negb _)eqn:Rt in E;[injection E as<- <-;exact I|].
apply negb_false_iff in Rt;apply bool_decide_spec in Rt.
destruct dst as[[[]key]|].
*destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|exact I].
rewrite D in Q.
assert(P:concl B(addc c(YI(panLang.Call(Some(Some(Local,key),hd))f args))) (posts(G f)rt key l(addc c(YI(panLang.Call(Some(Some(Local,key),hd))f args))))None(set_kvar Local key v(set_locals(locals s)z))j).
{ cbn[concl];refine(Yl7l G f rt key l _ s _ v j H Rt _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;exact(YlKE(set_locals(locals s)z)key v x Dx).
- exact(YlKD(set_locals(locals s)z)key v). }
apply Yl7h;destruct hd as[[tag[err hh]]|].
-- destruct(zw _ _ _ _ _ _ hh)as[xs|];[|discriminate Q];injection Q as<-;exact(Yl7j B _ _ _ None _ j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia))P).
-- injection Q as<-;exact P.
*discriminate Q.
*destruct hd as[|];[discriminate Q|];injection Q as<-;injection E as<- <-;apply Yl7h;eexists;split;[left;reflexivity|split;[apply(Yl7a _ s);[reflexivity|exact H]|]];cbn[snd].
destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
+destruct hd as[[tag[err hh]]|];[|injection E as<- <-;exact I].
destruct dst as[[[|]key]|];[|discriminate Q|discriminate Q];rewrite D in Q.
destruct(zw _ _ _ _ _ _ hh)as[xs|]eqn:Qh;[|discriminate Q];injection Q as<-.
destruct(bool_decide(eid=tag))eqn:Tg;[|injection E as<- <-;exact I].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection E as<- <-;exact I].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in Wk;[|injection E as<- <-;exact I].
rewrite<-?Ya7 in Wk.
lazymatch type of E with evaluate(_,?entry)=_=>set(en:=entry)in*end.
destruct(YaL YI hh en)as[h Hw];change(source_work YI hh en)with(source_work YI hh en)in Wk;rewrite Hw in Wk;injection Wk as<-;apply Yl7h.
refine(Yl7j B _ xs _ r t _(fun a Ia=>List.in_or_app _ _ _(or_intror Ia))_).
refine(Yl7i B _(addo(addc c(YI(panLang.Call(Some(Some(Local,key),Some(tag,(err,hh))))f args))) (fst(G f)))j h xs r t _ _).
*destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
*refine(IH hh _ _ _ en r t h Qh Mz _ E Nt Hw).
apply(Yl7Z l s);[exact H|intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- destruct(every _ _)as[ps|]eqn:Ex;[|discriminate Q];injection Q as<-.
rewrite Ya7 in Wk;cbn[work_layer]in Wk;unfold YhX in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(YlKG s f vs body ls rt o z j M L Bd Good Jq)as(_&Fl&Ze).
pose proof(YQ _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;try solve[injection E as<- <-;exact I].
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;exact I].
apply Bool.andb_true_iff in Sh as[S1 _];apply bool_decide_spec in S1.
lazymatch type of Wk with context[source_work _ p ?entry]=>set(en:=entry)in*end.
destruct(YaL YI p en)as[h Hw];rewrite Hw in Wk;injection Wk as<-;apply Yl7h.
destruct(evaluate(p,en))as[o2 yy]eqn:Qe;injection E as<- <-.
assert(P:exists a,List.In a(posts(G f)sh y l(addc c(YI(DecCall y sh f args p)))) /\holds(fst a)en/\Yl7d(addc c(YI(DecCall y sh f args p)))j(snd a)).
{ refine(Yl7l G f sh y l _ s en v j H S1 _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct P as(a&Ia&Ha&La);destruct(Yl7k _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(Yl7i B _(snd a)j h oo o2 yy La(IH p _ _ _ en o2 yy h Go Mz Ha Qe Nt Hw))as C.
destruct o2 as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(b&Ib&Hb&Lb);exists(killx y(fst b),snd b);split;[apply List.in_map_iff;exists b;split;[reflexivity|exact(Sb b Ib)]|split;[|exact Lb]].
apply(Yl7Z(fst b)yy);[exact Hb|intros x Dx;exact(YlKC _ y _ x Dx)].
- injection Q as<-;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;exact I.
- destruct(orb _ _)eqn:Ok;[|discriminate Q];injection Q as<-;rewrite Ya7 in Wk;cbn[work_layer]in Wk;injection Wk as<-;try rewrite N.add_0_r.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(_<=? _)in E;injection E as<- <-;[|exact I];cbn[concl];intro Z;apply orb_true_iff in Ok as[Ok|Ok];[destruct(rnz_ok l s e v H Ok Ev Z)|].
destruct c as[x|];[|discriminate Ok];cbn in Ok;apply N.leb_le in Ok;exists x;split;[reflexivity|exact Ok].
Qed.
End Sound.
End QdaX.
Module QdaY.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Lemma pre_entry {F} root(start:state 64 F)n:Yb3 lean_rate root start run_body n ->YdS lean_rate root start(YhP n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QGI.run_decl)). subst body.
exact(P s R M H).
Qed.
End QdaY.
Module QdaZ.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdTN.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Yb3 witness_rate root start p n ->Yb3 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YgT p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Yea witness_rate root start(QkE.Ycn hot_layers) ->List.Forall(YdS lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdaY QUF QBR.
Definition split_rows price m:=Yii lean_rate(known m sharp_rows)YgN 200 YTp(hot_rows++Yl8o lean_rate m[YhP price]).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YA1 root start f args out) ->List.Forall(YdS lean_rate root start)R ->YFG lean_rate m R split_all=Some n ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl6T s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YRa(YT2 lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YT2 in Q.
destruct(walk_ok lean_rate _ YgN R root start A(YmH root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Yc7 Ypw in YFG lean_rate m(split_rows price m)split_all.
 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaW(Yc7 Ypw)) [(dispatch_name,done_flat)]YfX with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaW(Yc7 Ypw)) [(dispatch_name,done_flat)]YfX=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:YdS lean_rate root start(YhP price) ->
(let m:=Yc7 gs in YFG lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(YbU root start)gs ->Yea witness_rate root start(QkE.Ycn hot_layers) ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Ylv _ _ _ G)_ Check).
unfold split_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Yl8o;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=Yii lean_rate(known m sharp_rows)YgN 200 Y3c[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)YgN(exit_rows m)200[]Ybu.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YmW)].
Lemma revert_exit_checked:YfY(exit_cost(Yc7 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yc7 YaW Ybu walk known YgN.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YbU root start)lower_given ->Yb3 lean_rate root start Ybu revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ YgN _ root start(Ylv _ _ _ G)
(YmH root start)_ 200%nat _[]_ s(Ygv _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdTn.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff lean_rate s YU price).
Theorem finished_dear:YtU YU(Yi guestFn_destroy_storage)YmW ->YoP Yht ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbT _ _ _(Yav _ _(Yav _ _(Yav _ _ Given done_pairs_hold) (Yav _ _ Sm scratch_inside_rounds)) (Yav _ _ hot_environment(Yav _ _ Yl6H undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbU YU s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yea witness_rate YU s(QkE.Ycn hot_layers)).
{ intros f ps body rt n D Q;exact(Ylh _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yea lean_rate YU s(QkE.Ycn[(dispatch_name,done_flat)])).
{ apply YHG.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yke1 in D;injection D as _<- _;exact(marked_dispatch _ _ Ypw pre_new done_flat(QdaY.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YOl _ _ _ Gm)as Env.
assert(GU:List.Forall(YbU YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YgH _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbU YU s)new_given).
{ constructor;[|exact G].
refine(YgH _ _ "incorporate_child_on_success" YYa scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbU YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YgH _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbU YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq YfX Ybu) (Ya0 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfX Ybu)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfX Ybu) (1+(28+revert_exit_flat))eq_refl _).
refine(Yl62 _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya0 s)))Hu).
Qed.
End QdaZ.
Module Qdaa.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdTN.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Yb3 witness_rate root start p n ->Yb3 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YgT p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Yea witness_rate root start(QkE.Ycn hot_layers) ->List.Forall(YdS lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdaY QUF QBR QdaZ QPF QP5.
Definition restore_given:=List.app QPF.new_given[(strlit "state_restore",YMj)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YmW)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yc7 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfY(exit_cost(Yc7 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yc7 YaW Ybu walk known YgN.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YbU root start)lower_given ->Yb3 lean_rate root start Ybu revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ YgN _ root start(Ylv _ _ _ G)
(YmH root start)_ 200%nat _[]_ s(Ygv _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdTn.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff lean_rate s YU price).
Theorem finished_dear:YtU YU(Yi guestFn_destroy_storage)YmW ->YoP Yht ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbT _ _ _(Yav _ _(Yav _ _(Yav _ _ Given done_pairs_hold) (Yav _ _ Sm scratch_inside_rounds)) (Yav _ _ hot_environment(Yav _ _ Yl6H undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbU YU s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yea witness_rate YU s(QkE.Ycn hot_layers)).
{ intros f ps body rt n D Q;exact(Ylh _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yea lean_rate YU s(QkE.Ycn[(dispatch_name,done_flat)])).
{ apply YHG.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yke1 in D;injection D as _<- _;exact(marked_dispatch _ _ Ypw pre_new done_flat(QdaY.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YOl _ _ _ Gm)as Env.
assert(GU:List.Forall(YbU YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YgH _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbU YU s)new_given).
{ constructor;[|exact G].
refine(YgH _ _ "incorporate_child_on_success" YYa scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbU YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YgH _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbU YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq YfX Ybu) (Ya0 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfX Ybu)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfX Ybu) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(Yl62 _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya0 s)))Hu).
Qed.
End Qdaa.
Module Qdab.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaY.
Import QyP.
 
Import Q1E.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=Ykdz trie_given(YOJ trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaW leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaW leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app Ypw[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate(known(Yc7 extras)sharp_rows)YgN 100%nat[] (Yi guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=Yii lean_rate(known(Yc7 extras)sharp_rows)YgN 200 names[(strlit "ws_get_account_optional",([top],66322741437990));YhP pre_new].
End Qdab.
Module Qdac.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdTN.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Import QdaY QUF QBR QdaZ QPF QP5.
Import Qdaa QcW Qfg QdTn.
Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbP s t j ->j+rate*room t<=price+rate*room s).
End Qdac.
Module Qdad.
Import QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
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
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi.
Open Scope N_scope.
Import ListNotations.
Import QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QY5 QC4 QkE QdVm Q0p QdY1 QdY4 QdYA Qdac QdY9 QdaP Q1R.
Theorem hot_frames_from rate cheap dear terminal middle high clean:middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->covered_starts(fun _ _ s0 k=>YRm QG.entry_call(set_clock k s0)rate middle) ->cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>YlFW QG.entry_call(set_clock k s0)rate cheap) ->YF9 rate YU terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff rate s YU high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->Yb3 rate Yai sys(Yi guestFn_run_frames) (ledger_total cheap dear terminal YDh(YDh+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS(Yav _ _ Split(Yav _ _ Med Cl)))(Yav _ _(Yav _ _(Yav _ _ Dear Done)Ykz7)
(Yav _ _ YcZ(YkjQ _ 3(Yav _ _ YcZ Yfy)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold YfC in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ Y02 cheap dear terminal rate _ _(Ylh rate _ _ Yai sys YU terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdaP.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(Yn _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(YlFH s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YG1 _ _ _ P L)_)));lia.
Qed.
End Qdad.
Module Qdae.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaY.
Import QyP Qdab.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match Yk9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YfY(Yk9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdae.
Module Qdaf.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaY.
Import QyP Qdab.
Local Opaque grow Yk9 Yc7 known Yii.
Import Q1E.
Lemma leaf_given {F} root(start:state 64 F):YbU root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YbU root start)trie_given).
{ constructor;[refine(YgH _ _ "trie_lookup" _ _ _(Ye1 _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Yke5 root start trie_given(YOJ trie_given)(strlit "ws_account_leaf")
(Y1u root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(YbU root start)extras ->YdS lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yi guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Ylv root start extras G) (YmH root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import Qdae QdY1 QdY4 QdYA.
Theorem quick_given quick_price(checked:YfY(Yk9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YoP Yht ->covered_starts(fun _ _ s0 k=>YlFW QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(YbT _ _ _(Yav _ _ G(Yav _ _ YES done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbU YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YgH _ _ "calculate_blob_gas_price" _ _ _(Ye1 _ _ _ _(QdXw.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Yl8p YU s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price
Gm _(Ygv _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ysc;[exact(Ylv _ _ _ Gm)|apply YmH|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdaf.
Module Qdag.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaY.
Import QyP Qdab.
Definition quick_price:N:=Eval vm_compute in match Yk9 account_rates lean_rate extras[84;85;240;245]YNX with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YfY(Yk9 account_rates lean_rate extras[84;85;240;245]YNX)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdag.
Module Qdah.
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
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Import QdaY.
Import QyP Qdab.
Local Opaque grow Yk9 Yc7 known Yii.
Import Q1E.
Lemma leaf_given {F} root(start:state 64 F):YbU root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YbU root start)trie_given).
{ constructor;[refine(YgH _ _ "trie_lookup" _ _ _(Ye1 _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Yke5 root start trie_given(YOJ trie_given)(strlit "ws_account_leaf")
(Y1u root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(YbU root start)extras ->YdS lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yi guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Ylv root start extras G) (YmH root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:YfY(Yk9 account_rates lean_rate extras[84;85;240;245]YNX)quick_price=true):YoP Yht ->covered_starts(fun _ _ s0 k=>YRm QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(YbT _ _ _(Yav _ _ G(Yav _ _ YES done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbU YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YgH _ _ "calculate_blob_gas_price" _ _ _(Ye1 _ _ _ _(QdXw.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Yl8p YU s account_rates lean_rate extras[84;85;240;245]YNX quick_price
Gm _(Ygv _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ysc;[exact(Ylv _ _ _ Gm)|apply YmH|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdah.
Module Qdai.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb Qy2 QT Qaw Qay QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaZ QPF QP5 Qdaa QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN QdaY QyP Qdab QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdTN QdUB QdaY QdaZ Qdad Q0p Qdae Qdaf Qdaa Q1R Qdac.
Import Qdab Qdag QdaZ Qdac Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import list.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import words alignment.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
 
Definition quick_low:Yos:=YsM|+(strlit"u256_divmod",Yl9q)|+(strlit"u256_div",Yl9s)|+(strlit"u256_mod",Yl9w)|+(strlit"u256_mulmod",Y0c)|+(strlit"u256_addmod",Y0c)|+(strlit"fn_mul",YlA2)|+(strlit"trie_lookup",Q1E.trie_lookup_price).
Lemma quick_low_env F:@Ydt F(YaW quick_low).
Proof.
unfold quick_low.
refine(YIV _ _ _ _ _);[|refine(named "trie_lookup" (Yi guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(Q1E.trie_lookup_work F)]].
refine(YIV _ _ _ _ _);[|refine(named "fn_mul" (Yi guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(YlA3 F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_addmod" (Yi guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(YlA1 F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_mulmod" (Yi guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(YlA0 F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_mod" (Yi guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Yl9x F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_div" (Yi guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(Yl9t F)]].
refine(YIV _ _ _ _ _);[|refine(named "u256_divmod" (Yi guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(Yl9r F)]].
exact(@YMM F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");Do(Row 400 "memeq" [top;top;(0,0)]);Do(Row 400 "memeq" [top;top;(8,8)]);Do(Row 400 "memeq" [top;top;(16,16)]);Do(Row 400 "memeq" [top;top;(20,20)]);Do(Row 400 "memeq" [top;top;(32,32)]);Do(Row 400 "memeq" [top;top;(40,40)]);Do(Row 400 "memeq" [top;top;(48,48)]);Do(Row 400 "memeq" [top;top;(52,52)]);Do(Row 400 "memeq" [top;top;(56,56)]);Do(Sink 300 "memeq");Do(Sink 300 "htab_has");Do(Sink 300 "is_warm_address");Do(Sink 300 "access_gas_cost");Do(Sink 300 "trap_with");Do(Sink 300 "alloc");Do(Row 400 "memcpy" [top;top;(0,0)]);Do(Row 400 "memcpy" [top;top;(1,1)]);Do(Row 400 "memcpy" [top;top;(3,3)]);Do(Row 400 "memcpy" [top;top;(8,8)]);Do(Row 400 "memcpy" [top;top;(12,12)]);Do(Row 400 "memcpy" [top;top;(20,20)]);Do(Row 400 "memcpy" [top;top;(21,21)]);Do(Row 400 "memcpy" [top;top;(24,24)]);Do(Row 400 "memcpy" [top;top;(28,28)]);Do(Row 400 "memcpy" [top;top;(32,32)]);Do(Row 400 "memcpy" [top;top;(40,40)]);Do(Row 400 "memcpy" [top;top;(44,44)]);Do(Row 400 "memcpy" [top;top;(48,48)]);Do(Row 400 "memcpy" [top;top;(52,52)]);Do(Row 400 "memcpy" [top;top;(56,56)]);Do(Row 400 "memcpy" [top;top;(64,64)]);Do(Row 400 "memcpy" [top;top;(76,76)]);Do(Row 400 "memcpy" [top;top;(80,80)]);Do(Row 400 "memcpy" [top;top;(88,88)]);Do(Row 400 "memcpy" [top;top;(96,96)]);Do(Row 400 "memcpy" [top;top;(112,112)]);Do(Row 400 "memcpy" [top;top;(144,144)]);Do(Row 400 "memcpy" [top;top;(160,160)]);Do(Row 400 "memcpy" [top;top;(184,184)]);Do(Row 400 "memcpy" [top;top;(192,192)]);Do(Sink 300 "memcpy");Do(Sink 300 "htab_grow");Do(Sink 300 "htab_new_node");Do(Sink 300 "htab_new_leaf");Do(Sink 300 "htab_first_diff");Do(Sink 300 "htab_new_internal");Do(Sink 300 "htab_set");Do(Sink 300 "htab_get");Do(Sink 300 "record_pre_state_read");Do(Sink 300 "heap_mark");Do(Row 400 "memzero" [top;(8,8)]);Do(Row 400 "memzero" [top;(12,12)]);Do(Row 400 "memzero" [top;(16,16)]);Do(Row 400 "memzero" [top;(20,20)]);Do(Row 400 "memzero" [top;(24,24)]);Do(Row 400 "memzero" [top;(32,32)]);Do(Row 400 "memzero" [top;(63,63)]);Do(Row 400 "memzero" [top;(64,64)]);Do(Row 400 "memzero" [top;(80,80)]);Do(Row 400 "memzero" [top;(88,88)]);Do(Row 400 "memzero" [top;(96,96)]);Do(Row 400 "memzero" [top;(104,104)]);Do(Row 400 "memzero" [top;(120,120)]);Do(Row 400 "memzero" [top;(128,128)]);Do(Row 400 "memzero" [top;(136,136)]);Do(Row 400 "memzero" [top;(176,176)]);Do(Row 400 "memzero" [top;(192,192)]);Do(Row 400 "memzero" [top;(200,200)]);Do(Row 400 "memzero" [top;(248,248)]);Do(Row 400 "memzero" [top;(256,256)]);Do(Row 400 "memzero" [top;(280,280)]);Do(Sink 300 "memzero");Do(Sink 300 "keccak_f1600");Do(Sink 300 "keccak_absorb_block");Do(Row 400 "keccak256" [top;(20,20);top]);Do(Row 400 "keccak256" [top;(24,24);top]);Do(Row 400 "keccak256" [top;(32,32);top]);Do(Row 400 "keccak256" [top;(64,64);top]);Do(Sink 300 "keccak256");Do(Row 400 "key_to_nibbles" [top;(20,20);top]);Do(Row 400 "key_to_nibbles" [top;(32,32);top]);Do(Sink 300 "key_to_nibbles");Do(Sink 300 "mpt_fail");Do(Sink 300 "trie_walk");Do(Sink 300 "trie_lookup");Do(Sink 300 "heap_release");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_fail");Do(Sink 300 "rlp_read_length");Do(Sink 300 "rlp_item_header");Do(Sink 300 "scratch_mark");Do(Sink 300 "scratch_release");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "rlp_list_count");Do(Sink 300 "rlp_item");Do(Sink 300 "rlp_decode_fully");Do(Sink 300 "rlp_item_total_unchecked");Do(Sink 300 "rlp_list_to_slices");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "acct_new");Do(Sink 300 "acct_empty");Do(Sink 300 "get_account");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "acct_copy");Do(Sink 300 "u256_is_zero");Do(Sink 300 "acct_is_empty");Do(Sink 300 "add_sat");Do(Sink 300 "bswap64");Do(Sink 300 "address_to_u256");Do(Sink 300 "bit_length64");Do(Sink 300 "be_top_bit");Do(Sink 300 "block_env");Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);Do(Sink 300 "buffer_read");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "sk_make");Do(Sink 300 "nodedb_lookup");Do(Sink 300 "ws_get_code");Do(Sink 300 "get_code");Do(Sink 300 "ext_code_of");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "calculate_message_call_gas");Do(Sink 300 "ceil32");Do(Sink 300 "charge_gas");Do(Sink 300 "charge_state_gas");Do(Sink 300 "sat_word");Do(Sink 300 "words_of");Do(Sink 300 "mul64x64");Do(Sink 300 "memory_gas_cost");Do(Sink 300 "extend_memory_cost1");Do(Sink 300 "frame_mem_alloc");Do(Sink 300 "extend_memory");Do(Sink 300 "charge_with_memory");Do(Sink 300 "check_gas");Do(Sink 300 "scratch_alloc");Do(Sink 300 "msg_new_scratch");Do(Sink 300 "child_message");Do(Sink 300 "code_imm");Do(Sink 300 "compact_to_nibbles");Do(Sink 300 "rlp_be_len");Do(Sink 300 "rlp_put_be");Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_header_len");Do(Sink 300 "rlp_list_header_len");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "compute_create2_contract_address");Do(Sink 300 "compute_jumpdests");Do(Sink 300 "stack_pop");Do(Sink 300 "pc_add");Do(Sink 300 "copy_from_buffer");Do(Sink 300 "jset");Do(Sink 300 "set_account");Do(Sink 300 "htab_item");Do(Sink 300 "htab_del");Do(Sink 300 "jdel");Do(Sink 300 "destroy_storage");Do(Sink 300 "destroy_account");Do(Sink 300 "modify_state_commit");Do(Sink 300 "set_code");Do(Sink 300 "create_finish");Do(Sink 300 "min");Do(Sink 300 "credit_state_gas_refund");Do(Sink 300 "decode_single");Do(Sink 300 "decode_witness_to_mpt");Do(Sink 300 "u256_to_digits");Do(Sink 300 "digits_len");Do(Sink 300 "digits_to_u256");Do(Sink 300 "div64by32");Do(Sink 300 "nlz32");Do(Sink 300 "divmnu");Do(Sink 300 "digits_divmod");Do(Sink 300 "st_be32");Do(Sink 300 "st_be64");Do(Sink 300 "u256_to_be32");Do(Sink 300 "lst_push");Do(Sink 300 "log_append");Do(Sink 300 "emit_transfer_log");Do(Sink 300 "extend_memory_cost2");Do(Sink 300 "state_restore");Do(Sink 300 "refill_frame_state_gas");Do(Sink 300 "frame_halt");Do(Sink 300 "htab_truncate");Do(Sink 300 "rollback_child_access");Do(Sink 300 "incorporate_child_on_error");Do(Sink 300 "set_retdata");Do(Sink 300 "stack_push");Do(Sink 300 "htab_union_into");Do(Sink 300 "incorporate_child_on_success");Do(Sink 300 "frame_mem_release");Do(Sink 300 "frame_exception");Do(Sink 300 "frame_mem_mark");Do(Sink 300 "lst_new_scratch");Do(Sink 300 "htab_new_scratch");Do(Sink 300 "htab_count");Do(Sink 300 "frame_new");Do(Sink 300 "frame_open");Do(Sink 300 "u256_lt");Do(Sink 300 "u256_sub");Do(Sink 300 "u256_add");Do(Sink 300 "move_ether");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "state_snapshot");Do(Sink 300 "mark_account_created");Do(Sink 300 "increment_nonce");Do(Sink 300 "warm_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "stor_lookup");Do(Sink 300 "ws_storage_trie");Do(Sink 300 "ws_get_storage");Do(Sink 300 "get_storage");Do(Sink 300 "get_storage_original");Do(Sink 300 "get_transient_storage");Do(Sink 300 "htab_new");Do(Sink 300 "is_valid_jumpdest");Do(Sink 300 "is_warm_storage_key");Do(Sink 300 "iso_horner_fp");Do(Sink 300 "iso_horner_fp2");Do(Sink 300 "iso_map_g1");Do(Sink 300 "iso_map_g2");Do(Sink 300 "swu_sqrt_division_fp2");Do(Sink 300 "swu_g2");Do(Sink 300 "map_fp2_to_g2");Do(Sink 300 "swu_sqrt_division_fp");Do(Sink 300 "swu_g1");Do(Sink 300 "map_fp_to_g1");Do(Sink 300 "max");Do(Sink 300 "node_new_branch");Do(Sink 300 "node_new_ext");Do(Sink 300 "node_new_hashed");Do(Sink 300 "node_new_leaf");Do(Sink 300 "op_add");Do(Sink 300 "u256_add_carry");Do(Sink 300 "udivmod");Do(Sink 300 "u256_divmod");Do(Sink 300 "u256_mod");Do(Sink 300 "u256_addmod");Do(Sink 300 "op_addmod");Do(Sink 300 "op_address");Do(Sink 300 "op_and");Do(Sink 300 "to_address_masked");Do(Sink 300 "warm_after_charge");Do(Sink 300 "op_balance");Do(Sink 300 "op_basefee");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_blobhash");Do(Sink 300 "track_ancestor_access");Do(Sink 300 "op_blockhash");Do(Sink 300 "u256_limb");Do(Sink 300 "u256_byte");Do(Sink 300 "stack_push_word");Do(Sink 300 "op_byte");Do(Sink 300 "op_calldatacopy");Do(Sink 300 "op_calldataload");Do(Sink 300 "op_calldatasize");Do(Sink 300 "op_caller");Do(Sink 300 "op_callvalue");Do(Sink 300 "op_chainid");Do(Sink 300 "u256_bit_length");Do(Sink 300 "op_clz");Do(Sink 300 "op_codecopy");Do(Sink 300 "op_codesize");Do(Sink 300 "op_coinbase");Do(Sink 300 "require_not_static");Do(Sink 300 "op_stop");Do(Sink 300 "u256_mul");Do(Sink 300 "op_mul");Do(Sink 300 "op_sub");Do(Sink 300 "u256_div");Do(Sink 300 "op_div");Do(Sink 300 "u256_neg");Do(Sink 300 "u256_abs");Do(Sink 300 "u256_sdiv");Do(Sink 300 "op_sdiv");Do(Sink 300 "op_mod");Do(Sink 300 "u256_smod");Do(Sink 300 "op_smod");Do(Sink 300 "u256_mul_full");Do(Sink 300 "u256_mulmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_byte_length");Do(Sink 300 "u256_bit");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_shl");Do(Sink 300 "u256_or");Do(Sink 300 "u256_not");Do(Sink 300 "u256_and");Do(Sink 300 "u256_signextend");Do(Sink 300 "op_signextend");Do(Sink 300 "stack_push_bool");Do(Sink 300 "op_lt");Do(Sink 300 "u256_gt");Do(Sink 300 "op_gt");Do(Sink 300 "u256_slt");Do(Sink 300 "op_slt");Do(Sink 300 "u256_sgt");Do(Sink 300 "op_sgt");Do(Sink 300 "u256_eq");Do(Sink 300 "op_eq");Do(Sink 300 "op_iszero");Do(Sink 300 "op_or");Do(Sink 300 "op_xor");Do(Sink 300 "op_not");Do(Sink 300 "op_shl");Do(Sink 300 "u256_shr");Do(Sink 300 "op_shr");Do(Sink 300 "u256_sar");Do(Sink 300 "op_sar");Do(Sink 300 "op_keccak");Do(Sink 300 "op_origin");Do(Sink 300 "op_gasprice");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_returndatasize");Do(Sink 300 "op_returndatacopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_timestamp");Do(Sink 300 "op_number");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_gaslimit");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_slotnum");Do(Sink 300 "op_pop");Do(Sink 300 "op_mload");Do(Sink 300 "op_mstore");Do(Sink 300 "op_mstore8");Do(Sink 300 "warm_storage_key");Do(Sink 300 "op_sload");Do(Sink 300 "set_storage");Do(Sink 300 "op_sstore");Do(Sink 300 "op_jump");Do(Sink 300 "op_jumpi");Do(Sink 300 "op_pc");Do(Sink 300 "op_msize");Do(Sink 300 "op_gas");Do(Sink 300 "op_jumpdest");Do(Sink 300 "op_tload");Do(Sink 300 "set_transient_storage");Do(Sink 300 "op_tstore");Do(Sink 300 "op_mcopy");Do(Sink 300 "op_push");Do(Sink 300 "op_dup");Do(Sink 300 "stack_swap_positions");Do(Sink 300 "op_swap");Do(Sink 300 "op_log");Do(Sink 300 "op_dupn");Do(Sink 300 "op_swapn");Do(Sink 300 "op_exchange");Do(Sink 300 "op_return");Do(Sink 300 "op_revert");Do(Sink 300 "op_selfdestruct");Do(Sink 300 "rmd_f");Do(Sink 300 "rmd_k");Do(Sink 300 "rmd_kp");Do(Sink 300 "st_le32");Do(Sink 300 "st_le64");Do(Sink 300 "u256_fits_word");Do(Sink 300 "u256_from_word")].
Definition fixed:state2:=List.fold_left(Ykbp trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply Ykbr;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YVO F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known Yc7 all_loops YlAA.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(Yc7 P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in YlAA(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(YbU root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Ylv root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YG5 root start op_loops.
Proof.
exact(Ykbg root start _(YlAB F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End Qdai.
Module Qdaj.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Q3m QwE Qqd QIp QjZ Qyn Qoe Qwx QcB QbM Qw9 QdIs QdYP.
Open Scope N_scope.
Local Opaque evaluate Yh source_work affine_prices.
 
Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yh(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yi guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCV:match YaW(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ygf room_cost).
Proof.
apply(YxX F _ _ _ _ _ alloc_lookup);pose proof YiCV as Q;destruct(YaW(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Y9j 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ygf room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yje.
Lemma count_all(p len:word 64)k:k<=count_steps(Ypd(w2n p)0(w2n len)) ->k<=count_steps Yje.
Proof. pose proof(YkRO(w2n p) (w2n len) (Ymh p) (N.lt_le_incl _ _(Ymh len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygf,priced].
Theorem item_price:@Yci F YI(Yi guestFn_rlp_item)item_cost.
Proof.
refine(YsU F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yci F YI(Yi guestFn_rlp_list_count) (count_steps Yje).
Proof.
refine(YsU F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yje in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Yfm(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydt F(YaW decode_table).
Proof.
apply set_price;[exact(Y9j 0)|intros ps p sh D].
assert(Q:FLOOKUP Yh(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match YdL(YaW decode_table) (Yi guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yci F YI(Yi guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(YdL _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Ye8 _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yje,item_cost,decode_cost).
End Qdaj.
Module Qdak.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc.
Import QdSb QdSc.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
Import words.
Import Qbb Qy2 QT Qaw Qay QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaZ QPF QP5 Qdaa QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN QdaY QyP Qdab QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdTN QdUB QdaY QdaZ Qdad Q0p Qdae Qdaf Qdaa Q1R Qdac.
Import Qdab Qdag QdaZ Qdac Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc Qdai QdSb QdSc QdaX.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition entry_facts(ps:list(varname*shape)):zenv:=List.map(fun p=>((fst p,None),Wd))ps.
Definition all_words(ps:list(varname*shape)):bool:=List.forallb(fun p=>match snd p with One=>true|_=>false end)ps.
Definition fully_new:N:=Eval vm_compute in Qdaj.decode_cost.
Definition YlKJ:mlstring ->spec:=let m:=fst fixed in fun f=>(if YgP f(strlit "rlp_decode_fully")then Some fully_new else YaW m f,None).
Definition put_spec f z(G:mlstring ->spec):mlstring ->spec:=fun g=>if YgP g f then(None,Some z)else G g.
Definition walked G J B f:bool:=match FLOOKUP Yh f with Some(ps,(b,_))=>andb(all_words ps) (match zw G J B 100(entry_facts ps) (Some 0)b with Some _=>true|None=>false end)|None=>false end.
Definition zstep:N:=51200000000000.
Definition zbody:N:=51200000100000.
Definition zmpt:N:=51200000200000.
Definition znode:N:=51200000300000.
Definition G1:=put_spec(strlit "_decode_step")zstep YlKJ.
Definition G2:=put_spec(strlit "_decode_witness_node_body")zbody G1.
Definition G3:=put_spec(strlit "_decode_witness_node_mpt")zmpt G2.
Definition YlKK c:key*fact:=((strlit "mode",None),K(n2w c)).
Definition YlKL:list zenv:=List.app(List.map(fun c=>[((strlit "top",None),NZ);((strlit "go",None),NZ);YlKK c]) [0;1;2]) [[((strlit "result",None),NZ);YlKK 0]].
Eval vm_compute in(YaW(fst fixed) (strlit "rlp_decode_fully"),YaW(fst fixed) (strlit "scratch_release"),YaW(fst fixed) (strlit "mpt_fail"),YaW(fst fixed) (strlit "scratch_mark")).
Lemma step_checked:walked YlKJ[]zstep(strlit "_decode_step")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlKM:walked G1 YlKL zbody(strlit "_decode_witness_node_body")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlKN:walked G2[]zmpt(strlit "_decode_witness_node_mpt")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlKO:walked G3[]znode(strlit "_decode_witness_node")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yh source_work fixed zw.
Section Specs.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma YlKP ns:forall(vs:list(panSem.v 64)) (m:finite_map.fmap mlstring(panSem.v 64))x v,FLOOKUP(m|++ZIP(ns,vs))x=Some v ->List.In v vs \/FLOOKUP m x=Some v.
Proof.
induction ns as[|n ns IH];intros vs m x v Q;[destruct vs;right;exact Q|].
destruct vs as[|w vs];[right;exact Q|].
change(FLOOKUP((m|+ (n,w)) |++ZIP(ns,vs))x=Some v)in Q.
destruct(IH _ _ _ _ Q)as[I0|L];[left;right;exact I0|rewrite FLOOKUP_UPDATE in L;destruct(decide _);[injection L as ->;left;left;reflexivity|right;exact L]].
Qed.
Lemma YlKQ ps(vs:list(panSem.v 64))s:locals s=FEMPTY|++ZIP(List.map fst ps,vs) ->List.Forall2(fun p v=>snd p=shape_of v)ps vs ->all_words ps=true ->holds(entry_facts ps)s.
Proof.
intros L Sh W k f v I0 E;unfold entry_facts in I0;apply List.in_map_iff in I0 as([x sh] & [= <- <-] &_).
cbn[kexp eval]in E;rewrite L in E.
destruct(YlKP _ _ _ _ _ E)as[Iv|Bad];[|rewrite FLOOKUP_EMPTY in Bad;discriminate Bad].
assert(One0:shape_of v=One).
{ clear -Sh W Iv;unfold all_words in W;induction Sh as[|p w ps vs P _ IH];[destruct Iv|].
cbn[List.forallb]in W;apply andb_true_iff in W as[W1 W2];destruct Iv as[->|Iv];[rewrite<-P;destruct(snd p);[reflexivity|discriminate W1..]|exact(IH W2 Iv)]. }
destruct v as[[w]| |];try discriminate One0;exists w;reflexivity.
Qed.
Lemma flat_ok f:@spec_ok F f(YlKJ f).
Proof.
intros ps body rt D vs s r t k M _ _ E Nt W;split;[|intros z v Q;discriminate Q].
intros n Q;unfold YlKJ in Q;cbn[fst]in Q;destruct(Yey f(strlit "rlp_decode_fully"))as[->|_].
- injection Q as<-.
assert(Dc:FLOOKUP Yh(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_decode_fully,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Dc in D;injection D as _<- _;exact(Qdaj.decode_price F s r t k M E Nt W).
- exact(proj1(fixed_good F)f _ _ _ _ D Q s r t k M E Nt W).
Qed.
Lemma YlKR G J B f:(forall g,@spec_ok F g(G g)) ->walked G J B f=true ->@spec_ok F f(None,Some B).
Proof.
intros Gs Q ps body rt D vs s r t k M L Sh E Nt W;split;[intros n X;discriminate X|].
intros z v[= <-] ->Z;unfold walked in Q;rewrite D in Q;apply andb_true_iff in Q as[Wo Q].
destruct(zw _ _ _ _ _ _ body)as[out|]eqn:Zw;[|discriminate Q].
destruct(zw_ok G J B Gs 100%nat body _ _ _ s _ t k Zw M(YlKQ ps vs s L Sh Wo)E Nt W Z)as(x& [= <-] &Le);exact Le.
Qed.
Lemma put_ok f z G:(forall g,@spec_ok F g(G g)) ->@spec_ok F f(None,Some z) ->forall g,@spec_ok F g(put_spec f z G g).
Proof. intros Gs S0 g;unfold put_spec;destruct(Yey g f)as[->|_];[exact S0|exact(Gs g)]. Qed.
Lemma G1_ok:forall g,@spec_ok F g(G1 g).
Proof. exact(put_ok _ _ _ flat_ok(YlKR _ _ _ _ flat_ok step_checked)). Qed.
Lemma G2_ok:forall g,@spec_ok F g(G2 g).
Proof. exact(put_ok _ _ _ G1_ok(YlKR _ _ _ _ G1_ok YlKM)). Qed.
Lemma G3_ok:forall g,@spec_ok F g(G3 g).
Proof. exact(put_ok _ _ _ G2_ok(YlKR _ _ _ _ G2_ok YlKN)). Qed.
Theorem YlKS:@spec_ok F(strlit "_decode_witness_node") (None,Some znode).
Proof. exact(YlKR _ _ _ _ G3_ok YlKO). Qed.
End Specs.
End Qdak.
Module Qdal.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb Qy2 QT Qaw QZ Qay Qap QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qac QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaK QPF QP5 QdaL QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH QdaI QyP QdaM.
Import Q1E.
Import panSem.
Import panProps.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb Qad QbI QTs QSz.
Import List.
Import words alignment.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc QdTn QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdaH QdaN QdaI QdaK QdaQ Q0p QdaR QdaS QdaL Q1R QdaO.
Import QdaM QdaT QdaK QdaO Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QTN Qrc QvG QdaV.
Import QdaW.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition tab_names:=List.map(fun f=>(strlit f,tops f))["htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"jset";"set_account";"mark_account_created";"record_pre_state_read";"warm_address";"warm_after_charge";"warm_storage_key";"get_code";"set_transient_storage"].
Definition late_names:=List.map(fun f=>(strlit f,tops f))["compute_contract_address";"get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"destroy_storage";"destroy_account";"modify_state_commit";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_storage";"get_storage_original";"set_storage";"op_sload";"op_sstore"].
Definition decode_fee_of:=match QkE.Ycn QdaD.hot_layers(strlit "_decode_witness_node")with Some n=>n|None=>0 end.
Definition decode_fee:=Eval vm_compute in decode_fee_of.
Definition fast_fee_of:=match grow lean_rate(op_rows extras)op_loops 100%nat[] (Yi guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:YfY(grow lean_rate(op_rows extras)op_loops 100%nat[] (Yi guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:Ydi:=(strlit "ws_get_account_optional",([top],fast_fee)).
Definition decode_row:Ydi:=(strlit "_decode_witness_node",([top;top;top],decode_fee)).
Definition op_paid T X:=Yii lean_rate T X 200 late_names(ws_row::Yii lean_rate T X 200 tab_names[YhP pre_new;decode_row]).
Definition op_base T X P:=Ylb lean_rate T X P 200 late_names(ws_row::Ylb lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition op_mid T X P:=Ylb lean_rate T X P 200 Y8o(op_base T X P).
Definition op_high T X P:=Ylb lean_rate T X P 200 YTp(op_mid T X P).
Definition op_exit T X P:=Ylb lean_rate T X P 200 Y3c(op_base T X P).
Definition op_arm T X P R a:=awalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Definition mid_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_mid T X P))YNX.
Definition mid_flat_of:=match mid_most with Some n=>n|None=>0 end.
Definition mid_flat:=Eval vm_compute in mid_flat_of.
Print mid_flat.
Lemma mid_checked:YfY mid_most mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition high_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_high T X P))split_all.
Definition high_flat_of:=match high_most with Some n=>n|None=>0 end.
Definition high_flat:=Eval vm_compute in high_flat_of.
Print high_flat.
Definition op_select R:=awalk lean_rate(op_rows extras)op_loops[]R 200[]YfX.
Definition select_flat_of:=match op_select[(dispatch_name,([top],high_flat))]with Some n=>n|None=>0 end.
Definition select_flat:=Eval vm_compute in select_flat_of.
Print select_flat.
Definition exit_given:=List.app extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
Definition exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=op_paid(op_rows extras)X in awalk lean_rate T X P(op_exit T X P)200[]Ybu.
Definition exit_flat_of:=match exit_quote with Some n=>n|None=>0 end.
Definition exit_flat:=Eval vm_compute in exit_flat_of.
Print exit_flat.
Lemma exit_checked:YfY exit_quote exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yh guestAst source_work fixed fixed_rows sharp_rows known Yc7 walk awalk op_rows op_loops Yii Ylb grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)extras.
Hypothesis Pre:YdS lean_rate root start(YhP pre_new).
Hypothesis Hot:Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers).
Lemma decode_holds:YdS lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:QkE.Ycn QdaD.hot_layers(strlit "_decode_witness_node")=Some decode_fee)by(vm_compute;reflexivity).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:QeO.floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(QdaK.hot_rate_lift root start body _ B P s Site M H).
Qed.
Lemma ws_holds:YdS lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yi guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start)100%nat _[]_ s(Ygv _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
Lemma paid_hold:List.Forall(YdS lean_rate root start) (op_paid(op_rows extras)op_loops).
Proof.
unfold op_paid;apply Ysc;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact ws_holds|]].
apply Ysc;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact decode_holds|constructor]]].
Qed.
Lemma base_hold P:List.Forall(YbU root start)P ->List.Forall(Ydd lean_rate root start) (op_base(op_rows P)op_loops(op_paid(op_rows extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof paid_hold as Q.
unfold op_base;apply YlAU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(Y6e _ _ _ _ ws_holds)|]].
apply YlAU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(Y6e _ _ _)Q).
Qed.
Lemma mid_hold:List.Forall(Ydd lean_rate root start) (op_mid(op_rows extras)op_loops(op_paid(op_rows extras)op_loops)).
Proof. unfold op_mid;apply YlAU;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact paid_hold|exact(base_hold extras Given)]. Qed.
End Alive.
End Qdal.
Module Qdam.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc.
Import QdSb QdSc.
Import words.
Import panSem.
Import panProps.
Import QaZ QU QT QbM Qsz QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE QMg QJl QKj QyA QL1 QoQ QeP QoP.
Import QLa Qfi Qoe QoA QLk Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb Qad QbI QTs QSz.
Import List.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh.
Import Qbb Qy2 QT Qaw Qay QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaZ QPF QP5 Qdaa QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN QdaY QyP Qdab QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdTN QdUB QdaY QdaZ Qdad Q0p Qdae Qdaf Qdaa Q1R Qdac.
Import Qdab Qdag QdaZ Qdac Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QTN Qrc QvG Qdai.
Import Qrc.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition none_called(f:funname):bool:=false.
Section Code.
Variable names:list mlstring.
Definition listed f:bool:=List.existsb(fun g=>YgP f g)names.
Fixpoint quiet(p:prog 64):bool:=match p with|Seq a b|If _ a b=>quiet a&&quiet b|While _ a|Dec _ _ _ a=>quiet a|DecCall _ _ f _ a=>listed f&&quiet a|panLang.Call(Some(_,Some(_,(_,h))))f _=>listed f&&quiet h|panLang.Call _ f _=>listed f|panLang.Break|panLang.Continue=>true|_=>QaAT.avoids_exception evm_tag none_called p end.
End Code.
Fixpoint callees(p:prog 64):list mlstring:=match p with|Seq a b|If _ a b=>List.app(callees a) (callees b)
|While _ a|Dec _ _ _ a=>callees a|DecCall _ _ f _ a=>f::callees a|panLang.Call(Some(_,Some(_,(_,h))))f _=>f::callees h|panLang.Call _ f _=>[f]
|_=>[]end.
Fixpoint gather n(seen todo:list mlstring):list mlstring:=match n with O=>seen|S n=>match todo with[]=>seen|f::r=>if listed seen f then gather n seen r else
gather n(f::seen) (match FLOOKUP Yh f with Some(_,(b,_))=>List.app(callees b)r|None=>r end)end end.
Definition quiet_of:=gather 2000[] [strlit "_decode_witness_node"].
Definition quiet_names:=Eval vm_compute in quiet_of.
Definition loud:=List.filter(fun f=>match FLOOKUP Yh f with Some(_,(b,_))=>negb(quiet quiet_names b)|None=>true end)quiet_names.
Eval vm_compute in(List.length quiet_names,loud).
Lemma quiet_checked:List.forallb(fun f=>match FLOOKUP Yh f with Some(_,(b,_))=>quiet quiet_names b|None=>true end)quiet_names=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlKT:listed quiet_names(strlit "_decode_witness_node")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh quiet_names evm_tag.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma listed_quiet f ps b sh:listed quiet_names f=true ->FLOOKUP Yh f=Some(ps,(b,sh)) ->quiet quiet_names b=true.
Proof.
intros L D;apply List.existsb_exists in L as(g&Ig&Q);destruct(Yey f g)as[<-|];[|discriminate Q].
pose proof(proj1(List.forallb_forall _ _)quiet_checked f Ig)as X;cbv beta in X;rewrite D in X;exact X.
Qed.
Lemma looked f(vs:list(panSem.v 64))b ls rt:listed quiet_names f=true ->lookup_code Yh f vs=Some(b,(ls,rt)) ->quiet quiet_names b=true.
Proof.
intros L D;unfold lookup_code in D;destruct(FLOOKUP Yh f)as[[ps[q sh]]|]eqn:E;[|discriminate D];destruct(andb _ _);[|discriminate D];injection D as<- _ _.
exact(listed_quiet _ _ _ _ L E).
Qed.
Lemma leaf_quiet p s t v:QaAT.avoids_exception evm_tag none_called p=true ->mapped s ->evaluate(p,s)<>(Some(Exception evm_tag v),t).
Proof. intros Q M;refine(@QaAT.YLE evm_tag none_called _ F p Q s t v(proj1 M));intros F0 f0 vs0 b0 ls0 rt0 X _;discriminate X. Qed.
Theorem quiet_ok n:forall p s t v,clock s<=n ->mapped s ->quiet quiet_names p=true ->evaluate(p,s)=(Some(Exception evm_tag v),t) ->False.
Proof.
induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intro p;induction p as[|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s t w Ck M Q E;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E];try solve[exact(leaf_quiet _ s t w Q M E)];cbn[quiet]in Q.
-   rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:R;injection E as ->_;refine(IHp _ _ _ _ _ Q R);[exact Ck|exact M].
-   apply andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:R.
+injection E as ->_;exact(IHp1 _ _ _ Ck M A R).
+pose proof(evaluate_clock _ _ _ _ R)as Lk;refine(IHp2 u t w ltac:(lia) (YQ _ _ _ _ R M)B E).
-   apply andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[exact(IHp1 _ _ _ Ck M A E)|exact(IHp2 _ _ _ Ck M B E)].
-   pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(dec_clock s))with(clock s-1)in Lk.
pose proof(YQ _ _ _ _ R(M:mapped(dec_clock s)))as Mu.
assert(Again:evaluate(While e p,u)=(Some(Exception evm_tag w),t) ->False)by(intro X;exact(IHn(clock u)ltac:(lia) (While e p)u t w ltac:(lia)Mu Q X)).
destruct o as[[]|];try discriminate E;try exact(Again E).
injection E as -> ->_;exact(IHn(clock s-1)ltac:(lia)p(dec_clock s)u w(N.le_refl _)M Q R).
-  
assert(Lf:listed quiet_names f=true)by(destruct o as[[? [[? [? ?]]|]]|];[apply andb_true_iff in Q;exact(proj1 Q)|exact Q|exact Q]).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(set_locals ls(dec_clock s)))with(clock s-1)in Lk.
pose proof(YQ _ _ _ _ R(M:mapped(set_locals ls(dec_clock s))))as Mu.
pose proof(fun x y z=>IHn(clock s-1)ltac:(lia)b(set_locals ls(dec_clock s))x y z M(looked _ _ _ _ _ Lf L))as Sub.
destruct o0 as[[]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];destruct o as[[[[k x]|]h]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
+destruct o as[[d[[tag[x h]]|]]|].
*destruct(bool_decide(_=tag))eqn:Tg in E.
-- destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
apply andb_true_iff in Q as[_ Qh].
lazymatch type of E with evaluate(_,?en)=_=>exact(IHn(clock u)ltac:(lia)h en t w(N.le_refl _)Mu Qh E)end.
-- injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
*injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
*injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
-   apply andb_true_iff in Q as[Lf Qp];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(set_locals ls(dec_clock s)))with(clock s-1)in Lk.
pose proof(YQ _ _ _ _ R(M:mapped(set_locals ls(dec_clock s))))as Mu.
destruct o0 as[[]|];try discriminate E.
+destruct(andb _ _)in E;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:T;injection E as ->_;refine(IHp _ _ _ _ _ Qp T);[|exact Mu].
cbn[set_var set_locals clock];lia.
+injection E as -> ->_;exact(IHn(clock s-1)ltac:(lia)b(set_locals ls(dec_clock s))u _(N.le_refl _)M(looked _ _ _ _ _ Lf L)R).
Qed.
Theorem called_quiet f ps b sh s t v:listed quiet_names f=true ->FLOOKUP Yh f=Some(ps,(b,sh)) ->mapped s ->evaluate(b,s)=(Some(Exception evm_tag v),t) ->False.
Proof. intros L D M E;exact(quiet_ok(clock s)b s t v(N.le_refl _)M(listed_quiet _ _ _ _ L D)E). Qed.
End Sound.
End Qdam.
Module QOO.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc QvG.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list Ydi.
Variable R:list Ydi.
Fixpoint lwalk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match(if lethal p then Some 0 else if special(YlAO::R)p then match p with|Seq a b=>if YQ1 a then plus(Some 1) (plus(YDV T X l a) (option_map(fun n=>n-C) (lwalk fuel(stay a l)b)))else plus(Some 1) (plus(lwalk fuel l a) (if gone l a then Some 0 else lwalk fuel(behind a l)b))
|If e a b=>let g:=flat(range l e)in plus(Some(YI p)) (if snd g=?0 then lwalk fuel(refine e false l)b else if 1<=?fst g then lwalk fuel(refine e true l)a else
match lwalk fuel(refine e true l)a,lwalk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end)
|Dec x _ e q=>plus(Some(YI p)) (lwalk fuel(setr x(range l e)l)q)
|DecCall x sh f args q=>plus(Some(YI p)) (match Ycn R f(List.map(range l)args)with Some n=>plus(Some n) (lwalk fuel(rdrop x l)q)|None=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*gap_of f l args) (lwalk fuel(rdrop x l)q))else None end)
|panLang.Call kind f args=>if negb(YlAP kind)then walk C T X P fuel l p else if Yhm p then plus(Some(YI p)) (plus(Ycn R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>lwalk fuel[]h|_=>Some 0 end))else None|_=>YDV T X l p end else YDV T X l p)with Some n=>Some n|None=>YDV T X l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YA1 root start f args out.
Hypothesis Xs:YG5 root start X.
Local Abbreviation Ydd:=(QvG.Ydd C root start).
Hypothesis Ps:List.Forall(YdS C root start)P.
Hypothesis Rs:List.Forall Ydd R.
Lemma row_live f es n vs body ls sh(s:state 64 F)l:Ycn R f(List.map(range l)es)=Some n ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->knows s l ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yh f vs=Some(body,(ls,sh)) ->YeR C(set_locals ls(dec_clock s))body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as[|[g[pats k]]r Hd Hr IH];cbn[Ycn]in Q;[discriminate Q|].
destruct(Yey f g)as[->|Df];cbn[andb]in Q;[|exact(IH Hr Q)].
destruct(QjJ.fits _ pats)eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D(set_locals _(dec_clock s))vs Rb M H eq_refl Shp(fits_sound _ _ _ Ft A)).
Qed.
Lemma leaf_live l p n(s:state 64 F):YDV T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YeR C s p n.
Proof. intros Q Re M H K;destruct(YU9 T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(YDk C s p n Fl M H B). Qed.
Theorem lwalk_ok fuel:forall p l n(s:state 64 F),lwalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YeR C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[lwalk]in Q].
lazymatch type of Q with(match ?w with Some _=>_|None=>_ end)=_=>destruct w as[m0|]eqn:Q0;[injection Q as ->;rename Q0 into Q|exact(leaf_live l p n s Q Re M H K)]end.
destruct(lethal p)eqn:Le.
{ injection Q as<-;destruct p;try discriminate Le;apply Yl7R;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(special(YlAO::R)p)eqn:Sp;[|exact(leaf_live l p n s Q Re M H K)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(leaf_live l _ n s Q Re M H K).
- apply YhD in Q as(x0&y0& [= <-] &Q& ->);apply Yl7O;intros v V Shp.
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(YQ1 p1)eqn:Cp;apply YhD in Q as(x0&y0& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
+destruct(lwalk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
destruct(YU9 T X root start Ts Xs l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply Yl7Q;[exact M|exact H|exact Fl|exact B|intros u E;exact(Ykia s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YQ _ _ _ _ E M)Hu(YkkW p1 l s u K E)).
+apply Ysa;[exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkkX p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YQ _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- apply YhD in Q as(x0&y0& [= <-] &Q& ->);apply Yl7P;intros w V.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(lwalk fuel _ p1)as[a|];[|discriminate Q];destruct(lwalk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YpE C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(lwalk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(lwalk fuel _ p2)as[b|];[|discriminate Q];injection Q as<-.
exact(YpE C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(YlAP kind)eqn:Hk;cbn[negb]in Q;[|exact(Yl7M C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YhD in Q as(x0&y0& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
apply alive_call;[exact M| |exact Pure| |].
+intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(row_live _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+intros dst tag key hd ->;cbn[YlAP]in Hk;destruct(Yey tag evm_tag);[assumption|discriminate Hk].
+intros dst tag key hd en ->Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply YhD in Q as(x0&y0& [= <-] &Q& ->).
assert(Cont:forall b,lwalk fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YeR C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth)). }
destruct(Ycn R _ _)as[a0|]eqn:Rt.
+apply YhD in Q as(a&b& [= <-] &Qb& ->);apply YLC;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(row_live _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply YhD in Q as(a&b&Qa&Qb& ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
destruct(lwalk fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply YXq;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
*intros body ls rt En r t k E Nt W;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(proj1(YT9 root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
*intros body ls rt v z En E Fr;unfold gap_of.
destruct(Yey f alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as<-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
 
Definition next_live fuel(a:mlstring*list rng):list Ydi:=match FLOOKUP Yh(fst a)with None=>R|Some(ps,(p,_))=>match lwalk fuel(List.combine(List.map fst ps) (snd a))p with None=>R|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma next_live_ok fuel a:List.Forall Ydd(next_live fuel a).
Proof.
unfold next_live;destruct(FLOOKUP Yh(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(lwalk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in*;rewrite D in D';injection D' as<- <- <-.
refine(lwalk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition fold_live C T X P fuel l R:list Ydi:=List.fold_left(fun R a=>next_live C T X P R fuel a)l R.
Lemma fold_live_ok {F:Type} root(start:state 64 F)C T X P fuel l:(forall f args out,T f args=Some out ->YA1 root start f args out) ->YG5 root start X ->List.Forall(YdS C root start)P ->forall R,List.Forall(Ydd C root start)R ->List.Forall(Ydd C root start) (fold_live C T X P fuel l R).
Proof. intros Ts Xs Ps;induction l as[|a l IH];intros R E;[exact E|unfold fold_live in*;cbn[List.fold_left];apply IH;exact(next_live_ok C T X P R root start Ts Xs Ps E fuel a)]. Qed.
End QOO.
Module Qdan.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc.
Import QdSb QdSc.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
Import words.
Import Qbb Qy2 QT Qaw Qay QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaK QPF QP5 QdaL QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdaH QdaI QyP QdaM QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdaH QdaN QdaI QdaK QdaQ Q0p QdaR QdaS QdaL Q1R QdaO.
Import QdaM QdaT QdaK QdaO Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdaV QdSb QdSc QdaX.
Import Q1E.
Import panSem.
Import panProps.
Import QaZ QU QT QbM Qsz QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE QMg QJl QKj QyA QL1 QoQ QeP QoP.
Import QLa Qfi Qoe QoA QLk Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb Qad QbI QTs QSz QTN Qrc QvG QdaV.
Import QdaW Qdak Qdal.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition to_name:=strlit "decode_witness_to_mpt".
Definition node_name:=strlit "_decode_witness_node".
Definition to_body:=Yi guestFn_decode_witness_to_mpt.
Definition to_first:=match to_body with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition to_second:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition to_args1:=match to_body with DecCall _ _ _ a _=>a|_=>[]end.
Definition to_args2:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ a _))=>a|_=>[]end.
Definition to_args3:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ a _))))=>a|_=>[]end.
Definition keep_hash:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq(If _ p _)_)))))=>p|_=>panLang.Skip end.
Definition hash_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)).
Definition after_node:=Seq(If hash_guard keep_hash panLang.Skip) (panLang.Return(Var Local(strlit "nd"))).
Definition node_bind:=DecCall(strlit "nd")One node_name to_args3 after_node.
Definition lookup_shape:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ s _ _ _))=>s|_=>One end.
Lemma to_shape:to_body=DecCall(strlit "is_empty")One(strlit "memeq")to_args1(Seq to_first(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2(Seq to_second node_bind))).
Proof. vm_compute;reflexivity. Qed.
Definition memeq_of:=match YaW(fst fixed) (strlit "memeq")with Some n=>n|None=>0 end.
Definition memeq_fee:=Eval vm_compute in memeq_of.
Definition nodedb_of:=match YaW(fst fixed) (strlit "nodedb_lookup")with Some n=>n|None=>0 end.
Definition nodedb_fee:=Eval vm_compute in nodedb_of.
Definition keep_of:=match YDV(op_rows[])op_loops[]keep_hash with Some n=>n|None=>0 end.
Definition keep_fee:=Eval vm_compute in keep_of.
Lemma lows_checked:YaW(fst fixed) (strlit "memeq")=Some memeq_fee/\YaW(fst fixed) (strlit "nodedb_lookup")=Some nodedb_fee.
Proof. vm_cast_no_check(conj(eq_refl(Some memeq_fee)) (eq_refl(Some nodedb_fee))). Qed.
Lemma keep_checked:YDV(op_rows[])op_loops[]keep_hash=Some keep_fee.
Proof. vm_cast_no_check(eq_refl(Some keep_fee)). Qed.
Definition small_quote p:=YDV(op_rows[])op_loops[]p.
Lemma small_checked:(match small_quote to_first with Some n=>n<=?100|None=>false end)=true/\(match small_quote to_second with Some n=>n<=?100|None=>false end)=true.
Proof. vm_cast_no_check(conj(eq_refl true) (eq_refl true)). Qed.
Definition to_fee:=Eval vm_compute in 1000+memeq_fee+nodedb_fee+znode.
Print to_fee.
Lemma pays_enough:decode_fee+keep_fee+100<=lean_rate*32.
Proof. vm_compute;discriminate. Qed.
Lemma keep_calls:QaAT.avoids_exception evm_tag grow_calls keep_hash=true.
Proof. vm_compute;reflexivity. Qed.
Definition keep_rest:=match keep_hash with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma keep_shape:keep_hash=DecCall(strlit "h")One(strlit "alloc") [panLang.Const(n2w 32)]keep_rest.
Proof. vm_compute;reflexivity. Qed.
Lemma keep_floor:QeO.floor_ok keep_rest=true/\QeO.floor_ok(DecCall(strlit "is_empty")One(strlit "memeq")to_args1 panLang.Skip)=true/\
QeO.floor_ok(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2 panLang.Skip)=true.
Proof. vm_compute;auto. Qed.
Lemma guard_shape:hash_guard=Cmp asm.NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)).
Proof. reflexivity. Qed.
Definition node_body:=Yi guestFn__decode_witness_node.
Lemma node_checks:QeO.floor_ok node_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node_decl:body_of(FLOOKUP Yh node_name)=node_body.
Proof. vm_compute;reflexivity. Qed.
Lemma steps_fit:YI to_body<=20/\YI(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2(Seq to_second node_bind))<=20/\YI node_bind<=20/\YI after_node<=20/\
YI(If hash_guard keep_hash panLang.Skip)<=20/\YI(panLang.Skip:prog 64)<=20/\YI(panLang.Return(Var Local(strlit "nd")):prog 64)<=20/\YI(Seq to_second node_bind)<=20.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma sizes:keep_fee<=lean_rate/\decode_fee<=lean_rate*31/\znode+200<=lean_rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque node_body evaluate Yh source_work fixed op_rows op_loops YDV walk known Yc7 keep_hash to_first to_second to_args1 to_args2 to_args3 lookup_shape.
Section Row.
Context {F:Type} (root:prog 64) (start:state 64 F).
Implicit Types s t u z:state 64 F.
Lemma keep_takes s t r:mapped s ->has_heap s ->evaluate(keep_hash,s)=(r,t) ->alive r=true ->r=None \/(exists v,r=Some(panSem.Return v)) \/r=Some panSem.Break \/r=Some panSem.Continue ->room t+32<=room s/\has_heap t.
Proof.
intros M H E A Kind;pose proof(QdYn.YlHc(F:=F) (strlit "h")One(n2w 32)keep_rest(proj1 keep_floor))as T.
rewrite<-keep_shape in T.
assert(S:settles r=true)by(destruct Kind as[->|[(v& ->)|[-> | ->]]];reflexivity).
destruct(T s t r M H E S)as(X&Y);change(w2n(n2w 32:word 64)+0)with 32 in X;exact(conj X Y).
Qed.
Lemma keep_rich s:reached root start keep_hash s ->mapped s ->has_heap s ->forall r t k,evaluate(keep_hash,s)=(r,t) ->r<>Some TimeOut ->source_work YI keep_hash s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+lean_rate*room s/\has_heap t.
Proof.
intros Site M H r t k E Nt W A.
assert(Q:room t+32<=room s/\has_heap t).
{ refine(keep_takes s t r M H E A _).
destruct r as[[]|];try discriminate A;eauto.
cbn[alive]in A;destruct(Yey m evm_tag)as[->|];[|discriminate A].
destruct(@QaAT.YLE evm_tag grow_calls(@grow_calls_free)F keep_hash keep_calls s t _(proj1 M)E). }
destruct Q as(X&Y);split;[|exact Y].
pose proof(proj1(YU9(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []keep_hash keep_fee s keep_checked Site M(knows_none F s))r t k E Nt W)as B.
nia.
Qed.
Hypothesis Hot:Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers).
Lemma return_alive s e:has_heap s ->YeR lean_rate s(panLang.Return e) (YI(panLang.Return e:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite Ya7 in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|injection E as<- <-;discriminate A].
destruct(_<=? _)in E;injection E as<- <-;[|discriminate A];split;[change(room(empty_locals s))with(room s);lia|exact H].
Qed.
Lemma skip_alive s:has_heap s ->YeR lean_rate s panLang.Skip(YI(panLang.Skip:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite Ya7 in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[lia|exact H].
Qed.
Lemma guard_value s w:FLOOKUP(locals s) (strlit "nd")=Some(ValWord w) ->eval s hash_guard=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro L;unfold hash_guard;cbn[eval];rewrite L;cbn;unfold asm.word_cmp;destruct(bool_decide(w=n2w 0))eqn:Z;cbn;
(destruct(bool_decide _)eqn:Z2;first[reflexivity|exfalso;first[apply bool_decide_spec in Z|idtac];first[apply bool_decide_spec in Z2|idtac];first[congruence|
(pose proof(proj2(bool_decide_spec _)Z)as X;congruence)|(pose proof(proj2(bool_decide_spec _)Z2)as X;congruence)]]).
Qed.
Lemma after_zero s:has_heap s ->FLOOKUP(locals s) (strlit "nd")=Some(ValWord(n2w 0)) ->YeR lean_rate s after_node 80.
Proof.
intros H L;pose proof steps_fit as(_&_&_&_&S1&S2&S3&_).
refine(YpE lean_rate s _ _ _(Ysa lean_rate s _ _ _ _(Yl7P lean_rate s _ _ _(YI(panLang.Skip:prog 64))_) (fun u _ Hu=>return_alive u _ Hu))_);[|lia].
intros w V;rewrite(guard_value s _ L),(proj2(bool_decide_spec _)eq_refl)in V;injection V as<-;rewrite(proj2(bool_decide_spec _)eq_refl);exact(skip_alive s H).
Qed.
Lemma seq_split s(p q:prog 64)r t k:evaluate(Seq p q,s)=(r,t) ->r<>Some TimeOut ->source_work YI(Seq p q)s=Some k ->exists o u j,evaluate(p,s)=(o,u) /\source_work YI p s=Some j/\
(((exists o1,o=Some o1) /\r=o/\t=u/\k=1+j) \/(o=None/\exists i,evaluate(q,u)=(r,t) /\source_work YI q u=Some i/\k=1+(j+i))).
Proof.
intros E Nt W;rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:Ei;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j Jq];rewrite Jq in W.
exists o,u,j;split;[reflexivity|split;[exact Jq|]];destruct o as[o|].
- left;injection E as<- <-;split;[eexists;reflexivity|split;[reflexivity|split;[reflexivity|injection W as X;exact(eq_sym X)]]].
- right;split;[reflexivity|];destruct(YaL YI q u)as[i Iw];rewrite Iw in W;exists i;split;[exact E|split;[exact Iw|injection W as X;exact(eq_sym X)]].
Qed.
Lemma if_split s e c(p q:prog 64)r t k:eval s e=Some(ValWord c) ->c<>n2w 0 ->evaluate(If e p q,s)=(r,t) ->source_work YI(If e p q)s=Some k ->evaluate(p,s)=(r,t) /\exists h,source_work YI p s=Some h/\k=YI(If e p q)+h.
Proof.
intros V Nc E W;rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E,W.
rewrite<-?Ya7 in W;destruct(bool_decide(c=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|unfold ValWord in E,W;cbn beta iota in E,W;rewrite Z in E,W;cbn[negb]in E,W].
split;[exact E|];destruct(YaL YI p s)as[h Hw];rewrite Hw in W;exists h;split;[exact Hw|injection W as X;exact(eq_sym X)].
Qed.
 
Lemma after_rich s w:reached root start after_node s ->mapped s ->has_heap s ->FLOOKUP(locals s) (strlit "nd")=Some(ValWord w) ->w<>n2w 0 ->forall r t k,evaluate(after_node,s)=(r,t) ->r<>Some TimeOut ->source_work YI after_node s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+60+lean_rate*room s/\has_heap t.
Proof.
intros Site M H L Nz r t k E Nt W A;pose proof steps_fit as(_&_&_&_&S1&S2&S3&_).
assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(Vc:exists c,eval s hash_guard=Some(ValWord c) /\c<>n2w 0).
{ eexists;split;[rewrite(guard_value s w L),Z;reflexivity|intro X;apply(f_equal w2n)in X;vm_compute in X;discriminate X]. }
destruct Vc as(c&V&Nc).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ s)) (branch_run _ _ _ s _ V))as Kr;destruct(bool_decide(c=n2w 0))eqn:Z1 in Kr;[apply bool_decide_spec in Z1;contradiction|cbn[negb]in Kr].
destruct(seq_split s _ _ r t k E Nt W)as(o&u&j&Ei&Jq&Rest).
destruct(if_split s _ c _ _ o u j V Nc Ei Jq)as(Ek&h&Hw&Qj).
destruct Rest as[(_& -> & -> &Qk)|(-> &i&Eq&Iw&Qk)].
- destruct(keep_rich s Kr M H o u h Ek Nt Hw A)as(X&Y);split;[lia|exact Y].
- destruct(keep_rich s Kr M H None u h Ek ltac:(discriminate)Hw eq_refl)as(X&Y).
destruct(return_alive u _ Y r t i Eq Nt Iw A)as(X1&Y1);split;[lia|exact Y1].
Qed.
Lemma node_alive s:reached root start node_bind s ->mapped s ->has_heap s ->YeR lean_rate s node_bind(znode+100).
Proof.
intros Site M H r t k E Nt W A;pose proof steps_fit as(_&_&S1&_);pose proof sizes as(K1&K2&K3).
unfold node_bind in E,W,S1,Site;rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s node_name to_args3 body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
pose proof L as L0;rewrite(proj1 M)in L0;unfold lookup_code in L0.
destruct(FLOOKUP Yh node_name)as[[ps[b sh]]|]eqn:D;[|discriminate L0];destruct(andb _ _)eqn:Cc in L0;[|discriminate L0];injection L0 as Eb El Er.
apply andb_true_iff in Cc as[_ Shs];apply bool_decide_spec in Shs.
assert(Nb:body=node_body)by(rewrite<-Eb;transitivity(body_of(FLOOKUP Yh node_name));[rewrite D;reflexivity|exact node_decl]).
assert(Dear:YeR lean_rate(set_locals ls(dec_clock s))body decode_fee).
{ pose proof(Y6e _ _ _ _(decode_holds root start Hot))as Ra;unfold decode_row in Ra;cbn[fst snd]in Ra.
subst b;refine(Yl7M _ _ _ _(QdaK.hot_rate_lift root start body decode_fee _ _(set_locals ls(dec_clock s))_ M H)).
- rewrite Nb;exact(node_checks).
- refine(Hot _ _ _ _ _ D _);vm_compute;reflexivity.
- exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ s body ls rt En)). }
assert(Cheap:forall v,o=Some(panSem.Return v) ->zeroish v ->j<=znode).
{ intros v ->Zv;subst b.
refine(proj2(YlKS ps body sh D vs(set_locals ls(dec_clock s))_ z j M(eq_sym El)_ Bd Good J)znode v eq_refl eq_refl Zv).
clear -Shs;induction Shs;constructor;assumption. }
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection E as<- <-;discriminate A].
- destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[Q1 Q2];apply bool_decide_spec in Q1;apply bool_decide_spec in Q2.
destruct(Dear _ _ _ Bd Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Rz:room z<=room s).
{ refine(proj1(QeO.YgT body(set_locals ls(dec_clock s))z _ _ M H Bd eq_refl));rewrite Nb;exact(node_checks). }
lazymatch type of W with context[source_work _ after_node ?entry] =>set(en:=entry)in*end.
destruct(YaL YI after_node en)as[h Hw];rewrite Hw in W.
destruct(evaluate(after_node,en))as[o2 y]eqn:Qe;injection E as<- <-.
assert(Rn:reached root start after_node en)by(refine(reached_child _ _ _ _ _ _ Site _);eapply continuation_run;eassumption).
assert(Qk:YI(DecCall(strlit "nd")One node_name to_args3 after_node)+(j+h)=k)by(injection W as X0;exact X0).
destruct v as[[w]| |];try discriminate Q1.
assert(Ln:FLOOKUP(locals en) (strlit "nd")=Some(ValWord w))by(exact(YlKD(set_locals(locals s)z) (strlit "nd") (ValWord w))).
change(room en)with(room z)in*.
lazymatch goal with|-_+_*room ?w<=_/\_=>change(room w)with(room y)end.
destruct(classic(w=n2w 0))as[->|Nz].
+pose proof(Cheap _ eq_refl(or_introl eq_refl))as Cj;destruct(after_zero en Y Ln o2 y h Qe Nt Hw A)as(X2&Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 Cj X2 Rz;nia|exact Y2].
+destruct(after_rich en w Rn Mz Y Ln Nz o2 y h Qe Nt Hw A)as(X2&Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 X X2 K1 K2;nia|exact Y2].
- exfalso;injection E as<- <-;cbn[alive]in A;destruct(Yey eid evm_tag)as[->|];[|discriminate A].
subst b;exact(Qdam.called_quiet _ _ _ _ _ z exn Qdam.YlKT D(M:mapped(set_locals ls(dec_clock s)))Bd).
Qed.
Lemma small_alive s p:(match small_quote p with Some n=>n<=?100|None=>false end)=true ->reached root start p s ->mapped s ->has_heap s ->YeR lean_rate s p 100.
Proof.
intros Q Re M H;destruct(small_quote p)as[n|]eqn:Sq;[|discriminate Q];apply N.leb_le in Q.
destruct(YU9(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []p n s Sq Re M(knows_none F s))as(B&Fl).
exact(YpE lean_rate s p _ _(YDk lean_rate s p n Fl M H B)Q).
Qed.
Lemma low_call s f args body ls rt n:YaW(fst fixed)f=Some n ->mapped s ->QJ.entry_call s f args body ls rt ->QcT.YbM(set_locals ls(dec_clock s))body n.
Proof.
intros Q M(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yh f)as[[ps[b sh]]|]eqn:D;[|discriminate L];destruct(andb _ _);[|discriminate L];injection L as<- <- <-.
exact(proj1(fixed_good F)f _ _ _ _ D Q(set_locals _(dec_clock s))r t k M E Nt W).
Qed.
Theorem decode_alive:Ydd lean_rate root start(to_name,([top;top],to_fee)).
Proof.
intros ps body sh D s vs Site M H _ _ _;cbn[fst snd]in*.
assert(Eb:body=to_body)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
pose proof steps_fit as(S0&S1&_&_&_&_&_&S2);rewrite to_shape in Site,S0|-*.
refine(YpE lean_rate s _ _ _(YXq lean_rate 0 s _ _ _ _ _ memeq_fee(1+(100+(20+(nodedb_fee+(1+(100+(znode+100)))-lean_rate*0))))M H(fun body ls rt En=>low_call s _ _ body ls rt _(proj1 lows_checked)M En) (proj1(proj2 keep_floor))_ _)_).
- intros;lia.
- intros en Step Me He _;pose proof(reached_child _ _ _ _ _ _ Site Step)as Ren.
refine(Ysa lean_rate en _ _ _ _(small_alive en to_first(proj1 small_checked) (reached_child _ _ _ _ _ _ Ren(seq_left_run _ _ en))Me He)_).
intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ Ren(seq_right_run _ _ en u Eu))as Ru;pose proof(YQ _ _ _ _ Eu Me)as Mu.
refine(YpE lean_rate u _ _ _(YXq lean_rate 0 u _ _ _ _ _ nodedb_fee(1+(100+(znode+100)))Mu Hu(fun body ls rt En=>low_call u _ _ body ls rt _(proj2 lows_checked)Mu En) (proj2(proj2 keep_floor))_ _)_).
+intros;lia.
+intros e2 Step2 M2 H2 _;pose proof(reached_child _ _ _ _ _ _ Ru Step2)as R2.
refine(Ysa lean_rate e2 _ _ _ _(small_alive e2 to_second(proj2 small_checked) (reached_child _ _ _ _ _ _ R2(seq_left_run _ _ e2))M2 H2)_).
intros u2 E2 Hu2;exact(node_alive u2(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ e2 u2 E2)) (YQ _ _ _ _ E2 M2)Hu2).
+clear -S1;lia.
- clear -S0;assert(Q:420+memeq_fee+nodedb_fee+znode<=to_fee)by(vm_compute;discriminate);lia.
Qed.
End Row.
End Qdan.
Module Qdao.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM.
Open Scope N_scope.
Local Opaque evaluate Yh source_work affine_prices ordinaryDomain.
Import QdUE QdUG.
Import Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
 
Definition YlKU:N:=(2952790016-2701131776)/56.
Definition YlKV(m:YyE)kinds live:Prop:=holds(YlK kinds live)m/\
(forall n,live n ->w2n n+Ydr(kinds n)<=w2n Yz) /\
(forall a b,live a ->live b ->a<>b ->w2n a+Ydr(kinds a)<=w2n b \/w2n b+Ydr(kinds b)<=w2n a).
Lemma YlKW:ordinaryDomain(n2w 0) ->False.
Proof. intro D;pose proof(proj1(YCp _ D))as A;vm_compute in A;apply A;reflexivity. Qed.
Section Walk.
Variable F:Type.
Local Abbreviation placed:=(QdYN.placed F).
Section Loop.
Variable s:state 64 F.
Variables(nb n:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop).
Local Abbreviation nibs:=(ValWord nb).
Local Abbreviation W0:=(QdYN.W0 F s).
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Hypothesis Fixed:FLOOKUP(locals s)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals s)(strlit "nlen")=Some(ValWord n).
Hypothesis Graph:holds(YlK kinds live)(memory s).
Hypothesis Key:YyS s nb(w2n n).
Hypothesis Below:forall x,live x ->w2n x+Ydr(kinds x)<=w2n Yz.
Hypothesis Apart:forall a b,live a ->live b ->a<>b ->w2n a+Ydr(kinds a)<=w2n b \/w2n b+Ydr(kinds b)<=w2n a.
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While Y2x YB5).
Lemma YlKX pos node f r t k:w2n pos<=L ->YgI live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YI loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\YgI live node' /\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\
source_work YI loop(set_clock f' (placed s pos' node'))=Some h/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YlFn+4+h/\three_cells W0 node node').
Proof.
intros Le Lv Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YI loop)with 4 in*.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YI loop)with 4 in W.
destruct(eval st Y2x)as[[[v]|xs|nm xs]|]eqn:Gd;try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Nz;cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
assert(Vz:v<>n2w 0)by(intro Q;apply(proj2(bool_decide_spec _))in Q;rewrite Q in Nz;discriminate Nz).
cbn[andb negb]in W;destruct(evaluate(YB5,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaL YI YB5(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(QdYN.placed_env F s pos node nibs n E).
destruct(YlFu F _ _ W0 pos node nibs n res j M' (YJf F s)E' Le B nt J)as[Cap Next].
rewrite<-Ya7,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIS YaIF YB5 eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[Yk8]in W;destruct(YaL YI loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIM YRI YB5 eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,QdYN.placed,YOr;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YRI(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yam Y2x u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite Ya7 in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YV1)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIQ;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YV1(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold QdYN.placed;rewrite<-YaIO;apply YaIP;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIJ x(dec_clock st)u N0 P0 B).
unfold st,QdYN.placed,YOr;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Cv:YgI live node').
{ assert(Cu:YgH6(dec_clock st)live nb n).
{ exists node,pos;unfold Ya,st,QdYN.placed,YOr;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;
[exact Lv|exact Le|rewrite(proj1 Fixed);reflexivity|rewrite(proj2 Fixed);reflexivity]. }
destruct(YgHI(dec_clock st)u kinds live nb n v(proj1 M')Graph Key Cu Gd Vz B)as(x&y&Nx&Lx&_).
unfold Ya in Nx;change(strlit "node")with YV1 in Nx;rewrite NN in Nx;injection Nx as ->;exact Lx. }
exists pos',node',(clock u),a;split;[exact Le'|split;[exact Cv|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|]]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition still(x:word 64*word 64):Prop:=w2n(snd x)<=L/\ordinaryDomain(fst x) /\live(fst x) /\kinds(fst x)=extension_block.
Definition YlKY(x:word 64*word 64):N:=(w2n(fst x)-2701131776)/56*(L+1)+w2n(snd x).
Lemma YlKZ x:still x ->YlKY x<YlKU*(L+1).
Proof.
destruct x as[a p];intros(Lp&D&Lv&K);unfold YlKY;cbn[fst snd]in*.
pose proof(proj1(YCp _ D))as Low;pose proof(Below a Lv)as High;rewrite K in High;cbn[Ydr]in High.
change(2701131776<=w2n a)in Low;change(w2n a+56<=2952790016)in High.
assert(Q:(w2n a-2701131776)/56+1<=YlKU).
{ unfold YlKU;replace((w2n a-2701131776)/56+1)with((w2n a-2701131776+1*56)/56)by(rewrite N.div_add by discriminate;reflexivity);apply N.div_le_mono;[discriminate|lia]. }
clear -Lp Q;revert Lp Q;generalize((w2n a-2701131776)/56)YlKU L(w2n p);intros u v l q;nia.
Qed.
Lemma YlKa x y:x+56<=y ->x/56<y/56.
Proof. intro H;apply N.lt_le_trans with((x+1*56)/56);[rewrite N.div_add by discriminate;lia|apply N.div_le_mono;[discriminate|lia]]. Qed.
Lemma YlKb x y:still x ->still y ->YlKY x=YlKY y ->x=y.
Proof.
destruct x as[a p],y as[b q];intros(Lp&D&Lv&K) (Lq&D' &Lv' &K')Eq;unfold YlKY in Eq;cbn[fst snd]in*.
pose proof(proj1(YCp _ D))as Low;pose proof(proj1(YCp _ D'))as Low';change(2701131776<=w2n a)in Low;change(2701131776<=w2n b)in Low'.
assert(Both:(w2n a-2701131776)/56=(w2n b-2701131776)/56/\w2n p=w2n q).
{ clear -Lp Lq Eq;revert Lp Lq Eq;generalize((w2n a-2701131776)/56) ((w2n b-2701131776)/56)L(w2n p) (w2n q);intros u v l x y;intros;assert(u=v)by nia;subst;lia. }
destruct Both as[Qa Qp];assert(p=q)as ->by(rewrite<-(n2w_w2n p),<-(n2w_w2n q),Qp;reflexivity).
destruct(classic(a=b))as[->|N0];[reflexivity|exfalso].
destruct(Apart a b Lv Lv' N0)as[H|H];rewrite ?K,?K' in H;cbn[Ydr]in H.
- pose proof(YlKa(w2n a-2701131776) (w2n b-2701131776)ltac:(lia));lia.
- pose proof(YlKa(w2n b-2701131776) (w2n a-2701131776)ltac:(lia));lia.
Qed.
Lemma YlKc path:List.NoDup path ->(forall x,List.In x path ->still x) ->N.of_nat(List.length path)<=YlKU*(L+1).
Proof.
intros U St;set(all:=List.map N.of_nat(List.seq 0(N.to_nat(YlKU*(L+1))))).
assert(Len:List.length all=N.to_nat(YlKU*(L+1)))by(unfold all;rewrite List.length_map,List.length_seq;reflexivity).
assert(Nd:List.NoDup(List.map YlKY path)).
{ clear Len all;induction U as[|x l Out U IH];[constructor|cbn[List.map];constructor].
- intro I;apply List.in_map_iff in I as(y&Eq&Iy);apply Out;rewrite<-(YlKb y x(St y(or_intror Iy)) (St x(or_introl eq_refl))Eq);exact Iy.
- apply IH;intros y I;apply St;right;exact I. }
pose proof(List.NoDup_incl_length Nd(l':=all))as Le;rewrite List.length_map,Len in Le.
assert(Inc:List.incl(List.map YlKY path)all).
{ intros c I;apply List.in_map_iff in I as(x& <- &Ix);pose proof(YlKZ x(St x Ix))as B.
apply List.in_map_iff;exists(N.to_nat(YlKY x));split;[apply N2Nat.id|apply List.in_seq;lia]. }
specialize(Le Inc);lia.
Qed.
Definition YlKd:N:=2*(8+P)+1000*L+(YlFn+4)*(YlKU*(L+1)).
Theorem YlKe pos node f r t k:w2n pos<=L ->YgI live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YI loop(set_clock f(placed s pos node))=Some k ->k<=YlKd.
Proof.
intros Le Lv Run Nt W.
destruct(marked_walk YI loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L/\YgI live(fst x))still(2*(8+P)+1000*L) (YlFn+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&Un&St&Cost);[|exact(conj Le Lv)|exact Run|exact Nt|exact W|].
- clear -M E Graph Key Fixed;intros[nd ps]g o v h[Fits Lv]Run Nt W;unfold ProofBatch0163.QdYM.YlFv in*;cbn[fst snd]in*.
destruct(YlKX ps nd g o v h Fits Lv Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lv' &Lt&Run' &W' &Pay)];[left;lia|].
right;exists(node',pos'),g',h';cbn[fst snd];split;[exact(conj Le' Lv')|split;[exact Lt|split;[exact Run'|split;[exact W'|]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[|lia]].
split;[exact Fits|cbn[fst];split;[exact D0|]].
destruct T as(_&_&_&Tag&_);destruct Lv as[->|Lv];[exfalso;exact(YlKW D0)|split;[exact Lv|]].
destruct(Graph nd Lv)as(Tg&_);unfold YgZ,QdYN.W0 in Tag;cbn[wm]in Tag.
assert(Same:Yn5(kinds nd)=n2w 2)by(rewrite<-Tg;exact Tag);destruct(kinds nd);[discriminate(f_equal w2n Same)..|reflexivity|discriminate(f_equal w2n Same)].
- pose proof(YlKc path Un St)as Third;cbn[snd]in Cost;unfold YlKd.
assert((YlFn+4)*N.of_nat(List.length path)<=(YlFn+4)*(YlKU*(L+1)))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
Definition YlKf(L:N):N:=20+(2*(8+walk_round L)+1000*L+(YlFn+4)*(YlKU*(L+1))).
Theorem YlKg(s:state 64 F)nb n L kinds live root:YlKV(memory s)kinds live ->YgI live root ->Ya s(strlit "node")root ->YyS s nb(w2n n) ->mapped s ->Ya s(strlit "nibs")nb ->Ya s(strlit "nlen")n ->w2n n<=L ->QcT.YbM s(Yi guestFn_trie_walk) (YlKf L).
Proof.
intros(Graph&Below&Apart)Lr Nr Key M Nibs Nlen Le r t k E good W.
change(Yi guestFn_trie_walk)with(Dec YRI One(panLang.Const(n2w 0))
(Seq(While Y2x YB5) (panLang.Return YaIV)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(YlFn+4)*(YlKU*(w2n n+1))).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(YlFn+4)*(YlKU*(L+1))).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.mul_le_mono_l,N.add_le_mono_r;exact Le. }
enough(H:k<=2+(1+total+5)).
{ unfold YlKf;revert Mono;generalize(2*(8+walk_round L)+1000*L+(YlFn+4)*(YlKU*(L+1)));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIV))).
eapply Yq4;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIW;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YRI(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",ValWord nb);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(Yey x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nibs;congruence|].
destruct(Yey x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen,Nibs;congruence|discriminate A]. }
assert(NN:FLOOKUP(locals st)YV1=Some(ValWord root)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|exact Nr]. }
assert(Init:st=set_clock(clock st) (placed st(n2w 0)root)).
{ unfold QdYN.placed;rewrite<-YaIO;apply YaIP;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
assert(Fx:FLOOKUP(locals st)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals st)(strlit "nlen")=Some(ValWord n)).
{ unfold st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;(destruct(decide _)as[Q|_];[discriminate Q|assumption]). }
exact(YlKe st nb n kinds live M Env Fx Graph Key Below Apart(n2w 0)root(clock st)res mid j ltac:(apply N.le_0_l)Lr run nt J).
Qed.
End Walk.
Definition YlKh:N:=Eval vm_compute in YlKf 64.
Print YlKh.
End Qdao.
Module Q6J.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Section Rules.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@QcT.YbM F).
Lemma flat_seq s p q a b:work s p a ->(forall u,evaluate(p,s)=(None,u) ->work u q b) ->work s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaL YI q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J).
pose proof(Q u eq_refl _ _ _ E Nt Hw).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma flat_bind s key sh f args q a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Lemma flat_call s kind f args a:kind=None \/kind=Some(None,None) ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) ->work s(panLang.Call kind f args) (YI(panLang.Call kind f args)+a).
Proof.
intros Kd P r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ B Good J)as X.
destruct Kd as[->| ->];destruct o as[res|];try destruct res;cbn beta iota in W;injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+a)end;lia.
Qed.
 
Lemma YlKi f(Sp:spec)s args body ls rt n:@Qgt.spec_ok F f Sp ->mapped s ->QJ.entry_call s f args body ls rt ->
(forall vs w,extra.OPT_MMAP(eval s)args=Some vs ->Sp vs w(fun k=>k<=n) (fun _ _ k=>k<=n)) ->work(set_locals ls(dec_clock s))body n.
Proof.
intros Ok M(vs&Args&L&_)Pre r t k E Nt W.
rewrite(proj1 M)in L;unfold lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool eqn:Q in L;[|discriminate L];injection L as<- <- <-.
apply andb_true_iff in Q as[_ Q];apply bool_decide_spec in Q.
assert(Sh:List.map snd ps=List.map(shape_of(a:=64))vs)by(clear -Q;induction Q as[|p v ps vs H Q IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]]).
pose proof(Ok _ _ _ D _ _ vs _ _(M:mapped(set_locals(FEMPTY|++ZIP(map fst ps,vs)) (dec_clock s))) (YJf F _)eq_refl Sh(Pre vs _ Args)r t k E Nt W)as H.
destruct r as[[]|];try exact H;destruct H as(w' &_&H);exact H.
Qed.
Lemma YlKj f s args body ls rt n:@Qgt.spec_ok F f(Ygf n) ->mapped s ->QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body n.
Proof. intros Ok M En;apply(YlKi f _ s args body ls rt n Ok M En);intros vs w _;split;[intros k H;exact H|intros _ _ k H _;exact H]. Qed.
End Rules.
Import Qan QZ.
Open Scope N_scope.
 
Definition YS1 {F}(s:state 64 F)(ws top child nib:word 64)kinds live:Prop:=FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)YaH=Some(ValWord nib) /\
Yb5 s Yc9 Yc8 YG/\
memory s(ws+n2w 24)%w=Word child/\holds(YlK kinds live)(memory s) /\
(YgI live child/\(forall n,live n ->w2n ws+40<=w2n n/\w2n n+Ydr(kinds n)<=w2n top) /\
(forall a b,live a ->live b ->a<>b ->w2n a+Ydr(kinds a)<=w2n b \/w2n b+Ydr(kinds b)<=w2n a) /\
w2n ws+40<=w2n top/\w2n top<=w2n Yz/\w2n YG<=w2n ws/\w2n nib+64<=w2n ws).
Definition Yvt:list mlstring:=[strlit "ws";YaH;strlit "keccak_st";strlit "keccak_pad"].
Lemma YlKk kinds live top a(n:word 64):live n ->w2n n+Ydr(kinds n)<=w2n(top:word 64) ->
(a=n \/match kinds n with|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=Qw0.slot_address n i|_=>False end) ->w2n n<=w2n a/\w2n a+8<=w2n top.
Proof.
intros Lv Fit At;pose proof(w2n_lt top)as T;destruct At as[->|Field].
- destruct(kinds n);cbn[Ydr]in Fit;lia.
- destruct(kinds n);cbn[Ydr]in Fit;try contradiction.
+subst a;rewrite Yq by lia;lia.
+destruct Field as(i&Small& ->);unfold Qw0.slot_address;rewrite Yq by lia;lia.
Qed.
Lemma YlKl {F}(s t:state 64 F)ws top child nib kinds live:YS1 s ws top child nib kinds live ->
(forall key,List.In key Yvt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->YS1 t ws top child nib kinds live.
Proof.
intros(W&N& (K1&K2&K) &C&G&R)Gl Me.
pose proof R as(_&Fit&_&Room&_);pose proof(w2n_lt top)as T.
split;[rewrite Gl by(cbn;tauto);exact W|split;[rewrite Gl by(cbn;tauto);exact N|split]].
{ split;[rewrite Gl by(cbn;tauto);exact K1|split;[rewrite Gl by(cbn;tauto);exact K2|exact K]]. }
split;[rewrite Me;[exact C|rewrite Yq by lia;lia|rewrite Yq by lia;lia]|split;[|exact R]].
apply(holds_local _(memory s)(memory t));[|exact G].
intros a(n&Lv&At);destruct(Fit n Lv)as(Lo&Hi);destruct(YlKk kinds live top a n Lv Hi At)as(X&Y);apply Me;lia.
Qed.
Lemma YlKm {F}(s:state 64 F)ws top child nib kinds live:YS1 s ws top child nib kinds live ->YlKV(memory s)kinds live.
Proof.
intros(_&_&_&_&G&_&Fit&Apart&_&Lim&_);split;[exact G|split;[|exact Apart]].
intros n Lv;pose proof(proj2(Fit n Lv));lia.
Qed.
End Q6J.
Module Qdap.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
 
Local Abbreviation leafb:=(Yi guestFn_ws_account_leaf).
Local Abbreviation lookb:=(Yi guestFn_trie_lookup).
Section Leaf.
Context {F:Type}.
Local Abbreviation work:=(@QcT.YbM F).
Local Abbreviation kept:=(@QaZ.discard).
Lemma YuY(s:state 64 F)p a b:work s p a ->a<=b ->work s p b.
Proof. intros H Le r t k E Nt W;exact(N.le_trans _ _ _(H r t k E Nt W)Le). Qed.
Lemma YlKn(s:state 64 F)e:work s(panLang.Return e) (YI(panLang.Return e:prog 64)).
Proof. intros r t k _ _ W;rewrite Ya7 in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;apply N.le_refl. Qed.
Lemma YlKo:FLOOKUP Yh(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(lookb,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YlKp:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlKq:FLOOKUP Yh(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yi guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
 
Lemma entered(s:state 64 F)f args body ls rt ps b sh vs:panSem.code s=Yh ->FLOOKUP Yh f=Some(ps,(b,sh)) ->extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->body=b/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof.
intros C D Ev(vs0&Args&L&_);rewrite Ev in Args;injection Args as<-;rewrite C in L;unfold lookup_code in L;rewrite D in L.
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma YlKr(u:state 64 F)ws v:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) ->eval u(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]))=Some v ->v=panSem.Val(memory u(ws+n2w 24)%w).
Proof.
intros W E.
assert(A:eval u(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)])=Some(ValWord(ws+n2w 24)%w)).
{ exact(YdC u(strlit "ws")ws 24 W). }
cbn[eval]in E;cbn[eval]in A;rewrite A in E;cbn in E;destruct(classical_dec _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Definition YlKs:N:=Eval vm_compute in YlG2+YlKh+100.
Theorem YlKt(e:state 64 F)ws top child nib kinds live key:mapped e ->YS1 e ws top child nib kinds live ->Ya e(strlit "root")child ->Ya e(strlit "key_hash32")key ->work e lookb YlKs.
Proof.
intros M Fo Rt Ky;pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lim&Fr&Nw).
pose proof(w2n_lt ws)as Tw.
refine(YuY e _ _ _(flat_seq e _ _ _ _(flat_call e _ _ _ _(or_intror eq_refl)_)_)_).
- intros body ls rt En.
refine(YlKi(strlit "key_to_nibbles")_ e _ body ls rt YlG2(nib_ok F)M En _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"))in Q;unfold Ya in Ky;rewrite Ky in Q.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaH)in Q;rewrite N0 in Q.
change(eval e(panLang.Const(n2w 32)))with(Some(ValWord(n2w 32:word 64)))in Q;injection Q as<-;cbn[YlG3].
split;[vm_compute;discriminate|split;[intros k H;exact H|intros _ _ k H;exact H]].
- intros u Eu.
assert(Mu:mapped u)by exact(YQ _ _ _ _ Eu M).
assert(Args:extra.OPT_MMAP(eval e) [Var Local(strlit "key_hash32");panLang.Const(n2w 32);Var Global(strlit "mpt_nib_scratch")]=Some[ValWord key;ValWord(n2w 32);ValWord nib]).
{ cbn[extra.OPT_MMAP];change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"));unfold Ya in Ky;rewrite Ky.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaH);rewrite N0;reflexivity. }
destruct(Qhv.call_none _ _ _ _ Eu)as(b&ls&rt&v&z&En&Run&Back).
destruct(entered e _ _ b ls rt _ _ _ _(proj1 M)YlKp Args En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e0:=x)in Run end.
assert(O0:Ya e0(strlit "out")nib)by reflexivity.
assert(L0:Ya e0(strlit "n")(n2w 32))by reflexivity.
destruct(YaGO e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(change(w2n(n2w 32:word 64))with 32;lia)Run)as(Gz&Mz).
pose proof(YcDV e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)Run)as Pz.
change(2*w2n(n2w 32:word 64))with 64 in Mz,Pz.
assert(Gu:globals u=globals e)by(rewrite Back;exact Gz).
assert(Mm:forall a:word 64,w2n ws+24<=w2n a ->memory u a=memory e a)by(intros a La;rewrite Back;refine(Mz a(or_intror _));clear -Nw La;lia).
assert(Lu:locals u=locals e)by(rewrite Back;reflexivity).
assert(Pu:YyS u nib 64).
{ rewrite Back;exact Pz. }
pose proof(YlKl e u ws top child nib kinds live Fo ltac:(intros q _;now rewrite Gu) (fun a La _=>Mm a La))as Fu.
refine(flat_call u _ _ _ _(or_introl eq_refl)_);intros body ls2 rt2 En2.
assert(Args2:extra.OPT_MMAP(eval u) [Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");panLang.Const(n2w 64)]=Some[ValWord child;ValWord nib;ValWord(n2w 64)]).
{ cbn[extra.OPT_MMAP];change(eval u(Var Local(strlit "root")))with(FLOOKUP(locals u)(strlit "root"));rewrite Lu;unfold Ya in Rt;rewrite Rt.
change(eval u(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals u)YaH);rewrite Gu,N0;reflexivity. }
destruct(entered u _ _ body ls2 rt2 _ _ _ _(proj1 Mu)YlKq Args2 En2)as(-> & ->).
match goal with|- QcT.YbM ?x _ _=>set(e2:=x)end.
exact(YlKg F e2 nib(n2w 64)64 kinds live child(YlKm u ws top child nib kinds live Fu)Lc eq_refl Pu Mu eq_refl eq_refl ltac:(vm_compute;discriminate)).
- vm_compute;discriminate.
Qed.
Lemma YlKu:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Definition leaf_price:N:=Eval vm_compute in YlKs+hash_steps+1000.
Lemma YlKv(s z:state 64 F):Yy z=Yy s ->memory z=memory s/\globals z=globals s.
Proof. intro E;split;[exact(f_equal fst E)|exact(f_equal snd E)]. Qed.
Theorem YlKw(e:state 64 F)ws top child nib kinds live hp addr:mapped e ->YS1 e ws top child nib kinds live ->Ya e(strlit "addr")addr ->Yo e hp ->w2n top<=w2n hp ->w2n hp<=w2n Yz ->work e leafb leaf_price.
Proof.
intros M Fo Ad Hp Top Lim.
pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lt&Fr&Nw).
refine(YuY e _ _ _(flat_bind e _ _ _ _ _ _ _ _ _)_).
{ intros body ls rt En;exact(YlKj(strlit "heap_mark")e _ body ls rt 100(YkS3 F)M En). }
{ intros body ls rt v z En Run.
destruct(mark_run e z body ls rt v(proj1 M)En Run)as(_&Mg);destruct(YlKv e z Mg)as(Mz&Gz).
set(s1:=set_var _ v(set_locals(locals e)z)).
assert(M1:mapped s1)by exact(YQ _ _ _ _ Run M).
assert(G1:globals s1=globals e)by exact Gz.
assert(E1:memory s1=memory e)by exact Mz.
refine(flat_bind s1 _ _ _ _ _ _ _ _ _).
{ intros b1 l1 r1 En1;exact(YlKj(strlit "alloc")s1 _ b1 l1 r1 100(YY3 F)M1 En1). }
intros b1 l1 r1 v1 z1 En1 Run1.
destruct(entered s1(strlit "alloc") [panLang.Const(n2w 32)]b1 l1 r1 _ _ _[ValWord(n2w 32)] (proj1 M1)YlKu eq_refl En1)as(-> & ->).
match type of Run1 with evaluate(_,?x)=_=>set(e1:=x)in Run1 end.
assert(L1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(YdU e1 z1(n2w 32)v1(proj1 M1)L1 Run1)as(p&Hp1&Grow&Q1& -> &Mz1&Gz1).
assert(p=hp)as ->.
{ change(FLOOKUP(globals s1)(strlit "heap_ptr")=Some(ValWord p))in Hp1;rewrite G1 in Hp1;unfold Yo in Hp;rewrite Hp in Hp1;now injection Hp1. }
specialize(Grow Lim);change(w2n(n2w 32:word 64))with 32 in Grow.
set(s2:=set_var _(ValWord hp) (set_locals(locals s1)z1)).
assert(M2:mapped s2)by exact(YQ _ _ _ _ Run1 M1).
assert(E2:memory s2=memory e)by(transitivity(memory z1);[reflexivity|rewrite Mz1;exact E1]).
assert(G2:forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals s2)key=FLOOKUP(globals e)key).
{ intros key Ne;change(globals s2)with(globals z1);rewrite Gz1,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;apply Ne;congruence|].
change(FLOOKUP(globals s1)key=FLOOKUP(globals e)key);now rewrite G1. }
assert(F2:YS1 s2 ws top child nib kinds live).
{ refine(YlKl e s2 ws top child nib kinds live Fo _(fun a _ _=>f_equal(fun m=>m a)E2)).
intros key I;apply G2;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(A2:FLOOKUP(locals s2)(strlit "addr")=Some(ValWord addr)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "addr")=Some(ValWord addr)).
rewrite !FLOOKUP_UPDATE;repeat destruct(decide _)as[Bad|_];try discriminate Bad;exact Ad. }
assert(H2:FLOOKUP(locals s2)(strlit "h")=Some(ValWord hp)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "h")=Some(ValWord hp)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction]. }
refine(flat_seq s2 _ _ _ _(flat_call s2 _ _ _ _(or_intror eq_refl)_)_).
{ intros b3 l3 r3 En3.
refine(YlKi(strlit "keccak256")_ s2 _ b3 l3 r3 hash_steps(keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval s2(Var Local(strlit "addr")))with(FLOOKUP(locals s2)(strlit "addr"))in Q;rewrite A2 in Q.
change(eval s2(Var Local(strlit "h")))with(FLOOKUP(locals s2)(strlit "h"))in Q;rewrite H2 in Q.
change(eval s2(panLang.Const(n2w 20)))with(Some(ValWord(n2w 20:word 64)))in Q;injection Q as<-;unfold priced;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H(N.eq_le_incl _ _ YlG7)). }
intros u Eu.
assert(Mu:mapped u)by exact(YQ _ _ _ _ Eu M2).
pose proof(YfQT s2 u _ _(proj1 M2)Eu)as Gu.
destruct(Qhv.call_none _ _ _ _ Eu)as(_&_&_&_&zu&_&_&Back).
assert(Lu:locals u=locals s2)by(rewrite Back;reflexivity).
pose proof F2 as(W2&_& (Ks&Kp&Als&Alp&Sp1&Sp2) &_).
assert(Fu:YS1 u ws top child nib kinds live).
{ refine(YlKl s2 u ws top child nib kinds live F2(fun key _=>f_equal(fun g=>FLOOKUP g key)Gu)_).
intros a La Ha.
refine(Ybmp s2 u(Var Local(strlit "addr")) (panLang.Const(n2w 20)) (Var Local(strlit "h"))_ _ hp(n2w 20)a(proj1 M2)Ks Kp H2 eq_refl Als Alp _ _ _ _ Eu);pose proof(w2n_lt Yz);lia. }
pose proof Fu as(Wu&_&_&Cu&_).
refine(flat_bind u _ _ _ _ _ _ _ _ _).
{ intros b4 l4 r4 En4.
assert(Args4:extra.OPT_MMAP(eval u) [panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]);Var Local(strlit "h")]=Some[ValWord child;ValWord hp]).
{ destruct En4 as(vs4&Av&_);cbn[extra.OPT_MMAP]in Av|- *.
destruct(eval u(panLang.Load One _))as[c|]eqn:Ec;[|discriminate Av].
pose proof(YlKr u ws c Wu Ec)as ->;rewrite Cu;clear Av.
change(eval u(Var Local(strlit "h")))with(FLOOKUP(locals u)(strlit "h"));rewrite Lu,H2;reflexivity. }
destruct(entered u _ _ b4 l4 r4 _ _ _ _(proj1 Mu)YlKo Args4 En4)as(-> & ->).
match goal with|- QcT.YbM ?x _ _=>set(e4:=x)end.
refine(YlKt e4 ws top child nib kinds live hp Mu _ eq_refl eq_refl);exact Fu. }
intros b4 l4 r4 v4 z4 En4 Run4.
set(s5:=set_var _ v4(set_locals(locals u)z4)).
assert(M5:mapped s5)by exact(YQ _ _ _ _ Run4 Mu).
refine(flat_seq s5 _ _ _ _(flat_call s5 _ _ _ _(or_intror eq_refl)_)_).
{ intros b5 l5 r5 En5;exact(YlKj(strlit "heap_release")s5 _ b5 l5 r5 100(YkS4 F)M5 En5). }
intros u5 _;apply YlKn. }
vm_compute;discriminate.
Qed.
End Leaf.
Print YlKs. Print leaf_price.
End Qdap.
Module Qdaq.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Q3m QwE Qqd QIp QjZ Qyn Qoe Qwx QcB QbM Qw9 QdIs QdYP Qdaj Q6J.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh source_work affine_prices.
 
Definition item_slice(n:N):N:=1000+count_steps n.
Definition YlKx(n:N):N:=item_slice n+1000.
Lemma YlKy p n:p<wrap ->n<=wrap ->Ypd p 0 n<=n.
Proof. intros;span_facts;lia. Qed.
Lemma count_mono a b:a<=b ->count_steps a<=count_steps b.
Proof. intro H;unfold count_steps;apply N.add_le_mono_l,N.mul_le_mono_l;exact H. Qed.
Lemma YlKz(p len n:word 64)k:w2n n<=w2n len ->k<=count_steps(Ypd(w2n p)0(w2n n)) ->k<=count_steps(w2n len).
Proof.
intros Le K;refine(N.le_trans _ _ _ K(count_mono _ _(N.le_trans _ _ _(YlKy _ _(Ymh p) (N.lt_le_incl _ _(Ymh n)))Le))).
Qed.
Lemma YlL0(len n:word 64):len<>n2w 0 ->w2n n<=w2n(len-n2w 1)%w ->w2n n<=w2n len.
Proof.
intros Nz Le;assert(P:0<w2n len).
{ destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Nz;rewrite<-(n2w_w2n len),E;reflexivity|lia]. }
rewrite(QPJ.one_less len P)in Le;lia.
Qed.
Lemma YlL1(a b:word 64):(if asm.word_cmp Lower a b then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n b<=w2n a.
Proof. intro H;tests;numbers;lia. Qed.
Lemma YlL2(a b:word 64):(if asm.word_cmp Equal a b then n2w 1 else n2w 0:word 64)=n2w 0 ->a<>b.
Proof. intros H E;subst;tests;numbers;congruence. Qed.
Lemma YlL3(a b n:word 64):w2n b<=w2n a ->w2n n<=w2n(a-b)%w ->w2n n<=w2n a.
Proof. intros Le H;rewrite(Qw9.sub_value a b Le)in H;lia. Qed.
Ltac shorten:=match goal with E:(if asm.word_cmp Equal ?l(n2w 0)then _ else _)=n2w 0,K:?k<=count_steps(Ypd _ 0(w2n ?n)) |- _=>apply YlL2 in E;assert(k<=count_steps(w2n l))by(refine(YlKz _ l n k _ K);apply(YlL0 l n E);repeat match goal with G:(if asm.word_cmp Lower _ _ then _ else _)=n2w 0|- _=>apply YlL1 in G end;first[assumption|eapply YlL3;eassumption])end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygf,priced].
Section Slices.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_lookup:FLOOKUP Yh(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
 
End Slices.
Definition YlL4:N:=Eval vm_compute in YlKx(2952790016-2701132496).
Print YlL4.
End Qdaq.
Module Qdar.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
Import Qdap Qdaq QbSg QaVK QfD QaVJ QuP QGA Qawg QiN Qcp QmF Qcj Qas Qan.
 
 
Definition Yds3(live:word 64->Prop)(v:word 64):Prop:=YgI live(v-n2w 1)%w.
 
 
Section Read.
Context {F:Type}.
Local Abbreviation lookb:=(Yi guestFn_trie_lookup).
Local Abbreviation work:=(@QcT.YbM F).
 
 
End Read.
End Qdar.
Module Qdas.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
Import Qdap Qdaq QbSg QaVK QfD QaVJ QuP QGA Qawg QiN Qcp QmF Qcj Qas Qan Qdar QbB.
 
Local Abbreviation lookb:=(Yi guestFn_trie_lookup).
Definition storage_tail:prog 64:=ltac:(let b:=eval cbv[Yi guestFn_ws_get_storage body]in(Yi guestFn_ws_get_storage)in
match b with DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ ?t)))=>exact t end).
Section Tail.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@QcT.YbM F).
Lemma flat_if s g p q a:(forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work s p a) ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0 ->work s q a) ->work s(If g p q) (YI(If g p q)+a).
Proof.
intros P Q r t k E good W;rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[v|]eqn:G;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct v as[[w]|x|x y];try solve[injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite<-?Ya7 in W.
- apply bool_decide_spec in Z;destruct(YaL YI q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q w eq_refl Z _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
- assert(Nz:w<>n2w 0)by(intros ->;rewrite bool_decide_eq_true_2 in Z by reflexivity;discriminate Z).
destruct(YaL YI p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl Nz _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
Qed.
Lemma YlL5 s:work s panLang.Skip 1.
Proof. intros r t k _ _ W;rewrite Ya7 in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. Qed.
 
Lemma guard_off s u g q:(forall t,evaluate(q,s)<>(None,t)) ->evaluate(If g q panLang.Skip,s)=(None,u) ->u=s/\exists w,eval s g=Some(ValWord w) /\w=n2w 0.
Proof.
intros Out;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[v|];[|intros B;discriminate B].
destruct v as[[w]|x|x y];try(intros B;discriminate B);destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb].
- rewrite evaluate_eqn;cbn[evaluate_body];intros B;injection B as<-;split;[reflexivity|exists w;split;[reflexivity|apply bool_decide_spec in Z;exact Z]].
- intro B;exfalso;exact(Out u B).
Qed.
Definition YlL6:N:=Eval vm_compute in sharp_steps 32.
Definition tail_price:N:=Eval vm_compute in YlKs+YlL6+YlL4+10000.
End Tail.
Print tail_price.
End Qdas.
Module Qdat.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
Import Qdap Qdaq QbSg QaVK QfD QaVJ QuP QGA Qawg QiN Qcp QmF Qcj Qas Qan Qdar QbB.
 
Local Abbreviation lookb:=(Yi guestFn_trie_lookup).
Import Qdas.
 
Definition walkb0:prog 64:=Yi guestFn_trie_walk.
Definition YlL7:prog 64:=match walkb0 with Dec _ _ _(Seq w _)=>w|_=>panLang.Skip end.
Definition YlL8:prog 64:=match YlL7 with While _ b=>b|_=>panLang.Skip end.
Definition no_leaf:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Local Opaque evaluate Yh guestAst source_work YlL8.
Local Abbreviation lookz:=(Yi guestFn_trie_lookup).
Lemma YlL9 {F} (s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->@QcT.YbM F(set_var key v s)q n) ->
@QcT.YbM F s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;lia].
rewrite<-?Ya7 in W;change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(bool_decide _)eqn:Bs;cbn beta iota in W;[|injection W as<-;lia].
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl o z j B Nt J);lia.
Qed.
Definition YlLA:N:=Eval vm_compute in YlG2+300.
Definition YlLB:N:=Eval vm_compute in YlLA+YlL6+10000.
Print YlLB.
End Qdat.
Module Qdau.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
Import Qdap Qdaq QbSg QaVK QfD QaVJ QuP QGA Qawg QiN Qcp QmF Qcj Qas Qan Qdar QbB Qdas Qdat QoQ Ql2.
 
Local Abbreviation work:=(@QcT.YbM _).
Local Abbreviation readb:=(Yi guestFn_buffer_read).
Local Abbreviation pushb:=(Yi guestFn_stack_push).
Lemma seq_none {F} (s u:state 64 F)p q:evaluate(Seq p q,s)=(None,u) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]m];[discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma if_none {F} (s u:state 64 F)g p q:evaluate(If g p q,s)=(None,u) ->exists w,eval s g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then p else q),s)=(None,u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;exists w;split;[reflexivity|destruct(negb _);exact E].
Qed.
Lemma YlLC {F} (s u:state 64 F)x e:evaluate(Assign Local x e,s)=(None,u) ->exists v,eval s e=Some v/\u=set_var x v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-;exists v;split;reflexivity|discriminate E].
Qed.
Lemma skip_none {F} (s u:state 64 F):evaluate(panLang.Skip,s)=(None,u) ->u=s.
Proof. intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;congruence. Qed.
Lemma YlLD {F} (s:state 64 F)p n:mapped s ->(match YdL YvH p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q r t k E Nt W;destruct(YdL YvH p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
exact(N.le_trans _ _ _(Ye8 _ Yza _ _ P s _ _ _ M E Nt W)Q).
Qed.
Lemma keep {F} (s:state 64 F)x y v w:x<>y ->Ya s x w ->Ya(set_var y v s)x w.
Proof. intros N H;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[congruence|exact H]. Qed.
Lemma put {F} (s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Q];[reflexivity|congruence]. Qed.
Lemma YlLE:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlLF:FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma short_scan base rate n b:n<=b ->QoQ.scan_steps base rate n<=base+rate*(b/8+7).
Proof.
intro L;unfold QoQ.scan_steps;pose proof(N.Div0.div_le_mono n b 8 L);pose proof(N.mod_lt n 8 ltac:(discriminate)).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma copy_at {F} (s:state 64 F)a b c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->QJ.entry_call s(strlit "memcpy") [a;b;c]body ls rt ->work(set_locals ls(dec_clock s))body(38+96*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va vb,extra.OPT_MMAP(eval s) [a;b;c]=Some[va;vb;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a),(eval s b);try discriminate Args;do 2 eexists;reflexivity. }
destruct A2 as(va&vb&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlLE A2 En)as(-> & ->).
refine(YuY _ _ _ _(YkPf _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 38 96 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
Lemma zero_at {F} (s:state 64 F)a c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->QJ.entry_call s(strlit "memzero") [a;c]body ls rt ->work(set_locals ls(dec_clock s))body(36+65*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va,extra.OPT_MMAP(eval s) [a;c]=Some[va;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a);try discriminate Args;eexists;reflexivity. }
destruct A2 as(va&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlLF A2 En)as(-> & ->).
refine(YuY _ _ _ _(YkPg _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 36 65 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
 
Definition YlLG:exp 64:=Cmp Lower(Var Local(strlit "start")) (Var Local(strlit "buf_len")).
Definition YlLH:prog 64:=Assign Local(strlit "avail") (Op Sub[Var Local(strlit "buf_len");Var Local(strlit "start")]).
Definition YlLI:prog 64:=If(Cmp Lower(Var Local(strlit "size")) (Var Local(strlit "avail"))) (Assign Local(strlit "avail") (Var Local(strlit "size")))panLang.Skip.
Definition YlLJ:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "out");Op Add[Var Local(strlit "buf");Var Local(strlit "start")];Var Local(strlit "avail")].
Definition YlLK:prog 64:=panLang.Call(Some(None,None)) (strlit "memzero") [Op Add[Var Local(strlit "out");Var Local(strlit "avail")];Op Sub[Var Local(strlit "size");Var Local(strlit "avail")]].
Lemma read_shape:readb=Dec(strlit "avail")One(panLang.Const(n2w 0)) (Seq(If YlLG(Seq YlLH(Seq YlLI YlLJ))panLang.Skip) (Seq YlLK(panLang.Return(panLang.Const(n2w 0))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlLL {F} (s u:state 64 F)sz a:Ya s(strlit "size")sz ->Ya s(strlit "avail")a ->evaluate(YlLI,s)=(None,u) ->Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz.
Proof.
intros Sz Av E;destruct(if_none _ _ _ _ _ E)as(w&G&E2).
assert(G2:w=if word_lo sz a then n2w 1 else n2w 0).
{ cbn[eval lookup_kvar]in G;unfold Ya in Sz,Av;rewrite Sz,Av in G;cbn[ValWord word_cmp]in G;destruct(word_lo sz a);injection G as<-;reflexivity. }
rewrite word_lo_w2n in G2;destruct(w2n sz<?w2n a)eqn:C;subst w.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E2;cbn iota in E2.
destruct(YlLC _ _ _ _ E2)as(v&V& ->);cbn[eval lookup_kvar]in V;unfold Ya in Sz;rewrite Sz in V;injection V as<-.
split;[apply keep;[discriminate|exact Sz]|exists sz;split;[apply put|apply N.le_refl]].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E2;cbn iota in E2;rewrite(skip_none _ _ E2).
split;[exact Sz|exists a;split;[exact Av|apply N.ltb_ge in C;exact C]].
Qed.
Lemma YlLM {F} (s u:state 64 F)f args x w:evaluate(panLang.Call(Some(None,None))f args,s)=(None,u) ->Ya s x w ->Ya u x w.
Proof. intros E H;destruct(Qhv.call_none _ _ _ _ E)as(_&_&_&_&y&_&_&Back);unfold Ya;rewrite Back;exact H. Qed.
Lemma YlLN {F} (s u:state 64 F):evaluate(YlLH,s)=(None,u) ->exists a,u=set_var(strlit "avail") (ValWord a)s.
Proof.
intro E;destruct(YlLC _ _ _ _ E)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V.
cbn[lookup_kvar]in V;destruct(FLOOKUP(locals s)(strlit "buf_len"))as[[[a]| |]|],(FLOOKUP(locals s)(strlit "start"))as[[[b]| |]|];try discriminate V;cbn in V;injection V as<-;eexists;reflexivity.
Qed.
Definition short_read:N:=Eval vm_compute in 2000+(38+96*(32/8+7))+(36+65*(32/8+7)).
Theorem YlLO {F} (s:state 64 F)sz:mapped s ->Ya s(strlit "size")sz ->w2n sz<=32 ->work s readb short_read.
Proof.
intros M Sz Le;rewrite read_shape.
refine(YuY s _ _ _(YlL9 s _ _ _ _(1+((300+(38+96*(32/8+7)))+(1+((200+(36+65*(32/8+7)))+100))))_)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as<-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M.
assert(S1:Ya s1(strlit "size")sz)by(apply keep;[discriminate|exact Sz]).
assert(A1:Ya s1(strlit "avail") (n2w 0))by apply put.
clearbody s1.
apply flat_seq.
- refine(YuY s1 _ _ _(flat_if s1 _ _ _(200+(38+96*(32/8+7)))_ _)_);[| |vm_compute;discriminate].
+intros w _ _.
refine(YuY s1 _ _ _(flat_seq s1 _ _ 50(81+(38+96*(32/8+7))) (YlLD s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros m Em;pose proof(YQ _ _ _ _ Em M1)as Mm;destruct(YlLN _ _ Em)as(a&Q).
assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put);clear Q Em.
refine(YuY m _ _ _(flat_seq m _ _ 50(30+(38+96*(32/8+7))) (YlLD m _ _ Mm _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YQ _ _ _ _ Eu Mm)as Mu;destruct(YlLL _ _ sz a Sm Am Eu)as(_&b&Ab&Lb).
refine(YuY u _ _ _(flat_call u _ _ _(38+96*(32/8+7)) (or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros body ls rt En;exact(copy_at u _ _(Var Local(strlit "avail"))b 32 body ls rt Mu Ab(N.le_trans _ _ _ Lb Le)ltac:(discriminate)En).
+intros w _ _;refine(YuY _ _ _ _(YlL5 _)_);vm_compute;discriminate.
- intros u Eu;pose proof(YQ _ _ _ _ Eu M1)as Mu.
assert(St:Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz).
{ destruct(if_none _ _ _ _ _ Eu)as(w&_&E2);destruct(negb _)in E2.
- destruct(seq_none _ _ _ _ E2)as(m&E3&E4);destruct(seq_none _ _ _ _ E4)as(m2&E5&E6).
destruct(YlLN _ _ E3)as(a&Q);assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put).
destruct(YlLL _ _ sz a Sm Am E5)as(S2&b&A2&L2).
split;[exact(YlLM _ _ _ _ _ _ E6 S2)|exists b;split;[exact(YlLM _ _ _ _ _ _ E6 A2)|exact L2]].
- rewrite(skip_none _ _ E2);split;[exact S1|exists(n2w 0);split;[exact A1|apply N.le_0_l]]. }
destruct St as(Su&b&Ab&Lb).
assert(Arg:eval u(Op Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-b)%w)).
{ unfold Ya in Su,Ab;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Su,Ab;reflexivity. }
assert(Small:w2n(sz-b)%w<=32).
{ assert(Q:w2n(sz-b)%w=w2n sz-w2n b)by(apply word_sub_w2n;apply WORD_LS;exact Lb);rewrite Q;lia. }
refine(YuY u _ _ _(flat_seq u _ _ _ 100(flat_call u _ _ _(36+65*(32/8+7)) (or_intror eq_refl)_) (fun x _=>_))_);[| |vm_compute;discriminate].
{ intros body ls rt En;exact(zero_at u _ _ _ 32 body ls rt Mu Arg Small ltac:(discriminate)En). }
refine(YuY _ _ _ _(YlKn _ _)_);vm_compute;discriminate.
Qed.
Print short_read.
 
Definition YlLP k:exp 64:=panLang.Load panLang.One(Op Add[Var Global(strlit "ev");panLang.Const(n2w k)]).
Definition YlLQ:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "ns");YlLP 8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition YlLR:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq(If _ g _)_))=>g|_=>panLang.Skip end.
Definition YlLS:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition push_full:prog 64:=match YlLR with Seq a _=>a|_=>panLang.Skip end.
Definition YlLT:prog 64:=match YlLR with Seq _(Dec _ _ _(Seq a _))=>a|_=>panLang.Skip end.
Definition YlLU:prog 64:=match YlLR with Seq _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YlLV:exp 64:=Cmp NotLower(Var Local(strlit "sp")) (Var Local(strlit "cap")).
Lemma push_shape:pushb=Dec(strlit "sp")One(YlLP 16) (Dec(strlit "cap")One(YlLP 232) (Seq(If YlLV YlLR panLang.Skip)YlLS)).
Proof. vm_compute;reflexivity. Qed.
Lemma grow_shape:YlLR=Seq push_full(Dec(strlit "ncap")One(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])
(Seq YlLT(DecCall(strlit "ns")One(strlit "scratch_alloc") [Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]] (Seq YlLQ YlLU)))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlLW:exists g e,YlLT=If g(Assign Local(strlit "ncap")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma Ykn1:exists g e,push_full=If g(Raise(strlit "EvmErr")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YlLX {F} (s u:state 64 F)t e:evaluate(Raise t e,s)=(None,u) ->False.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E.
Qed.
Definition YlLY:N:=Eval vm_compute in match YaW(Ykav Ykdi) (strlit "scratch_alloc")with Some n=>n|None=>0 end.
Print YlLY.
Lemma YlLZ {F} (s:state 64 F)args body ls rt:mapped s ->QJ.entry_call s(strlit "scratch_alloc")args body ls rt ->work(set_locals ls(dec_clock s))body YlLY.
Proof.
intros M(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yh(strlit "scratch_alloc"))as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
refine(YMM _ ps b sh YlLY D _(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W);vm_compute;reflexivity.
Qed.
Definition push_fee:N:=Eval vm_compute in 2000+YlLY+(38+96*(32768/8+7)).
Print push_fee.
Theorem YlLa {F} (s:state 64 F)h:mapped s ->eval s(YlLP 16)=Some(ValWord h) ->w2n h<=1024 ->work s pushb push_fee.
Proof.
intros M Hh Le;rewrite push_shape.
refine(YuY s _ _ _(YlL9 s _ _ _ _(100+(YlLY+(38+96*(32768/8+7))+1500))_)_);[|vm_compute;discriminate].
intros v V;rewrite Hh in V;injection V as<-.
assert(P1:Ya(set_var(strlit "sp") (ValWord h)s) (strlit "sp")h)by apply put.
assert(M1:mapped(set_var(strlit "sp") (ValWord h)s))by exact M.
set(s1:=set_var _ _ s)in*;clearbody s1;clear Hh M s.
refine(YuY s1 _ _ _(YlL9 s1 _ _ _ _(YlLY+(38+96*(32768/8+7))+1500)_)_);[|vm_compute;discriminate].
intros v V;clear V.
assert(P2:Ya(set_var(strlit "cap")v s1) (strlit "sp")h)by(apply keep;[discriminate|exact P1]).
assert(M2:mapped(set_var(strlit "cap")v s1))by exact M1.
set(s2:=set_var _ _ s1)in*;clearbody s2;clear P1 M1 s1.
refine(YuY s2 _ _ _(flat_seq s2 _ _(YlLY+(38+96*(32768/8+7))+1200)200(YuY s2 _ _ _(flat_if s2 _ _ _(YlLY+(38+96*(32768/8+7))+1100)_ _)_) (fun u Eu=>YlLD u _ _(YQ _ _ _ _ Eu M2)_))_);
[| |vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
2:{ intros w _ _;refine(YuY _ _ _ _(YlL5 _)_);vm_compute;discriminate. }
intros w _ _;rewrite grow_shape.
refine(YuY s2 _ _ _(flat_seq s2 _ _ 100(YlLY+(38+96*(32768/8+7))+900) (YlLD s2 _ _ M2 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;assert(u=s2)as ->.
{ destruct Ykn1 as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2;[destruct(YlLX _ _ _ _ E2)|exact(skip_none _ _ E2)]. }
clear Eu.
refine(YuY s2 _ _ _(YlL9 s2 _ _ _ _(YlLY+(38+96*(32768/8+7))+800)_)_);[|vm_compute;discriminate].
intros v2 _.
assert(P3:Ya(set_var(strlit "ncap")v2 s2) (strlit "sp")h)by(apply keep;[discriminate|exact P2]).
assert(M3:mapped(set_var(strlit "ncap")v2 s2))by exact M2.
set(s3:=set_var _ _ s2)in*;clearbody s3;clear P2 M2 s2.
refine(YuY s3 _ _ _(flat_seq s3 _ _ 100(YlLY+(38+96*(32768/8+7))+600) (YlLD s3 _ _ M3 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YQ _ _ _ _ Eu M3)as M4.
assert(P4:Ya u(strlit "sp")h).
{ destruct YlLW as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2.
- destruct(YlLC _ _ _ _ E2)as(v3&_& ->);apply keep;[discriminate|exact P3].
- rewrite(skip_none _ _ E2);exact P3. }
clear Eu P3 M3 s3.
refine(YuY u _ _ _(flat_bind u _ _ _ _ _ YlLY((38+96*(32768/8+7))+500) (fun body ls rt En=>YlLZ u _ body ls rt M4 En)_)_);[|vm_compute;discriminate].
intros body ls rt v3 z _ Run.
assert(P5:Ya(set_var(strlit "ns")v3(set_locals(locals u)z)) (strlit "sp")h)by(apply keep;[discriminate|exact P4]).
assert(M5:mapped(set_var(strlit "ns")v3(set_locals(locals u)z)))by exact(YQ _ _ _ _ Run M4).
set(s6:=set_var _ _ _)in*;clearbody s6;clear Run P4 M4 z u.
assert(Arg:eval s6(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(h*n2w 32)%w)).
{ unfold Ya in P5;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite P5;reflexivity. }
assert(Small:w2n(h*n2w 32)%w<=32768).
{ rewrite<-(n2w_w2n h),word_mul_n2w,w2n_n2w;refine(N.le_trans _ _ _(N.Div0.mod_le _ _)_);lia. }
refine(YuY s6 _ _ _(flat_seq s6 _ _(100+(38+96*(32768/8+7)))200(YuY s6 _ _ _(flat_call s6 _ _ _(38+96*(32768/8+7)) (or_intror eq_refl)_)_) (fun x Ex=>YlLD x _ _(YQ _ _ _ _ Ex M5)_))_);
[|vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
intros b1 l1 r1 En;exact(copy_at s6 _ _ _ _ 32768 b1 l1 r1 M5 Arg Small ltac:(discriminate)En).
Qed.
End Qdau.
Module Qdav.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
Import Qdap Qdaq QbSg QaVK QfD QaVJ QuP QGA Qawg QiN Qcp QmF Qcj Qas Qan Qdar QbB Qdas Qdat QoQ Ql2 Qdau.
 
Local Abbreviation work:=(@QcT.YbM _).
Local Abbreviation readb:=(Yi guestFn_buffer_read).
Definition wide_read:N:=Eval vm_compute in 2000+(38+96*(1024/8+7))+(36+65*(1024/8+7)).
Theorem YlLb {F} (s:state 64 F)sz:mapped s ->Ya s(strlit "size")sz ->w2n sz<=1024 ->work s readb wide_read.
Proof.
intros M Sz Le;rewrite read_shape.
refine(YuY s _ _ _(YlL9 s _ _ _ _(1+((300+(38+96*(1024/8+7)))+(1+((200+(36+65*(1024/8+7)))+100))))_)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as<-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M.
assert(S1:Ya s1(strlit "size")sz)by(apply keep;[discriminate|exact Sz]).
assert(A1:Ya s1(strlit "avail") (n2w 0))by apply put.
clearbody s1.
apply flat_seq.
- refine(YuY s1 _ _ _(flat_if s1 _ _ _(200+(38+96*(1024/8+7)))_ _)_);[| |vm_compute;discriminate].
+intros w _ _.
refine(YuY s1 _ _ _(flat_seq s1 _ _ 50(81+(38+96*(1024/8+7))) (YlLD s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros m Em;pose proof(YQ _ _ _ _ Em M1)as Mm;destruct(YlLN _ _ Em)as(a&Q).
assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put);clear Q Em.
refine(YuY m _ _ _(flat_seq m _ _ 50(30+(38+96*(1024/8+7))) (YlLD m _ _ Mm _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YQ _ _ _ _ Eu Mm)as Mu;destruct(YlLL _ _ sz a Sm Am Eu)as(_&b&Ab&Lb).
refine(YuY u _ _ _(flat_call u _ _ _(38+96*(1024/8+7)) (or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros body ls rt En;exact(copy_at u _ _(Var Local(strlit "avail"))b 1024 body ls rt Mu Ab(N.le_trans _ _ _ Lb Le)ltac:(discriminate)En).
+intros w _ _;refine(YuY _ _ _ _(YlL5 _)_);vm_compute;discriminate.
- intros u Eu;pose proof(YQ _ _ _ _ Eu M1)as Mu.
assert(St:Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz).
{ destruct(if_none _ _ _ _ _ Eu)as(w&_&E2);destruct(negb _)in E2.
- destruct(seq_none _ _ _ _ E2)as(m&E3&E4);destruct(seq_none _ _ _ _ E4)as(m2&E5&E6).
destruct(YlLN _ _ E3)as(a&Q);assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put).
destruct(YlLL _ _ sz a Sm Am E5)as(S2&b&A2&L2).
split;[exact(YlLM _ _ _ _ _ _ E6 S2)|exists b;split;[exact(YlLM _ _ _ _ _ _ E6 A2)|exact L2]].
- rewrite(skip_none _ _ E2);split;[exact S1|exists(n2w 0);split;[exact A1|apply N.le_0_l]]. }
destruct St as(Su&b&Ab&Lb).
assert(Arg:eval u(Op Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-b)%w)).
{ unfold Ya in Su,Ab;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Su,Ab;reflexivity. }
assert(Small:w2n(sz-b)%w<=1024).
{ assert(Q:w2n(sz-b)%w=w2n sz-w2n b)by(apply word_sub_w2n;apply WORD_LS;exact Lb);rewrite Q;lia. }
refine(YuY u _ _ _(flat_seq u _ _ _ 100(flat_call u _ _ _(36+65*(1024/8+7)) (or_intror eq_refl)_) (fun x _=>_))_);[| |vm_compute;discriminate].
{ intros body ls rt En;exact(zero_at u _ _ _ 1024 body ls rt Mu Arg Small ltac:(discriminate)En). }
refine(YuY _ _ _ _(YlKn _ _)_);vm_compute;discriminate.
Qed.
Print wide_read.
End Qdav.
Module Qdaw.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
Import Qdap Qdaq QbSg QaVK QfD QaVJ QuP QGA Qawg QiN Qcp QmF Qcj Qas Qan Qdar QbB Qdas Qdat QoQ Ql2 Qdau.
Import Parameters.
 
Local Abbreviation work:=(@QcT.YbM _).
Local Abbreviation pushb:=(Yi guestFn_stack_push).
Local Opaque push_fee YlLY.
Definition deep {F} (t:state 64 F):Prop:=exists ev h,FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\memory t(ev+n2w 16)%w=panSem.Word h/\1024<w2n h.
Definition doomed {F} (r:option(panSem.result 64)) (t:state 64 F):Prop:=match r with|None|Some(panSem.Return _)=>deep t|Some Error|Some TimeOut|Some(FinalFFI _)=>True|_=>False end.
Lemma YlLc {F} (s t:state 64 F):memory t=memory s ->globals t=globals s ->deep s ->deep t.
Proof. intros M G(ev&h&E&C&L);exists ev,h;rewrite M,G;auto. Qed.
Lemma YlLd {F} r(s t:state 64 F):memory t=memory s ->globals t=globals s ->doomed r s ->doomed r t.
Proof. intros M G;destruct r as[[]|];cbn;auto;exact(YlLc s t M G). Qed.
 
Definition grown {F} h(x:option(panSem.result 64)*state 64 F):Prop:=match fst x with|None=>Ya(snd x) (strlit "sp")h/\w2n h+1<18446744073709551616|Some Error|Some TimeOut=>True|_=>False end.
Lemma YlLe {F} h(s u:state 64 F)p q:evaluate(p,s)=(None,u) ->grown h(evaluate(q,u)) ->grown h(evaluate(Seq p q,s)).
Proof. intros E G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E;exact G. Qed.
Lemma restored {F} (s t:state 64 F)key h:key<>strlit "sp" ->Ya t(strlit "sp")h ->Ya(set_locals(res_var(locals t) (key,FLOOKUP(locals s)key))t) (strlit "sp")h.
Proof.
intros N H;unfold Ya in*;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Q|_];[congruence|exact H].
Qed.
Lemma YlLf {F} h(s:state 64 F)key sh e q v:key<>strlit "sp" ->eval s e=Some v ->grown h(evaluate(q,set_var key v s)) ->grown h(evaluate(Dec key sh e q,s)).
Proof.
intros N V G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;destruct(bool_decide _);[|exact Logic.I].
change(set_locals(locals s|+ (key,v))s)with(set_var key v s).
destruct(evaluate(q,set_var key v s))as[[r|]t]eqn:E;unfold grown in*;cbn[fst snd]in*;[exact G|split;[exact(restored s t key h N(proj1 G))|exact(proj2 G)]].
Qed.
Lemma YlLg {F} h(s:state 64 F)g p q w:eval s g=Some(ValWord w) ->w<>n2w 0 ->grown h(evaluate(p,s)) ->grown h(evaluate(If g p q,s)).
Proof. intros V N G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;cbn[ValWord];destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact G]. Qed.
Lemma YlLh {F} h(s z:state 64 F)key sh f args q body ls rt v:key<>strlit "sp" ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->grown h(evaluate(q,set_var key v(set_locals(locals s)z))) ->grown h(evaluate(DecCall key sh f args q,s)).
Proof.
intros N(vs&A&L&T)B G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L;destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,B;destruct(andb _ _);[|exact Logic.I].
destruct(evaluate(q,_))as[[r|]t]eqn:E;unfold grown in*;cbn[fst snd]in*;[exact G|split;[exact(restored s t key h N(proj1 G))|exact(proj2 G)]].
Qed.
Lemma YlLi:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma cell_word {F} (s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
intro E;cbn[eval]in E;destruct(eval s e)as[[[a]| |]|];try discriminate E;cbn[mem_load mem_load_f]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E;injection E as<-;destruct(memory s a);eexists;reflexivity.
Qed.
Lemma YlLj {F} h(s:state 64 F):mapped s ->Ya s(strlit "sp")h ->1024<w2n h ->grown h(evaluate(YlLQ,s)).
Proof.
intros M Sp Hi;unfold YlLQ;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|exact Logic.I].
assert(Shape:exists d c,vs=[ValWord d;ValWord c;ValWord(h*n2w 32)%w] \/exists d,vs=[d;ValWord c;ValWord(h*n2w 32)%w]).
{ cbn[extra.OPT_MMAP]in A.
destruct(eval s(Var Local(strlit "ns")))as[d|];[|discriminate A].
destruct(eval s(YlLP 8))as[c|]eqn:Ec;[|discriminate A];destruct(cell_word _ _ _ Ec)as(c' & ->).
assert(Arg:eval s(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(h*n2w 32)%w)).
{ unfold Ya in Sp;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Sp;reflexivity. }
rewrite Arg in A;injection A as<-;exists(n2w 0),c';right;exists d;reflexivity. }
assert(Sh:exists d c,vs=[d;ValWord c;ValWord(h*n2w 32)%w]).
{ destruct Shape as(d&c& [->|(d' & ->)]);eauto. }
clear Shape;destruct Sh as(d&c& ->).
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|exact Logic.I].
destruct(clock s=?0);[exact Logic.I|].
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite YlLi in L;destruct(andb _ _)eqn:Ok in L;[|discriminate L].
assert(B:(body,(ls,rt))=(Yi guestFn_memcpy,(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],[d;ValWord c;ValWord(h*n2w 32)%w]),One)))by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>(body,(ls,rt))end)L)).
pose proof(f_equal fst B:body=Yi guestFn_memcpy)as B1;pose proof(f_equal(fun x=>fst(snd x))B:ls=FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],[d;ValWord c;ValWord(h*n2w 32)%w]))as B2;clear B L;rewrite B1,B2;clear B1 B2 body ls.
rewrite fix_clock_evaluate;set(en:=set_locals _ _).
assert(Dw:exists dw,d=ValWord dw).
{ apply andb_true_iff in Ok as(_&Sh);apply bool_decide_spec in Sh;cbn in Sh;destruct d as[[w]| |];[eexists;reflexivity| |];exfalso;inversion Sh;discriminate. }
destruct Dw as(dw& ->).
pose proof(QbE7.YfX3 en)as Cases.
destruct(evaluate(Yi guestFn_memcpy,en))as[r t]eqn:E;cbn in Cases.
destruct Cases as[Fatal|(v&Ret)].
- destruct Fatal as[Q|Q];cbn in Q;subst r;exact Logic.I.
- cbn in Ret;subst r.
assert(Lim:w2n(h*n2w 32)%w<=heapEnd+31).
{ refine(QaDM.YbhL en t dw _ v(M:mapped en)_ _ E);unfold en,Ya;cbn[set_locals locals List.map fst ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(negb _);[exact Logic.I|].
split;[exact Sp|cbn[snd]].
rewrite<-(n2w_w2n h),word_mul_n2w,w2n_n2w in Lim.
pose proof(w2n_lt h)as Up;change(dimword 64)with 18446744073709551616 in*.
destruct(N.eq_dec(w2n h)18446744073709551615)as[Q|Q];[|lia].
rewrite Q in Lim;vm_compute in Lim;contradiction Lim;reflexivity.
Qed.
Definition YlLk:prog 64:=If(Cmp Equal(Var Local(strlit "sp")) (panLang.Const(n2w 1024))) (Raise(strlit "EvmErr") (panLang.Const(n2w 3)))panLang.Skip.
Definition YlLl:prog 64:=match YlLS with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Definition YlLm:prog 64:=panLang.Store(Yfs(strlit "ev")16) (Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)]).
Lemma YlLn:YlLS=Seq YlLk(Seq YlLl(Seq YlLm(panLang.Return(panLang.Const(n2w 0))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlLo:exists a e,YlLl=panLang.Store a e. Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YlLp:exists a b c d,YlLU=Seq(panLang.Store a b) (panLang.Store c d). Proof. do 4 eexists;vm_compute;reflexivity. Qed.
Lemma YlLq {F} (s:state 64 F)a e:(exists t,evaluate(panLang.Store a e,s)=(None,t) /\locals t=locals s) \/fst(evaluate(panLang.Store a e,s))=Some Error.
Proof.
destruct(evaluate(panLang.Store a e,s))as[r t]eqn:E;assert(R:r=None \/r=Some Error).
{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s a)as[[[w]| |]|],(eval s e)as[v|];try(injection E as<- _;right;reflexivity).
destruct(mem_stores _ _ _ _);injection E as<- _;[left|right];reflexivity. }
destruct R as[-> | ->];[left;exists t;split;[reflexivity|exact(proj1(QaL.Ybl _ _ _ _ E))]|right;reflexivity].
Qed.
Lemma YlLr {F} h(s:state 64 F):Ya s(strlit "sp")h ->w2n h+1<18446744073709551616 ->grown h(evaluate(YlLU,s)).
Proof.
intros Sp Up;destruct YlLp as(a&b&c&d& ->);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(YlLq s a b)as[(t&E&L)|E];[rewrite E|destruct(evaluate(panLang.Store a b,s))as[r t];cbn[fst]in E;subst r;exact Logic.I].
destruct(YlLq t c d)as[(u&E2&L2)|E2];[rewrite E2|unfold grown;rewrite E2;exact Logic.I].
split;[unfold Ya;cbn[snd];rewrite L2,L;exact Sp|exact Up].
Qed.
Lemma YlLs {F} (s t:state 64 F)h r:Ya s(strlit "sp")h ->1024<w2n h ->w2n h+1<18446744073709551616 ->evaluate(YlLS,s)=(r,t) ->doomed r t/\r<>None.
Proof.
intros Sp Hi Up E;rewrite YlLn in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(T:evaluate(YlLk,s)=(None,s)).
{ unfold YlLk;rewrite evaluate_eqn;cbn[evaluate_body eval lookup_kvar];unfold Ya in Sp;rewrite Sp;cbn[ValWord].
assert(N:asm.word_cmp Equal h(n2w 1024)=false).
{ cbn[asm.word_cmp];apply bool_decide_eq_false_2;intros ->;vm_compute in Hi;discriminate Hi. }
rewrite N;rewrite bool_decide_eq_true_2 by reflexivity;cbn[negb];rewrite evaluate_eqn;reflexivity. }
rewrite T in E;clear T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct YlLo as(a&e&Q);rewrite Q in E;clear Q.
destruct(YlLq s a e)as[(m&Em&L)|Em];[rewrite Em in E|destruct(evaluate(panLang.Store a e,s))as[r1 t1];cbn[fst]in Em;subst r1;injection E as<- <-;split;[exact Logic.I|discriminate]].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Sm:Ya m(strlit "sp")h)by(unfold Ya;rewrite L;exact Sp).
destruct(YlLq m(Yfs(strlit "ev")16) (Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))as[(u&Eu&Lu)|Eu];fold YlLm in Eu;
[rewrite Eu in E|destruct(evaluate(YlLm,m))as[r1 t1];cbn[fst]in Eu;subst r1;injection E as<- <-;split;[exact Logic.I|discriminate]].
assert(Dp:deep u).
{ destruct(FLOOKUP(globals m)(strlit "ev"))as[ve|]eqn:Ge.
2:{ exfalso;unfold YlLm,Yfs in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval extra.OPT_MMAP lookup_kvar]in Eu;rewrite Ge in Eu;discriminate Eu. }
assert(Ve:exists ev,ve=ValWord ev).
{ unfold YlLm,Yfs in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval extra.OPT_MMAP lookup_kvar]in Eu;rewrite Ge in Eu;destruct ve as[[w]| |];[eexists;reflexivity| |];cbn in Eu;discriminate Eu. }
destruct Ve as(ev& ->).
assert(V:eval m(Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)])=Some(ValWord(h+n2w 1)%w)).
{ unfold Ya in Sm;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Sm;change(Some(ValWord(h+(n2w 1+n2w 0))%w)=Some(ValWord(h+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(QaG.YbK _ _ _ _ _ _(YdC m(strlit "ev")ev 16 Ge)V Eu)as(_&Cell&_).
exists ev,(h+n2w 1)%w;split;[rewrite(proj2(QaL.Ybl _ _ _ _ Eu));exact Ge|split;[exact Cell|]].
rewrite<-(n2w_w2n h),word_add_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- <-;(split;[|discriminate]);[exact Dp|exact Logic.I].
Qed.
Lemma YlLt {F} (s:state 64 F)key sh e q v:eval s e=Some v ->(forall r t,evaluate(q,set_var key v s)=(r,t) ->doomed r t/\r<>None) ->forall r t,evaluate(Dec key sh e q,s)=(r,t) ->doomed r t/\r<>None.
Proof.
intros V H r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(bool_decide _)in E;[|injection E as<- <-;split;[exact Logic.I|discriminate]].
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in E.
destruct(evaluate(q,set_var key v s))as[r1 t1]eqn:Q;injection E as<- <-;destruct(H _ _ eq_refl)as(D&N).
split;[exact(YlLd r1 t1 _ eq_refl eq_refl D)|exact N].
Qed.
Lemma YlLu {F} (s:state 64 F)p h:1024<w2n h ->grown h(evaluate(p,s)) ->forall r t,evaluate(Seq p YlLS,s)=(r,t) ->doomed r t/\r<>None.
Proof.
intros Hi G r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u];cbn in G.
- injection E as<- <-;destruct o;try contradiction G;(split;[exact Logic.I|discriminate]).
- exact(YlLs u t h r(proj1 G)Hi(proj2 G)E).
Qed.
 
Theorem YlLv {F} (s:state 64 F)h:mapped s ->eval s(YlLP 16)=Some(ValWord h) ->1024<w2n h ->
(forall r t,evaluate(pushb,s)=(r,t) ->doomed r t ->r<>None ->False) ->work s pushb push_fee.
Proof.
intros M Hh Hi Not;rewrite push_shape in*.
refine(YuY s _ _ _(YlL9 s _ _ _ _(100+(YlLY+(38+96*(32768/8+7))+1500))_)_);[|vm_compute;discriminate].
intros v V;rewrite Hh in V;injection V as<-.
assert(P1:Ya(set_var(strlit "sp") (ValWord h)s) (strlit "sp")h)by apply put.
assert(M1:mapped(set_var(strlit "sp") (ValWord h)s))by exact M.
pose proof(YlLt s(strlit "sp")One(YlLP 16) (Dec(strlit "cap")One(YlLP 232) (Seq(If YlLV YlLR panLang.Skip)YlLS))_ Hh)as K1.
set(s1:=set_var _ _ s)in*.
assert(N1:(forall r t,evaluate(Dec(strlit "cap")One(YlLP 232) (Seq(If YlLV YlLR panLang.Skip)YlLS),s1)=(r,t) ->doomed r t/\r<>None) ->False).
{ intro H;destruct(evaluate(Dec(strlit "sp")One(YlLP 16) (Dec(strlit "cap")One(YlLP 232) (Seq(If YlLV YlLR panLang.Skip)YlLS)),s))as[r t]eqn:E;destruct(K1 H _ _ eq_refl)as(D&N);exact(Not r t eq_refl D N). }
clearbody s1;clear K1 Not Hh M s.
refine(YuY s1 _ _ _(YlL9 s1 _ _ _ _(YlLY+(38+96*(32768/8+7))+1500)_)_);[|vm_compute;discriminate].
intros v V.
assert(P2:Ya(set_var(strlit "cap")v s1) (strlit "sp")h)by(apply keep;[discriminate|exact P1]).
assert(M2:mapped(set_var(strlit "cap")v s1))by exact M1.
assert(N2:grown h(evaluate(If YlLV YlLR panLang.Skip,set_var(strlit "cap")v s1)) ->False)by(intro G;exact(N1(YlLt s1 _ One _ _ v V(YlLu _ _ h Hi G)))).
set(s2:=set_var _ _ s1)in*;clearbody s2;clear V N1 P1 M1 s1.
refine(YuY s2 _ _ _(flat_seq s2 _ _(YlLY+(38+96*(32768/8+7))+1200)200(YuY s2 _ _ _(flat_if s2 _ _ _(YlLY+(38+96*(32768/8+7))+1100)_ _)_) (fun u Eu=>YlLD u _ _(YQ _ _ _ _ Eu M2)_))_);
[| |vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
2:{ intros w _ _;refine(YuY _ _ _ _(YlL5 _)_);vm_compute;discriminate. }
intros w W Nz;assert(N3:grown h(evaluate(YlLR,s2)) ->False)by(intro G;exact(N2(YlLg h s2 _ _ _ w W Nz G)));clear N2 W Nz w.
rewrite grow_shape in*.
refine(YuY s2 _ _ _(flat_seq s2 _ _ 100(YlLY+(38+96*(32768/8+7))+900) (YlLD s2 _ _ M2 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;assert(u=s2)as Q0.
{ destruct Ykn1 as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2;[destruct(YlLX _ _ _ _ E2)|exact(skip_none _ _ E2)]. }
rewrite Q0 in*;clear Q0 u.
pose proof(fun G=>N3(YlLe h s2 s2 _ _ Eu G))as N4;clear Eu N3.
refine(YuY s2 _ _ _(YlL9 s2 _ _ _ _(YlLY+(38+96*(32768/8+7))+800)_)_);[|vm_compute;discriminate].
intros v2 V2.
pose proof(fun G=>N4(YlLf h s2(strlit "ncap")One _ _ v2 ltac:(discriminate)V2 G))as N5;clear V2 N4.
assert(P3:Ya(set_var(strlit "ncap")v2 s2) (strlit "sp")h)by(apply keep;[discriminate|exact P2]).
assert(M3:mapped(set_var(strlit "ncap")v2 s2))by exact M2.
set(s3:=set_var _ _ s2)in*;clearbody s3;clear P2 M2 s2.
refine(YuY s3 _ _ _(flat_seq s3 _ _ 100(YlLY+(38+96*(32768/8+7))+600) (YlLD s3 _ _ M3 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YQ _ _ _ _ Eu M3)as M4.
pose proof(fun G=>N5(YlLe h s3 u _ _ Eu G))as N6;clear N5.
assert(P4:Ya u(strlit "sp")h).
{ destruct YlLW as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2.
- destruct(YlLC _ _ _ _ E2)as(v3&_& ->);apply keep;[discriminate|exact P3].
- rewrite(skip_none _ _ E2);exact P3. }
clear Eu P3 M3 s3.
refine(YuY u _ _ _(flat_bind u _ _ _ _ _ YlLY((38+96*(32768/8+7))+500) (fun body ls rt En=>YlLZ u _ body ls rt M4 En)_)_);[|vm_compute;discriminate].
intros body ls rt v3 z Ent Run.
pose proof(fun G=>N6(YlLh h u z(strlit "ns")One _ _ _ body ls rt v3 ltac:(discriminate)Ent Run G))as N7;clear N6 Ent.
assert(P5:Ya(set_var(strlit "ns")v3(set_locals(locals u)z)) (strlit "sp")h)by(apply keep;[discriminate|exact P4]).
assert(M5:mapped(set_var(strlit "ns")v3(set_locals(locals u)z)))by exact(YQ _ _ _ _ Run M4).
set(s6:=set_var _ _ _)in*;clearbody s6;clear Run P4 M4 z u.
exfalso;apply N7;pose proof(YlLj h s6 M5 P5 Hi)as G.
destruct(evaluate(YlLQ,s6))as[[o|]u]eqn:Eu.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eu;exact G.
- exact(YlLe h s6 u _ _ Eu(YlLr h u(proj1 G) (proj2 G))).
Qed.
 
Theorem YlLw {F} (s:state 64 F):mapped s ->(forall r t,evaluate(pushb,s)=(r,t) ->doomed r t ->r<>None ->False) ->work s pushb push_fee.
Proof.
intros M Not;destruct(eval s(YlLP 16))as[v|]eqn:V.
- destruct(cell_word _ _ _ V)as(h& ->);destruct(N.le_gt_cases(w2n h)1024)as[L|L];[exact(YlLa s h M V L)|exact(YlLv s h M V L Not)].
- exfalso;destruct(evaluate(pushb,s))as[r t]eqn:E;pose proof E as E0;rewrite push_shape,evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite V in E0;injection E0 as<- <-.
exact(Not _ _ eq_refl Logic.I ltac:(discriminate)).
Qed.
End Qdaw.
Module Qdax.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
Import Qdap Qdaq QbSg QaVK QfD QaVJ QuP QGA Qawg QiN Qcp QmF Qcj Qas Qan Qdar QbB Qdas Qdat QoQ Ql2 Qdau Qdaw QJ Qbk QaJ Qn2.
Import QpX.
Local Opaque push_fee.
 
Fixpoint callees(p:prog 64):list mlstring:=match p with|Seq a b|If _ a b=>List.app(callees a) (callees b)
|Dec _ _ _ b|While _ b=>callees b|DecCall _ _ f _ b=>f::callees b|panLang.Call kind f _=>f::match kind with Some(_,Some(_,(_,h)))=>callees h|_=>[]end|_=>[]end.
Definition isin(f:mlstring)l:=List.existsb(YgP f)l.
Definition body_of f:prog 64:=match FLOOKUP Yh f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Fixpoint close fuel(seen todo:list mlstring):=match fuel with O=>seen|S n=>match todo with[]=>seen|f::r=>if isin f seen then close n seen r else close n(f::seen) (List.app(callees(body_of f))r)end end.
Definition YlLx:=strlit "stack_push".
Definition YlLy:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_create";"op_create2"].
Definition below:list mlstring:=Eval vm_compute in close 20000[] (List.filter(fun f=>negb(isin f YlLy)) (callees dispatcher)).
Definition pushers:list mlstring:=Eval vm_compute in List.filter(fun f=>isin YlLx(close 20000[] [f]))below.
Definition touches(p:prog 64):bool:=List.existsb(fun f=>isin f pushers) (callees p).
 
Definition marked(p:prog 64):bool:=match p with Dec x _ _ _=>andb(YgP x(strlit "sp")) (isin(strlit "scratch_alloc") (callees p))|_=>false end.
Definition hot p:=orb(touches p) (marked p).
Fixpoint calm(p:prog 64):bool:=match p with|Seq a b=>andb(calm a) (calm b)
|panLang.Skip|panLang.Return _=>true|panLang.Call(Some(None,None))f _=>YgP f(strlit "pc_add")
|_=>false end.
Fixpoint exits(p:prog 64):bool:=match p with panLang.Return _=>true|Seq a b=>orb(exits a) (exits b)|_=>false end.
 
Fixpoint strong(p:prog 64):bool:=match p with|Seq a b=>andb(orb(negb(touches a)) (orb(strong a) (exits b))) (orb(negb(touches b)) (strong b))
|If _ a b=>andb(orb(negb(touches a)) (strong a)) (orb(negb(touches b)) (strong b))
|Dec _ _ _ b=>orb(negb(touches b)) (strong b)
|DecCall _ _ f _ b=>andb(orb(negb(isin f pushers)) (exits b)) (orb(negb(touches b)) (strong b))
|panLang.Call kind f _=>match kind with None=>true|_=>negb(isin f pushers)end|_=>true end.
 
Definition test(o:option(word 64)) (g:exp 64):option bool:=match o,g with|Some v,Cmp c(Var Local x) (panLang.Const w)=>if YgP x(strlit "op")then Some(asm.word_cmp c v w)else None|_,_=>None end.
Definition sub(q:prog 64) (ok:bool):bool:=andb(negb(marked q))ok.
Fixpoint fits(o:option(word 64)) (p:prog 64):bool:=match p with|Seq a b=>andb(andb(sub a(fits o a)) (sub b(fits(if QaO.framed(strlit "op")a then o else None)b))) (orb(negb(touches a)) (orb(strong a) (calm b)))
|If g a b=>match test o g with Some true=>sub a(fits o a)|Some false=>sub b(fits o b)|None=>andb(sub a(fits o a)) (sub b(fits o b))end|Dec _ _ _ b=>sub b(fits None b)
|While _ b=>andb(sub b(fits None b)) (negb(touches b))
|DecCall _ _ f _ b=>andb(isin f below) (andb(sub b(fits None b)) (orb(negb(isin f pushers)) (calm b)))
|panLang.Call kind f _=>andb(isin f below)match kind with|None|Some(None,None)=>true|Some(_,None)=>negb(isin f pushers)
|Some(_,Some(_,(_,h)))=>andb(negb(isin f pushers)) (andb(sub h(fits None h)) (negb(touches h)))end|_=>true end.
Definition row_ok(a:mlstring*(list(decname*shape)*(prog 64*shape))):bool:=orb(negb(isin(fst a)below)) (andb(fits None(fst(snd(snd a)))) (orb(negb(hot(fst(snd(snd a))))) (isin(fst a)pushers))).
Example rows_ok:List.forallb row_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlLz:=[240;241;242;244;245;250].
Example dispatch_ok:List.forallb(fun n=>orb(List.existsb(N.eqb n)YlLz) (fits(Some(n2w n))dispatcher)) (List.map N.of_nat(List.seq 0 256))=true.
Proof. vm_compute;reflexivity. Qed.
Example push_marked:hot(Yi guestFn_stack_push)=true. Proof. vm_compute;reflexivity. Qed.
End Qdax.
Module Qday.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QdYK.
Import Qwx Qa0F QyA Qv8 QcB QbM QoP Qw9 QdIs QdIt.
Import IRBackCapDecoderItems QPk QAQ Qa1K Qac Qoe QIp QdIv.
Import QdYL QdYM QdUE QdUG.
Import Qah Qak Qad QaP QdYN Qzl QpC QbSd QbSc QzY QWH.
Import alist finite_map.
Import Qdao QwV QzD Qva QcJ Qcd Qae QaC Qam Qcz QaKO Qbb Q4g QfH QeA.
Import QZ Qad QbHt QCF Q4g QaZ Qbb QaKO QzY QdYN Qdao QdYO Q6J Qan Qcd Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
Import Qdap Qdaq QbSg QaVK QfD QaVJ QuP QGA Qawg QiN Qcp QmF Qcj Qas Qan Qdar QbB Qdas Qdat QoQ Ql2 Qdau Qdaw QJ Qbk QaJ Qn2 Qdax.
Import QpX.
Local Opaque push_fee YlLx below pushers YlLy YlLz marked dispatcher.
 
Lemma YlM0 a b(p:prog 64):callees p=List.app(callees a) (callees b) ->touches p=orb(touches a) (touches b).
Proof. intro E;unfold touches;rewrite E;apply List.existsb_app. Qed.
Lemma cool q ok:sub q ok=true ->ok=true/\(hot q=true ->touches q=true).
Proof. unfold sub,hot;intro H;apply andb_true_iff in H as(A&B);split;[exact B|intro T;apply orb_true_iff in T as[T|T];[exact T|rewrite T in A;discriminate A]]. Qed.
Section Tail.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma YlM1:exists a e c,Yi guestFn_pc_add=Seq(panLang.Store a e) (panLang.Return(panLang.Const c)).
Proof. do 3 eexists;vm_compute;reflexivity. Qed.
Lemma YlM2:FLOOKUP Yh(strlit "pc_add")=Some([(strlit "n",One)],(Yi guestFn_pc_add,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlM3 s r t:deep s ->evaluate(Yi guestFn_pc_add,s)=(r,t) ->r=Some Error \/exists v,r=Some(panSem.Return v) /\deep t.
Proof.
intros(ev&h&Ge&C&L)E;assert(R:r=Some Error \/exists v,r=Some(panSem.Return v)).
{ destruct YlM1 as(a&e&c&Q);rewrite Q in E;clear Q.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(YlLq s a e)as[(m&Em&_)|Em].
- rewrite Em in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;[right;eexists;reflexivity|left;reflexivity].
- destruct(evaluate(panLang.Store a e,s))as[r1 t1];cbn[fst]in Em;subst r1;injection E as<- _;left;reflexivity. }
destruct R as[R|(v& ->)];[left;exact R|right;exists v;split;[reflexivity|]].
destruct(Qx3.YaT0 s t ev v 16 ltac:(reflexivity)ltac:(discriminate)Ge E)as(K&G).
exists ev,h;rewrite G,K;auto.
Qed.
Lemma YlM4 s f(vs:list(panSem.v 64)) (body:prog 64)ls rt:mapped s ->panSem.lookup_code(panSem.code s)f vs=Some(body,(ls,rt)) ->exists ps,FLOOKUP Yh f=Some(ps,(body,rt)).
Proof.
intros M L;rewrite(proj1 M)in L;unfold panSem.lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[b sh]]|];[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- _<-;eexists;reflexivity.
Qed.
 
Lemma YlM5 s kind f args body ls rt r t:kind=None \/kind=Some(None,None) ->entry_call s f args body ls rt ->
(forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->doomed r t) ->evaluate(panLang.Call kind f args,s)=(r,t) ->doomed r t/\(kind=None ->r<>None).
Proof.
intros Kd(vs&A&L&T)H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate in E;destruct(evaluate(body,_))as[r1 t1];specialize(H _ _ eq_refl).
destruct r1 as[[]|];cbn[doomed]in H;try contradiction H;try(injection E as<- <-;split;[exact Logic.I|discriminate]).
destruct(negb _)in E;[injection E as<- <-;split;[exact Logic.I|discriminate]|].
destruct Kd as[-> | ->];injection E as<- <-;(split;[exact(YlLc t1 _ eq_refl eq_refl H)|discriminate]).
Qed.
Lemma YlM6 p:forall s r t,calm p=true ->mapped s ->deep s ->evaluate(p,s)=(r,t) ->doomed r t/\(exits p=true ->r<>None).
Proof.
induction p;intros st r t C M D E;try discriminate C.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[exact D|discriminate].
- cbn[calm]in C;apply andb_true_iff in C as(A&B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[r1 u]eqn:E1;destruct(IHp1 _ _ _ A M D E1)as(D1&N1).
destruct r1 as[o|];[injection E as<- <-;split;[exact D1|discriminate]|].
destruct(IHp2 _ _ _ B(YQ _ _ _ _ E1 M)D1 E)as(D2&N2);split;[exact D2|].
cbn[exits];intro X;apply orb_true_iff in X as[X|X];[destruct(N1 X eq_refl)|exact(N2 X)].
- cbn[calm]in C;destruct o as[[[?|] [?|]]|];try discriminate C;split;[|discriminate].
assert(Q:m=strlit "pc_add")by exact(Yke2 _ _ C);subst m;clear C.
destruct(classic(exists body ls rt,entry_call st(strlit "pc_add")l body ls rt))as[(body&ls&rt&En)|No].
+refine(proj1(YlM5 st(Some(None,None))_ _ body ls rt r t(or_intror eq_refl)En _ E)).
intros r1 t1 E1;destruct En as(vs&A&L&T);destruct(YlM4 _ _ _ _ _ _ M L)as(ps&K);rewrite YlM2 in K.
pose proof(f_equal(fun o=>match o with Some(_,(b,_))=>b|None=>body end)K:Yi guestFn_pc_add=body)as B;rewrite<-B in E1.
destruct(YlM3 _ _ _(YlLc st(set_locals ls(dec_clock st))eq_refl eq_refl D)E1)as[->|(v& -> &Dt)];[exact Logic.I|exact Dt].
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Logic.I].
destruct(panSem.lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact Logic.I].
destruct(clock st=?0)eqn:T;[injection E as<- <-;exact Logic.I|].
exfalso;apply No;exists body,ls,rt,vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact T]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)in E|];injection E as<- <-;split;try discriminate;try exact Logic.I;exact(YlLc st _ eq_refl eq_refl D).
Qed.
Definition Ends q u:=forall r t,evaluate(q,u)=(r,t) ->doomed r t/\(strong q=true ->r<>None).
Definition Kept o p s:=(forall v,o=Some v ->FLOOKUP(locals s)(strlit "op")=Some(ValWord v)) /\fits o p=true.
Lemma YlM7 p s:fits None p=true ->Kept None p s.
Proof. intro H;split;[intros v Q;discriminate Q|exact H]. Qed.
Lemma YlM8 o g s c:(forall v,o=Some v ->FLOOKUP(locals s)(strlit "op")=Some(ValWord v)) ->test o g=Some c ->eval s g=Some(ValWord(if c then n2w 1 else n2w 0)).
Proof.
intros K T;destruct o as[v|];[|discriminate T];specialize(K v eq_refl).
destruct g as[| | | | | | | | | | | |c0 g1 g2| | |];try discriminate T;destruct g1 as[|[]x| | | | | | | | | | | | | |];try discriminate T;destruct g2;try discriminate T;cbn[test]in T.
destruct(YgP x(strlit "op"))eqn:Q;[|discriminate T];injection T as<-;rewrite(Yke2 _ _ Q).
cbn[eval lookup_kvar];rewrite K;reflexivity.
Qed.
Lemma YlM9 s f args body ls rt:mapped s ->entry_call s f args body ls rt ->isin f below=true ->fits None body=true/\(hot body=true ->isin f pushers=true).
Proof.
intros M(vs&_&L&_)B;destruct(YlM4 _ _ _ _ _ _ M L)as(ps&K).
pose proof(proj1(List.forallb_forall _ _)rows_ok _(QoZ.guest_table_in _ _ K))as R;unfold row_ok in R;cbn[fst snd]in R;rewrite B in R;cbn[negb orb]in R.
apply andb_true_iff in R as(A&H);split;[exact A|intro T;rewrite T in H;exact H].
Qed.
Lemma YlMA r t s key:doomed r t ->doomed r(set_locals(res_var(locals t) (key,FLOOKUP(locals s)key))t).
Proof. exact(YlLd r t _ eq_refl eq_refl). Qed.
Ltac not_hot T Q:=exfalso;let W:=fresh in pose proof(proj2(cool _ _ Q)T)as W;congruence.
Theorem back o p s q u:mapped s ->Kept o p s ->child_run p s q u ->exists o',Kept o' q u/\(hot q=true ->Ends q u ->touches p=true/\Ends p s).
Proof.
intros M(Ko&Fp)Run;destruct Run as[x sh e p s val V Sh|p q s|p q s u E|g p q s w G|kind f args s body ls rt En|key sh f args q s body ls rt En|g p s w G Nz Tk|g p s w r u G Nz Tk E R|dst tag key h f args s body ls rt exn u sh En E Fl Shp Va|key sh f args q s body ls rt val u En E S1 S2];cbn[fits]in Fp.
- destruct(cool _ _ Fp)as(Fb&Hb);exists None;split;[exact(YlM7 _ _ Fb)|intros T H;pose proof(Hb T)as Tb;split;[exact Tb|]].
intros r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(bool_decide _)in E;[|injection E as<- <-;split;[exact Logic.I|discriminate]].
change(set_locals(locals s|+ (x,val))s)with(set_var x val s)in E;destruct(evaluate(p,set_var x val s))as[r1 t1]eqn:Q;injection E as<- <-;destruct(H _ _ Q)as(D&N).
split;[exact(YlMA r1 t1 s x D)|cbn[strong];rewrite Tb;exact N].
- apply andb_true_iff in Fp as(Fp&Tail);apply andb_true_iff in Fp as(Fa&_);destruct(cool _ _ Fa)as(Fa' &Ha).
exists o;split;[exact(conj Ko Fa')|intros T H;pose proof(Ha T)as Ta;split;[rewrite(YlM0 p q(Seq p q)eq_refl),Ta;reflexivity|]].
rewrite Ta in Tail;cbn[negb orb]in Tail.
intros r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p,s))as[r1 u]eqn:Q;destruct(H _ _ Q)as(D&N).
destruct r1 as[z|];[injection E as<- <-;split;[exact D|discriminate]|].
destruct(strong p)eqn:Sp;[destruct(N eq_refl eq_refl)|cbn[orb]in Tail].
destruct(YlM6 q u r t Tail(YQ _ _ _ _ Q M)D E)as(D2&N2);split;[exact D2|].
cbn[strong];rewrite Ta,Sp;cbn[negb orb];intro X;apply andb_true_iff in X as(X&_);exact(N2 X).
- apply andb_true_iff in Fp as(Fp&_);apply andb_true_iff in Fp as(_&Fb);destruct(cool _ _ Fb)as(Fb' &Hb).
exists(if QaO.framed(strlit "op")p then o else None);split;[split;[|exact Fb']|].
{ intros v Q;destruct(QaO.framed(strlit "op")p)eqn:Fr;[|discriminate Q].
rewrite(QaO.Ybi(strlit "op")p Fr s u None E Logic.I);exact(Ko v Q). }
intros T H;pose proof(Hb T)as Tb;split;[rewrite(YlM0 p q(Seq p q)eq_refl),Tb;apply orb_true_r|].
intros r t E2;rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite fix_clock_evaluate,E in E2;destruct(H _ _ E2)as(D&N).
split;[exact D|cbn[strong];rewrite Tb;cbn[negb orb];intro X;apply andb_true_iff in X as(_&X);exact(N X)].
- assert(Ch:sub(if negb(bool_decide(w=n2w 0))then p else q) (fits o(if negb(bool_decide(w=n2w 0))then p else q))=true).
{ destruct(test o g)as[c|]eqn:Te.
- rewrite(YlM8 o g s c Ko Te)in G;injection G as<-;destruct c;exact Fp.
- apply andb_true_iff in Fp as(A&B);destruct(negb _);assumption. }
destruct(cool _ _ Ch)as(Fc&Hc);exists o;split;[exact(conj Ko Fc)|intros T H;pose proof(Hc T)as Tc].
split;[rewrite(YlM0 p q(If g p q)eq_refl);destruct(negb _);rewrite Tc;[reflexivity|apply orb_true_r]|].
intros r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E.
destruct(negb _);destruct(H _ _ E)as(D&N);(split;[exact D|cbn[strong];rewrite Tc;cbn[negb orb];intro X;apply andb_true_iff in X as(X1&X2);apply N;assumption]).
- apply andb_true_iff in Fp as(Bf&Kd);destruct(YlM9 _ _ _ _ _ _ M En Bf)as(Fb&Hb).
exists None;split;[exact(YlM7 _ _ Fb)|intros T H;pose proof(Hb T)as Pf].
assert(Kk:kind=None \/kind=Some(None,None)).
{ destruct kind as[[[d|] [[tag[k h]]|]]|];auto;rewrite Pf in Kd;discriminate Kd. }
split;[unfold touches;cbn[callees List.existsb];rewrite Pf;reflexivity|].
intros r t E;destruct(YlM5 s kind f args body ls rt r t Kk En(fun r t Q=>proj1(H r t Q))E)as(D&N);split;[exact D|].
destruct Kk as[-> | ->];cbn[strong];[intros _;exact(N eq_refl)|rewrite Pf;discriminate].
- apply andb_true_iff in Fp as(Bf&Fp);apply andb_true_iff in Fp as(_&Tail);destruct(YlM9 _ _ _ _ _ _ M En Bf)as(Fb&Hb).
exists None;split;[exact(YlM7 _ _ Fb)|intros T H;pose proof(Hb T)as Pf;rewrite Pf in Tail;cbn[negb orb]in Tail].
split;[unfold touches;cbn[callees List.existsb];rewrite Pf;reflexivity|].
intros r t E;destruct En as(vs&A&L&Tk);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate in E;destruct(evaluate(body,_))as[r1 t1]eqn:Eb;destruct(H _ _ Eb)as(D&_).
destruct r1 as[[]|];cbn[doomed]in D;try contradiction D;try(injection E as<- <-;split;[exact Logic.I|discriminate]).
destruct(andb _ _)in E;[|injection E as<- <-;split;[exact Logic.I|discriminate]].
match type of E with context[evaluate(q,?z)]=>destruct(evaluate(q,z))as[r2 t2]eqn:Eq;destruct(YlM6 q z r2 t2 Tail(YQ _ _ _ _ Eb(M:mapped(set_locals ls(dec_clock s)))) (YlLc t1 z eq_refl eq_refl D)Eq)as(D2&N2)end.
injection E as<- <-;split;[exact(YlMA r2 t2 s key D2)|cbn[strong];rewrite Pf;cbn[negb orb];intro X;apply andb_true_iff in X as(X&_);exact(N2 X)].
- apply andb_true_iff in Fp as(Fb&Nt);destruct(cool _ _ Fb)as(Fb' &Hb);exists None;split;[exact(YlM7 _ _ Fb')|intro T;exfalso;rewrite(Hb T)in Nt;discriminate Nt].
- exists None;split;[exact(YlM7(While g p)u Fp)|intro T;exfalso;apply andb_true_iff in Fp as(_&Nt);unfold hot in T;change(touches(While g p))with(touches p)in T;destruct(touches p);[discriminate Nt|];vm_compute in T;discriminate T].
- apply andb_true_iff in Fp as(_&Kd);destruct dst;apply andb_true_iff in Kd as(_&Kd);apply andb_true_iff in Kd as(Fh&Nt);destruct(cool _ _ Fh)as(Fh' &Hh);exists None;(split;[exact(YlM7 _ _ Fh')|intro T;exfalso;rewrite(Hh T)in Nt;discriminate Nt]).
- apply andb_true_iff in Fp as(_&Fp);apply andb_true_iff in Fp as(Fq&_);destruct(cool _ _ Fq)as(Fq' &Hq);exists None;split;[exact(YlM7 _ _ Fq')|intros T H;pose proof(Hq T)as Tq].
split;[unfold touches in*;cbn[callees List.existsb];rewrite Tq;apply orb_true_r|].
intros r t E2;destruct En as(vs&A&L&Tk);rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite A,L in E2;destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,E in E2;rewrite(bool_decide_eq_true_2(shape_of val=sh)S1),(bool_decide_eq_true_2(shape_of val=rt)S2)in E2;cbn[andb]in E2.
destruct(evaluate(q,_))as[r2 t2]eqn:Eq;destruct(H _ _ Eq)as(D2&N2);injection E2 as<- <-;split;[exact(YlMA r2 t2 s key D2)|cbn[strong];rewrite Tq;cbn[negb orb];intro X;apply andb_true_iff in X as(_&X);exact(N2 X)].
Qed.
Theorem YlMB root start o:mapped start ->Kept o root start ->forall q u,reached root start q u ->mapped u/\exists o',Kept o' q u/\(hot q=true ->Ends q u ->Ends root start).
Proof.
intros M K q u R;induction R as[|p s q u R IH C].
- split;[exact M|exists o;split;[exact K|auto]].
- destruct IH as(Ms&o1&K1&H1);split;[exact(Qab.path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ R C))|].
destruct(back o1 p s q u Ms K1 C)as(o2&K2&H2);exists o2;split;[exact K2|intros T E;destruct(H2 T E)as(Tp&Ep)].
apply H1;[unfold hot;rewrite Tp;reflexivity|exact Ep].
Qed.
 
Theorem YlMC(start:state 64 F) (b:word 8)r z:mapped start ->Ya start(strlit "op") (w2w b) ->~List.In(w2n b)YlLz ->evaluate(dispatcher,start)=(r,z) ->~doomed r z ->YbU dispatcher start(YlLx,push_fee).
Proof.
intros M Op Out E Not ps p sh D s r1 t1 k R Ms E1 Nt W;cbn[fst snd]in*.
assert(Kn:FLOOKUP Yh YlLx=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_stack_push,One)))by(vm_compute;reflexivity).
rewrite D in Kn;pose proof(f_equal(fun o=>match o with Some(_,(b0,_))=>b0|None=>p end)Kn:p=Yi guestFn_stack_push)as ->;clear Kn D.
assert(Fits:fits(Some(w2w b))dispatcher=true).
{ pose proof(proj1(List.forallb_forall _ _)dispatch_ok(w2n b))as Q;cbv beta in Q.
assert(In:List.In(w2n b) (List.map N.of_nat(List.seq 0 256))).
{ apply List.in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|apply List.in_seq;pose proof(w2n_lt b)as L;change(dimword 8)with 256 in L;lia]. }
specialize(Q In);apply orb_true_iff in Q as[Q|Q];[exfalso;apply Out;apply List.existsb_exists in Q as(x&I&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact I|exact Q]. }
assert(Kr:Kept(Some(w2w b))dispatcher start)by(split;[intros v Q;injection Q as<-;exact Op|exact Fits]).
destruct(YlMB dispatcher start _ M Kr _ _ R)as(_&o&_&H).
refine(YlLw s Ms _ r1 t1 k E1 Nt W).
intros r2 t2 E2 D2 N2;apply Not;refine(proj1(H push_marked _ r z E)).
intros r3 t3 E3;rewrite E2 in E3;injection E3 as<- <-;split;[exact D2|intros _;exact N2].
Qed.
End Tail.
End Qday.
Module Qdaz.
Import Base Classical.
Import list.
Import alist.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbb Qy2 Qaw QZ Qay Qap QaC Qdr Qak QaG QaL QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN QeP Qmf Qvo QcJ Qde Qac QbZ Qxp Qa0 QnJ Qje Qaa QbJ Qbc QzX Qnk QaE Qpn QcS QmB Qbk QCS Qil Qm9 QcW QaJ Qgd Qa1 QfN Quh QbR Qat QN QT QU QQ QbM QcB.
Import FrameIterationWork QJ Qx8 QtN QbH.
Import Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QEQ QpX QcL QAG Qq4 Qek Qel Qke.
Open Scope N_scope.
Import QdK0 QJN QxQ QdK1 QdKH Qxp QCW QQ QpJ Qfg QeO QFS Qn2 Qlq QjJ.
Import QaJ Qvo FrameIterationWork QcW Qac.
Open Scope N_scope.
Import QtG.
Local Opaque evaluate source_work Yh YsM sharp_rows YgN walk Yc7 YkkY known.
Import QUF.
Import Qdaw Qdax Qday.
Local Opaque deep YlLx Qdau.push_fee Qdau.short_read.
 
 
Definition read_row:Ydi:=(strlit "buffer_read",([top;top;top;(0,32);top],Qdau.short_read)).
Lemma YlMD:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",panLang.One);(strlit "buf_len",panLang.One);(strlit "start",panLang.One);(strlit "size",panLang.One);(strlit "out",panLang.One)],(Yi guestFn_buffer_read,panLang.One)).
Proof. vm_compute;reflexivity. Qed.
 
Definition YlME:row:=(strlit "buffer_read",([top;top;top;(0,32);top],(Qdau.short_read,top))).
Definition YlMF P f args:=known(Yc7 P) (YlME::sharp_rows)f args.
Lemma YlMG {F} (s:state 64 F)vs ps body sh:FLOOKUP Yh(strlit "buffer_read")=Some(ps,(body,sh)) ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged[top;top;top;(0,32);top]vs ->body=Yi guestFn_buffer_read/\exists sz,Ya s(strlit "size")sz/\w2n sz<=32.
Proof.
intros D Loc Sh Rg;rewrite YlMD in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yi guestFn_buffer_read=body)as E2.
rewrite<-E1 in Loc,Sh;split;[exact(eq_sym E2)|clear D E1 E2].
pose proof(List.Forall2_length Rg)as Ln.
destruct vs as[|v0[|v1[|v2[|v3[|v4[|v5 vs]]]]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? _ R2];inversion_clear R2 as[|? ? ? ? _ R3];inversion_clear R3 as[|? ? ? ? R4 _].
assert(W:exists sz,v3=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 3 l panLang.One)Sh)as Q;cbn in Q;destruct v3 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);exists sz;split;[|destruct R4 as(_&R4);exact R4].
unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Local Transparent known.
Lemma YlMH {F} root(start:state 64 F)P:List.Forall(YbU root start)P ->forall f args out,YlMF P f args=Some out ->YA1 root start f args out.
Proof.
intros G f args out Q;unfold YlMF,known in Q;cbn[row_of YlME]in Q.
destruct(andb _ _)eqn:Hit.
- injection Q as<-;apply andb_true_iff in Hit as(Nm&Ft);pose proof(Yke2 _ _ Nm)as ->.
intros ps body sh D s vs At M Loc Sh Rg r t k E Nt W.
destruct(YlMG s vs ps body sh D Loc Sh(fits_sound _ _ _ Ft Rg))as(-> &sz&Sz&Le).
split;[exact(Qdau.YlLO s sz M Sz Le r t k E Nt W)|intros v _;apply top_all].
- exact(Ylv root start P G f args out Q).
Qed.
Local Opaque known.
Lemma YlMI {F} root(start:state 64 F)q e a:reached root start q e ->YbU root start a ->YbU q e a.
Proof. intros R G ps p sh D s r t k At;exact(G ps p sh D s r t k(Yn _ _ _ _ _ _ R At)). Qed.
Lemma YlMJ {F} C root(start:state 64 F)q e a:reached root start q e ->YdS C root start a ->YdS C q e a.
Proof. intros R G ps p sh D s vs At;exact(G ps p sh D s vs(Yn _ _ _ _ _ _ R At)). Qed.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YlMK(s:state 64 F)pc(b:word 8):=YaZ(Ybk(Ya0 s)pc) (w2w b).
Lemma YlML(s t u z:state 64 F):Yl t=Yl u ->u=set_locals(locals s)z ->deep z ->deep t.
Proof.
intros Same U D;refine(YlLc z t _ _ D).
- change(memory(Yl t)=memory z);rewrite Same,U;reflexivity.
- change(globals(Yl t)=globals z);rewrite Same,U;reflexivity.
Qed.
 
Theorem YlMM(s t:state 64 F)k pc b:mapped s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->~YbP s t k ->~deep t ->eval s(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) ->~List.In(w2n b)YlLz ->YbU dispatcher(YlMK s pc b) (YlLx,Qdau.push_fee).
Proof.
intros M Run W NC Nd Pc0 Byte0 Out.
destruct(YmY s t k(proj1 M)Run W)as[Clean|(pc' &u&b' &j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
assert(pc'=pc)as ->by congruence;rewrite Byte0 in Byte.
set(at_call:=Ybk(Ya0 s)pc)in*.
destruct(Yha at_call u _ j' (proj1 M)Byte0(ltac:(first[exact Go]))J')as(z&j&J&Ends).
unfold YlMK;fold at_call.
set(e:=YaZ at_call(w2w b))in*.
assert(Op:Ya e(strlit "op") (w2w b))by(unfold Ya,e,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
destruct Ends as[(rv&E&U&_)|(exn&h&E&_)];(refine(YlMC e b _ z(M:mapped e)Op Out E _);cbn[doomed];[]).
- intro D;exact(Nd(YlML _ _ _ _ Same U D)).
- intro D;exact D.
Qed.
Theorem YlMN R C P skip rs n:(forall b,List.In b YlLz ->listed skip b=true) ->Yk9 R C P skip rs=Some n ->forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->~deep t ->
(forall e,reached root start dispatcher e ->YbU dispatcher e(YlLx,Qdau.push_fee) ->List.Forall(YbU dispatcher e)P/\List.Forall(YdS C dispatcher e)R) ->has_heap t/\room t<=room s/\
(k+C*room t<=n+C*room s \/(exists b j,List.In(w2n b)skip/\~YbP s t k/\Yzk s t b j/\k<=139+j) \/YbP s t k).
Proof.
intros Skips Q s t k At M Heap Run W Nd Rows;unfold Yk9 in Q.
destruct(YgT _ s t None Y9T M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
destruct(List.forallb _ Ykdt)eqn:All;[|discriminate Q];cbv zeta in Q.
destruct(YFG _ _ _ rs)as[m|]eqn:Most;[|discriminate Q];assert(En:n=139+m)by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>0 end)Q));clear Q;subst n.
destruct(classic(YbP s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(YmY s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
pose proof(YlMM s t k pc b M Run W NC Nd Pc Byte)as Push;unfold YlMK in Push.
set(at_call:=Ybk(Ya0 s)pc)in*;set(entry:=YaZ at_call(w2w b))in*.
destruct(Yha at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\resumes r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YQ _ _ _ _ E(M:mapped entry)).
pose proof(YQT YI 3 _ _ Y7v(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YgT _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None Ykkd Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (Ykdu b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
destruct(YRa _ _ _ a Most Ia)as(x&X&L).
pose proof(YkU root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(YiN root start at_call u _(proj1 M)Call Byte Go)as There.
destruct(Rows entry There(Push(fun I=>Bool.eq_true_false_abs _(Skips _ I)Open)))as(G&Valid).
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(Yey y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaZ in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Yke3 a _ Ha). }
unfold YT2 in X.
destruct(walk_ok C _ YgN _ dispatcher entry(Ylv _ _ P G) (YmH _ _) (Ysc dispatcher entry C _ _ 200 Y8o(Ylv _ _ P G) (YmH _ _)R Valid)200%nat dispatcher _ x entry X(reached_root _ _) (M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J)as[Paid Hz].
specialize(Low(Hz Rs));unfold owed in Paid;rewrite Rs in Paid;change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ C Low);lia.
Qed.
End Round.
End Qdaz.
Module Qdb0.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Open Scope N_scope.
Import Qn2.
Import QdTO.
Local Opaque evaluate Yh source_work.
 
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma YlMO(Rv:panSem.v 64->Prop)s key sh f args q a b:mapped s ->has_heap s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->QcT.YbM(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Rv v) ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->(exists v,FLOOKUP(locals en)key=Some v/\Rv v) ->Yff C en q b) ->Yff C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros M H P Ok Vl Q r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YgT _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(Vl _ _ _ _ _ En Bd)])o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Rules.
 
Definition small32(l:renv) (e:exp 64):bool:=snd(flat(range l e))<?2^32.
Definition YlMP(l:renv) (e:exp 64):rng:=match e with|Op asm.Or[a;b;c;d]=>if andb(andb(small32 l a) (small32 l b)) (andb(small32 l c) (small32 l d))then(0,2^32-1)else range l e|_=>range l e end.
Lemma YlMQ(x y:word 64):w2n x<2^32 ->w2n y<2^32 ->w2n(word_or x y)<2^32.
Proof.
intros X Y;unfold word_or;rewrite w2n_n2w;eapply N.le_lt_trans;[apply N.Div0.mod_le|exact(lor_below _ _ 32 X Y)].
Qed.
Lemma YlMR {F} (s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(YlMP l e)v.
Proof.
intros K e v E;pose proof(range_sound s l K e v E)as Old;unfold YlMP.
destruct e as[| | | | | | | | |op es|op es| | | | |];try exact Old;destruct op;try exact Old.
destruct es as[|a[|b[|c[|d[|? ?]]]]];try exact Old.
destruct(andb _ _)eqn:Sm;[clear Old|exact Old].
apply andb_true_iff in Sm as(S1&S2);apply andb_true_iff in S1 as(Sa&Sb);apply andb_true_iff in S2 as(Sc&Sd).
unfold small32 in Sa,Sb,Sc,Sd;apply N.ltb_lt in Sa,Sb,Sc,Sd.
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
destruct(eval s c)as[z|]eqn:C;[|discriminate E];destruct(eval s d)as[w|]eqn:D;[|discriminate E].
apply(range_sound s l K)in A,B,C,D.
destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;destruct z as[[z]|?|? ?];try discriminate E;destruct w as[[w]|?|? ?];try discriminate E.
cbn in E;injection E as<-;unfold ranged in A,B,C,D;apply flat_inside in A,B,C,D.
unfold ranged,ValWord;apply inside_of;cbn[fst snd];split;[apply N.le_0_l|].
apply N.lt_succ_r;change(N.succ(2^32-1))with(2^32).
repeat(apply YlMQ;[lia|]);vm_compute;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(YDV T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
Definition bound f args x(l:renv):renv:=match T f(List.map(range l)args)with Some(_,ret)=>setr x ret l|None=>rdrop x l end.
Fixpoint trace fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YI p)) (trace fuel(setr x(YlMP l e)l)q)
|Seq a b=>plus(Some 1) (plus(flat_at l a) (trace fuel(behind a l)b))
|DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YI p)) (plus(call_part f args l)
(match args with[e]=>if andb(YgP f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C) (flat_at(rdrop x l)q)else trace fuel(bound f args x l)q|_=>trace fuel(bound f args x l)q end))else None|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YA1 root start f args out.
Hypothesis Xs:YG5 root start X.
Theorem trace_ok fuel:forall p l n(s:state 64 F),trace fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yff C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yff C s q m).
{ intros q m Qm Rq;destruct(YU9 T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YHn C s q m Ok M H B). }
destruct p;cbn[trace]in Q;try exact(Fl _ _ Q Re).
- apply YhD in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(YlMR s l K _ v V)).
- apply YhD in Q as(x0&y0& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YQ _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YhD in Q as(x0&y0& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yff C s(DecCall y sh f args ?q)_=>assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->QcT.YbM(set_locals ls(dec_clock s))body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;exact(proj1(YT9 root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];assert(Pl:trace fuel(bound f args y l)q=Some b ->Yff C s(DecCall y sh f args q) (YI(DecCall y sh f args q)+(a+b)));
[intro Qp;apply(YlMO C(fun v=>forall n0 ret,T f(List.map(range l)args)=Some(n0,ret) ->ranged ret v));[exact M|exact H|exact Cal|exact Fo| |];
[intros body ls rt v z En E n0 ret Tq;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];exact(proj2(YT9 root start T Ts _ _ n0 ret _ vs body ls rt s l _ z j Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E ltac:(discriminate)J)v eq_refl)
|intros en Step Me He Oth(v&Lk&Rg);refine(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He _);unfold bound;destruct(T f _)as[[n0 ret]|];[|exact(other_locals l y s en K Oth)];intros z c u A V;unfold setr in A;cbn[rassoc]in A;destruct(Yey z y)as[->|Dz];
[injection A as<-;rewrite Lk in V;injection V as<-;exact(Rg n0 ret eq_refl)|exact(other_locals l y s en K Oth z c u A V)]]|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with YgP ?f _=_=>destruct(Yey f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply at_grow;[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(YU9 T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YHn C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End Qdb0.
Module Qdb1.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QyP QdJo QnX QdJl Qa6h Qa6q QdWW QdTM QdaH QdW8 QdWB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdau Qdav Qdaz Qdb0.
Import list.
Import extra.
Import alist finite_map.
Import QU.
Local Opaque evaluate Yh guestAst source_work.
 
Local Abbreviation top:=(0,2^64-1).
Definition wide_args:list rng:=[top;top;top;(0,1024);top].
Definition min_state:state2:=List.fold_left(take trial_text) [Row 10 "min" [(32,32);top]] (Qa5U.YK4,[]).
Definition modexp_rows(T:rows_fun):rows_fun:=fun f args=>if andb(YgP f(strlit "buffer_read")) (fits args wide_args)then Some(wide_read,top)else if YgP f(strlit "min")then known(fst min_state) (snd min_state)f args else T f args.
Definition modexp_quote:=trace lean_rate(modexp_rows digits)no_loops 100[] (Yi guestFn_pre_modexp).
Definition modexp_short:N:=Eval vm_compute in match modexp_quote with Some n=>n|None=>0 end.
Print modexp_short.
Lemma modexp_checked:modexp_quote=Some modexp_short.
Proof. vm_cast_no_check(eq_refl(Some modexp_short)). Qed.
Lemma wide_size {F} (s:state 64 F)vs ps body sh:FLOOKUP Yh(strlit "buffer_read")=Some(ps,(body,sh)) ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged wide_args vs ->body=Yi guestFn_buffer_read/\exists sz,Ya s(strlit "size")sz/\w2n sz<=1024.
Proof.
intros D Loc Sh Rg;rewrite YlMD in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yi guestFn_buffer_read=body)as E2.
rewrite<-E1 in Loc,Sh;split;[exact(eq_sym E2)|clear D E1 E2].
pose proof(List.Forall2_length Rg)as Ln.
destruct vs as[|v0[|v1[|v2[|v3[|v4[|v5 vs]]]]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? _ R2];inversion_clear R2 as[|? ? ? ? _ R3];inversion_clear R3 as[|? ? ? ? R4 _].
assert(W:exists sz,v3=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 3 l panLang.One)Sh)as Q;cbn in Q;destruct v3 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);exists sz;split;[|destruct R4 as(_&R4);exact R4].
unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Local Opaque trace digits known fits.
Lemma modexp_rows_hold {F} root(start:state 64 F)T:holds root start T ->holds root start(modexp_rows T).
Proof.
intros Th f args out Q;unfold modexp_rows in Q.
destruct(andb _ _)eqn:Hit.
- injection Q as<-;apply andb_true_iff in Hit as(Nm&Ft);pose proof(Yke2 _ _ Nm)as ->.
intros ps body sh D s vs At M Loc Sh Rg r t k E Nt W.
destruct(wide_size s vs ps body sh D Loc Sh(fits_sound _ _ _ Ft Rg))as(-> &sz&Sz&Le).
split;[exact(YlLb s sz M Sz Le r t k E Nt W)|intros v _;apply top_all].
- clear Hit;destruct(YgP f(strlit "min"));[|exact(Th f args out Q)].
refine(fine_rows root start(known(fst min_state) (snd min_state))_ f args out Q).
assert(G:good F min_state).
{ unfold min_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarS F)|constructor]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)Yht.
Theorem modexp_short_holds:YdS lean_rate root start(strlit "pre_modexp",([],modexp_short)).
Proof.
refine(row_from root start _ _ _ decl_modexp _);intros s Re M H.
exact(trace_ok lean_rate(modexp_rows digits)no_loops root start(modexp_rows_hold root start digits(digits_hold root start Given)) (no_loops_hold root start)100%nat _[]_ s modexp_checked Re M H(knows_none F s)).
Qed.
End Prices.
End Qdb1.
Module Qdb2.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QyP QdJo QnX QdJl Qa6h Qa6q QdWW QdTM QdaH QdW8 QdWB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdb0.
Import list.
Import extra.
Import alist finite_map.
Import QU.
Local Opaque evaluate Yh guestAst source_work.
 
Definition blake_quote:=trace lean_rate base_rows no_loops 100[] (Yi guestFn_pre_blake2f).
Definition blake_short:N:=Eval vm_compute in match blake_quote with Some n=>n|None=>0 end.
Print blake_short.
Lemma blake_checked:blake_quote=Some blake_short.
Proof. vm_cast_no_check(eq_refl(Some blake_short)). Qed.
Lemma decl_blake:FLOOKUP Yh(strlit "pre_blake2f")=Some([],(Yi guestFn_pre_blake2f,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque trace base_rows.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)Yht.
Theorem blake_short_holds:YdS lean_rate root start(strlit "pre_blake2f",([],blake_short)).
Proof.
refine(row_from root start _ _ _ decl_blake _);intros s Re M H.
exact(trace_ok lean_rate base_rows no_loops root start(base_hold root start Given) (no_loops_hold root start)100%nat _[]_ s blake_checked Re M H(knows_none F s)).
Qed.
End Prices.
End Qdb2.
Module Qdb3.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import QjJ.
 
Fixpoint range(l:renv) (e:exp 64):rng:=match e with|panLang.Const c=>(w2n c,w2n c)
|Var Local x=>match rassoc x l with Some a=>a|None=>top end|LoadByte _=>(0,255)
|Op asm.Add[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(fst x+fst y,snd x+snd y)else top|Op asm.Sub[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd y<=?fst x then(fst x-snd y,snd x-fst y)else if andb(snd x<?fst y) (snd y<?wrap)then(fst x+wrap-snd y,snd x+wrap-fst y)else top|Op asm.And[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(fst x=?snd x) (fst y=?snd y)then(N.land(fst x) (fst y),N.land(fst x) (fst y))else(0,N.min(snd x) (snd y))
|Op asm.Or[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(0,2^N.max(N.size(snd x)) (N.size(snd y))-1)else top|Panop Mul[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x*snd y<?wrap then(fst x*fst y,snd x*snd y)else top|Cmp c a b=>match decide_cmp c(flat(range l a)) (flat(range l b))with Some true=>(1,1)|Some false=>(0,0)|None=>(0,1)end|panLang.Shift ast.Lsr a b=>let x:=flat(range l a)in let y:=flat(range l b)in if fst y=?snd y then(fst x/2^fst y,snd x/2^fst y)else(0,snd x)
|panLang.Shift ast.Lsl a b=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(snd y<?64) (snd x*2^snd y<?wrap)then(fst x,snd x*2^snd y)else top|_=>top end.
Definition learn(e:exp 64) (a:rng) (l:renv):renv:=match e with Var Local x=>setr x a l|panLang.Shift ast.Lsr(Var Local x) (panLang.Const k)=>let o:=flat(range l(Var Local x))in let b:=flat a in
setr x(N.max(fst o) (fst b*2^w2n k),N.min(snd o) (snd b*2^w2n k+2^w2n k-1))l|_=>l end.
 
Definition refine(e:exp 64) (t:bool) (l:renv):renv:=match e with|Cmp c a b=>let '(x,y):=cut c t(flat(range l a)) (flat(range l b))in
if andb(match c with asm.Less=>true|_=>false end) (andb(negb t) (match b with panLang.Const w=>w2n w=?0|_=>false end))then learn a(below_half(range l a))l
else learn a x(learn b y l) |_=>l end.
Lemma YlMS(x y:word 64):w2n(word_and x(word_and y(word_1comp(n2w 0))))=N.land(w2n x) (w2n y).
Proof.
rewrite !YkXA;f_equal;change(w2n(word_1comp(n2w 0:word 64)))with(N.ones 64);rewrite N.land_ones.
apply N.mod_small;exact(w2n_lt y).
Qed.
Section States.
Context {F:Type}.
Lemma range_sound(s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(range l e)v.
Proof.
intro K;fix IH 1;intros e v E;destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[range];cbv zeta;try exact(top_all v).
- cbn[eval]in E;injection E as<-;unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct k;[|exact(top_all v)];cbn[eval]in E;destruct(rassoc x l)as[a|]eqn:A;[exact(K x a v A E)|exact(top_all v)].
- cbn[eval]in E;destruct(eval s e)as[[[c]|?|? ?]|];try discriminate E;destruct(mem_load_byte _ _ _ c)as[b|];[|discriminate E];injection E as<-.
pose proof(YkRS b);unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct op;try exact(top_all v);destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E;
(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];rewrite(proj1 WORD_ADD_0);unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sum_value by lia;lia.
+destruct(N.leb_spec(snd q) (fst p));[unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sub_value by lia;lia|].
destruct(N.ltb_spec(snd p) (fst q));cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite alignment.w2n_sub;change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
+destruct(N.eqb_spec(fst p) (snd p))as[Pp|_];cbn[andb].
*destruct(N.eqb_spec(fst q) (snd q))as[Pq|_].
{ assert(Ex:w2n x=fst p)by lia;assert(Ey:w2n y=fst q)by lia.
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite(YlMS x y),Ex,Ey;lia. }
unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
*unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];split;[apply N.le_0_l|].
apply or_below;lia.
- destruct op;destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E.
cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
destruct(N.ltb_spec(snd p*snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];unfold word_mul;rewrite w2n_n2w.
assert(w2n x*w2n y<=snd p*snd q)by(apply N.mul_le_mono;lia);assert(fst p*fst q<=w2n x*w2n y)by(apply N.mul_le_mono;lia).
change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
- cbn[eval]in E;destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB.
destruct(decide_cmp c _ _)as[t|]eqn:D;[rewrite(decide_sound c _ _ x y t D IA IB);destruct t|destruct(word_cmp c x y)];vm_compute;(split||left);intro;discriminate.
- destruct c;cbn[range];cbv zeta;try apply top_all;cbn[eval]in E;(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);destruct x as[[x]|?|? ?];try discriminate E;(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*;unfold wordLang.word_sh in E;(destruct(andb(negb _)_);[discriminate E|]);injection E as<-.
+destruct(N.ltb_spec(snd q)64);cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd p*2^snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite lsl_value by lia.
assert(2^w2n y<=2^snd q)by(apply N.pow_le_mono_r;lia);pose proof(N.pow_nonzero 2(w2n y)ltac:(lia)).
assert(w2n x*2^w2n y<=snd p*2^snd q)by(apply N.mul_le_mono;lia);rewrite N.mod_small by lia;nia.
+destruct(N.eqb_spec(fst q) (snd q))as[Q|Q];unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite w2n_lsr.
*replace(w2n y)with(fst q)by lia;split;apply N.Div0.div_le_mono;lia.
*split;[apply N.le_0_l|eapply N.le_trans;[apply N.Div0.div_le_upper_bound with(q:=w2n x)|exact(proj2 IA)];pose proof(N.pow_nonzero 2(w2n y)ltac:(lia));nia].
Qed.
Lemma knows_learn(s:state 64 F)l e a w:knows s l ->eval s e=Some(ValWord w) ->inside a(w2n w) ->knows s(learn e a l).
Proof.
intros K E A;destruct e as[|[]x| | | | | | | | | | |c e k| | |];try exact K.
- exact(knows_put s l x a w K E A).
- destruct c;try exact K;destruct e as[|[]x| | | | | | | | | | | | | |];try exact K;destruct k as[k| | | | | | | | | | | | | | |];try exact K.
cbn[learn];cbv zeta;pose proof(range_sound s l K(Var Local x))as R;cbn[eval]in E,R.
destruct(FLOOKUP(locals s)x)as[v|]eqn:X;[|discriminate E];specialize(R v eq_refl);destruct v as[[y]|?|? ?];try discriminate E.
unfold ranged in R;apply flat_inside in R,A;unfold wordLang.word_sh in E;cbv beta iota delta[ValWord]in E;destruct(andb(negb _)_);[discriminate E|];injection E as<-.
refine(knows_put s l x _ y K X(inside_of _ _ _));cbn[fst snd];rewrite w2n_lsr in A;set(o:=flat(range l(Var Local x)))in*.
pose proof(N.pow_nonzero 2(w2n k)ltac:(lia))as P;pose proof(N.div_mod(w2n y) (2^w2n k)P)as D;pose proof(N.mod_lt(w2n y) (2^w2n k)P).
set(z:=2^w2n k)in*;set(d:=w2n y/z)in*.
assert(fst(flat a)*z<=d*z)by(apply N.mul_le_mono_r;lia);assert(d*z<=snd(flat a)*z)by(apply N.mul_le_mono_r;lia);rewrite(N.mul_comm z d)in D;lia.
Qed.
Lemma refine_sound(s:state 64 F)l e w:knows s l ->eval s e=Some(ValWord w) ->knows s(refine e(negb(bool_decide(w=n2w 0)))l).
Proof.
intros K E;destruct e as[| | | | | | | | | | |c a b| | | |];try exact K;cbn[refine];cbn[eval]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(range_sound s l K a _ A)as IA;pose proof(range_sound s l K b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB.
pose proof IA as IA0;apply flat_inside in IA,IB.
replace(negb(bool_decide _))with(word_cmp c x y).
- pose proof(cut_sound c _ _ x y IA IB)as C;destruct(cut c _ _ _)as[p q];destruct C as[C1 C2].
destruct(andb _(andb _ _))eqn:Neg;[|exact(knows_learn s _ a p x(knows_learn s l b q y K B(inside_of q _ C2))A(inside_of p _ C1))].
apply andb_true_iff in Neg as[N1 Neg];apply andb_true_iff in Neg as[N2 N3];destruct c;try discriminate N1;destruct b as[z| | | | | | | | | | | | | | |];try discriminate N3.
cbn[eval]in B;injection B as<-;apply N.eqb_eq in N3;apply negb_true_iff in N2;cbn[word_cmp]in N2.
refine(knows_learn s l a _ x K A(below_half_sound _ x IA0 _)).
rewrite word_lt_Zs in N2;unfold Zs in N2;rewrite N3 in N2;change(INT_MIN 64)with half in N2;destruct(N.leb_spec half(w2n x))as[G|G];[|exact G].
exfalso;revert N2;change(half<=?0)with false;cbv iota;intro N2;apply Z.ltb_ge in N2;pose proof(Ymh x)as Bx;unfold wrap,half in*;change(dimword 64)with 18446744073709551616 in*;lia.
- destruct(word_cmp c x y);symmetry;[destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q|reflexivity]|rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity].
Qed.
End States.
Local Arguments N.add:simpl never.
Local Arguments N.max:simpl never.
Fixpoint turns(c:N) (e:exp 64) (step:renv ->option result2) (fuel:nat) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else
match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in
match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match fuel with O=>None|Datatypes.S n=>match turns c e step n l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end end.
Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint price(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YI p in match p with|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(price q(setr x(range l e)l))
|Seq a b=>match price a l with None=>None|Some r=>match rn r with|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match price b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(price b(refine e false l))else if 1<=?fst g then charged c(price a(refine e true l))else
match price a(refine e true l),price b(refine e false l)with|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end|While e q=>match turns c e(price q)fuel l with Some r=>Some r|None=>match X e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|_=>None end end|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (price q(setr x ret l))end|_=>None end.
 
Section Sound.
Variable F:Type.
Local Abbreviation row_ok:=(QjJ.row_ok F).
Local Abbreviation rows_ok:=(QjJ.rows_ok T F).
Local Abbreviation loops_ok:=(QjJ.loops_ok X F).
Local Abbreviation meets:=(@QjJ.meets F).
Hypothesis Ts:rows_ok.
Hypothesis Xs:loops_ok.
Lemma join_l(s:state 64 F)o p l:o=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply knows_left;exact K|reflexivity|exact K]. Qed.
Lemma join_r(s:state 64 F)o p l:p=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply knows_right;exact K|reflexivity|exact K]. Qed.
Lemma ret_l o p a v:o=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply join_left;exact K|reflexivity|exact K]. Qed.
Lemma ret_r o p a v:p=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply join_right;exact K|reflexivity|exact K]. Qed.
Lemma filter_get(P:mlstring ->bool)l x:rassoc x(List.filter(fun a=>P(fst a))l)=if P x then rassoc x l else None.
Proof.
induction l as[|[y b]r IH];cbn[List.filter rassoc fst];[destruct(P x);reflexivity|].
destruct(P y)eqn:Q;cbn[rassoc];destruct(Yey x y)as[->|D];rewrite ?Q;try reflexivity;try exact IH.
rewrite IH,Q;reflexivity.
Qed.
Lemma paid_eq n j k:Yji n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Lemma while_not_break e q:forall(s t:state 64 F),evaluate(While e q,s)<>(Some panSem.Break,t).
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma knows_kept(s t:state 64 F)e q l:knows s l ->(forall x,framed x(While e q)=true ->FLOOKUP(locals t)x=FLOOKUP(locals s)x) ->knows t(kept e q l).
Proof.
intros K Same x a u A E;unfold kept in A;rewrite(filter_get(fun x=>framed x(While e q)))in A.
destruct(framed x(While e q))eqn:Fr;[rewrite(Same x Fr)in E;exact(K x a u A E)|discriminate A].
Qed.
Lemma meets_scope x c o r(t:state 64 F)old j k p:meets o r t j ->k<=c+j ->scoped x c(Some o)=Some p ->meets p r(set_locals(res_var(locals t) (x,old))t)k.
Proof.
intros[Le Out]Lk Sc;cbn[scoped]in Sc;injection Sc as<-;split;cbn[rc rn rb rr];[lia|].
destruct r as[[]|];try exact Out;destruct Out as(l&E&K);rewrite E;eexists;split;[reflexivity|apply knows_leave;exact K|reflexivity|apply knows_leave;exact K].
Qed.
Lemma ranges_args(s:state 64 F)l es:knows s l ->forall vs,extra.OPT_MMAP(eval s)es=Some vs ->List.Forall2 ranged(List.map(range l)es)vs.
Proof.
intro K;induction es as[|e r IH];intros vs E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;constructor.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[w|];[|discriminate E];injection E as<-.
constructor;[exact(range_sound s l K e v V)|exact(IH w eq_refl)].
Qed.
Lemma row_paid f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->mapped s ->knows s l ->args=es ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yh f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition turn_once c e(step next:renv ->option result2) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else
match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in
match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match next l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end.
Lemma turns_once c e step n l:turns c e step n l=turn_once c e step(match n with O=>fun _=>None|Datatypes.S m=>turns c e step m end)l.
Proof. destruct n;reflexivity. Qed.
Definition sound_for p(g:renv ->option result2):=forall(s:state 64 F)l o,mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->meets o r t k.
Lemma once_sound e q step next:sound_for q step ->sound_for(While e q)next ->sound_for(While e q) (turn_once(YI(While e q))e step next).
Proof.
intros Step Next s l o M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YI(While e q))in*.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
pose proof(range_sound s l K e)as Rg.
assert(Stop:c<=rc o).
{ destruct(snd(flat(range l e))=?0);[injection Q as<-;cbn;lia|];destruct(step _)as[b|];[|discriminate Q];destruct(rn b);[|injection Q as<-;cbn;lia].
destruct(next _);[injection Q as<-;cbn;lia|discriminate Q]. }
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in E,W,Kr.
{ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg;injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|].
destruct(N.eqb_spec(snd(flat(range l e)))0);[injection Q as<-;exists l;auto|];destruct(step _)as[b|];[|discriminate Q].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|];destruct(join_l s _(rb b)_ eq_refl Kr)as(m&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l s _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m(conj E1 K1))]. }
assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|];cbn[negb andb]in W.
destruct(N.eqb_spec(snd(flat(range l e)))0)as[Z0|_];[lia|];destruct(step _)as[b|]eqn:Sb;[|discriminate Q].
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite<-Ya7 in W;destruct(YaL YI q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Step(dec_clock s)_ b M Kr Sb ob u j B No J)as[Lb Out];pose proof(YQ _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaL YI(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in*.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as<-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[Yk8]in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(m&Em&Km);destruct(join_r u out _ m Em Km)as(m1&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l u _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m1(conj E1 K1))].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(a&Ea&Ra);destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rr];[exact(ret_l _(rr p)a _ Ea Ra)|exact(ex_intro _ a(conj Ea Ra))].
- rewrite Hh in W;pay W;destruct Out as(l' &E' &K');rewrite E' in Q;destruct(next l')as[p|]eqn:Np;[|discriminate Q].
pose proof(Next u l' p Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+destruct Oh as(m&Em&Km).
exfalso;exact(while_not_break _ _ _ _ E).
+destruct Oh as(a&Ea&Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+destruct Oh as(m&Em&Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma turns_sound e q step n:sound_for q step ->sound_for(While e q) (turns(YI(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o M K Q;rewrite turns_once in Q;[refine(once_sound e q step(fun _=>None)Step _ s l o M K Q);intros ? ? ? ? ? H;discriminate H|exact(once_sound e q step _ Step IH s l o M K Q)].
Qed.
Ltac done_with t:=split;[open_rc;lia|t].
Theorem price_sound:forall p,sound_for p(price p).
Proof.
fix IH 1;intros p s l o M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[price]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(turns_sound e p(price p)fuel(IH p)s l o M K Tq r t k E Nt W)|].
destruct(X e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs e p n Xq s r t k M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QPk.YaIR _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybi x(While e p)Fr s t None E Logic.I). }
all:rewrite Ya7 in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
rewrite<-Ya7 in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaL YI p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 M(knows_set s l x _ v K(range_sound s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as<-;(destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)]);
(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;done_with ltac:(exact I)]);injection E as<- <-;pay W;cbn[set_kvar].
+done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as<-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as<-;assert(k=YI(panLang.Store d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as<- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as<-;assert(k=YI(StoreByte d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(price p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaL YI p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a M K Pa ob u j A No J)as[La Out].
assert(Lo:YI(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(price q _);[|discriminate Q]|];injection Q as<-;open_rc;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?Ya7,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km);
(destruct(rn a);[destruct(price q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr];
[first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?Ya7,J in W;destruct(YaL YI q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(price q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(YQ _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YI(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(price p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(price p _);[|discriminate Q];destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr;rewrite<-Ya7 in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaL YI q s)as[j J];rewrite J in W;pay W;pose proof(IH q s(refine e false l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(price q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(price p _)as[a|];[|discriminate Q];destruct(price q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaL YI p s)as[j J];rewrite J in W;pay W;pose proof(IH p s(refine e true l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(price p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(price p _)as[a|]eqn:Pa;[|discriminate Q];destruct(price q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- unfold YhX in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YI(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;open_rc;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yh f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls sh s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]);
(eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
- unfold YhX in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yh f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls ret' s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh));cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'));[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaL YI p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
exact(IH p(set_var x v(set_locals(locals s)u))_ p0(YQ _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Sound.
End Price.
End Qdb3.
Module Qdb4.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA QJ QoK Qa6h Qa6j Qa6A Qbp QSV Qa6i Qa6C Qa2u QaN QcB QjZ Qa6g Qa6p Qa6q QU QUZ Qgt QjJ QdJt QdW8 QdW9 QdWA QK1 QdWB.
Local Opaque evaluate Yh source_work.
 
Definition YlMT:=strlit "bn254_miller_raw".
Definition YlMU:list rng:=[top;top;top;top].
Definition YlMV:renv:=List.combine[strlit "fnum";strlit "fden";strlit "Q";strlit "P"]YlMU.
Definition YlMW:=Qdb3.price(known Y1p YlDN) (loop_price Y1p)400(Yi guestFn_bn254_miller_raw)YlMV.
Definition YlMX:N:=Eval vm_compute in match YlMW with Some o=>rc o|None=>0 end.
Print YlMX.
Lemma YlMY:match YlMW with Some o=>rc o=?YlMX|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition YlMZ:row:=(YlMT,(YlMU,(YlMX,top))).
Definition YlMa:list row:=YlMZ::YlDN.
Definition YlMb:=match body_price Y1p YlMa 6000 Yb40 few_pairs with Some o=>rc o|None=>0 end.
Definition YlMc:N:=Eval vm_compute in YlMb.
Print YlMc.
Lemma YlMd:match body_price Y1p YlMa 6000 Yb40 few_pairs with Some o=>rc o=?YlMc|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Y1p YlDN Qdb3.price body_price price YlMX YlMc.
Lemma YlMe:FLOOKUP Yh YlMT=Some([(strlit "fnum",One);(strlit "fden",One);(strlit "Q",One);(strlit "P",One)],(Yi guestFn_bn254_miller_raw,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlMf F:row_fine F YlMZ.
Proof.
intros ps body sh D s vs M Loc _ Rg r t k E Nt W;unfold YlMZ in*;cbn[fst snd]in*;rewrite YlMe in D.
pose proof(f_equal(fun o=>match o with Some(p,_)=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yi guestFn_bn254_miller_raw=body)as E2.
rewrite<-E1 in Loc;rewrite<-E2 in E,W;clear D E1 E2.
pose proof YlMY as C;unfold YlMW in C;destruct(Qdb3.price _ _ _ _ _)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C.
assert(Kn:knows s YlMV)by(refine(knows_args F _ YlMU vs s _ Rg _ Loc);reflexivity).
pose proof(Qdb3.price_sound _ _ 400 F(known_ok F Y1p YlDN YlDM YlDP) (loop_ok F Y1p YlDM)_ s _ o M Kn B r t k E Nt W)as[Lk _].
rewrite<-C;split;[exact Lk|intros v _;apply top_all].
Qed.
Theorem YlMg {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=YlCu ->YbM s Yb40 YlMc.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(Yey x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known Y1p YlMa 6000 Yb40 few_pairs YlMc s YlDM(List.Forall_cons _(YlMf F)YlDP)YlMd M K).
Qed.
End Qdb4.
Module Qdb5.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QyP QdJo QnX QdJl Qa6h Qa6q QdWW QdTM QdaH QdW8 QdWB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA QJ QoK Qa6h Qa6j Qa6A Qbp QSV Qa6i Qa6C Qa2u QaN QcB QjZ Qa6g Qa6p Qa6q QU QUZ Qgt QjJ QK1 QdJt Qw9 Qdau Qdb0 Qdb1 Qdb2.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yh source_work.
 
Local Abbreviation few_check_price:=Qdb4.YlMc.
Local Abbreviation few_check_work:=Qdb4.YlMg.
Definition zero_row:row:=(strlit "memzero",([(0,2^64-1);(0,32)],(36+65*(32/8+7),(0,2^64-1)))).
Lemma zero_row_fine F:row_fine F zero_row.
Proof.
intros ps body sh D s vs M Loc Sh Rg;unfold zero_row in D,Rg|-*;cbn[fst snd]in D,Rg|-*;rewrite YlLF in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yi guestFn_memzero=body)as E2.
rewrite<-E1 in Loc,Sh;rewrite<-E2;clear D E1 E2.
pose proof(List.Forall2_length Rg)as Ln;destruct vs as[|v0[|v1[|v2 vs]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? R2 _].
assert(W:exists sz,v1=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 1 l panLang.One)Sh)as Q;cbn in Q;destruct v1 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);destruct R2 as(_&Le);cbn[snd]in Le.
intros r t k E Nt W;split;[|intros v _;apply top_all].
refine(N.le_trans _ _ _(YkPg s sz M _ _ r t k E Nt W) (short_scan 36 65 _ _ Le)).
- unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change wrap with 18446744073709551616;lia.
Qed.
Definition post_quote:=option_map rc(body_price YC6[zero_row]100 YSI[]).
Definition tight_post:N:=Eval vm_compute in match post_quote with Some n=>n|None=>0 end.
Print tight_post.
Lemma post_checked:match body_price YC6[zero_row]100 YSI[]with Some o=>rc o=?tight_post|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Import QdWA.
Local Opaque Y1p YlDN body_price price YC6 YaW.
Lemma tight_post_work {F}:@Yci F YI YSI tight_post.
Proof. intros s r t k M;exact(body_from_known YC6[zero_row]100 YSI[]tight_post s(@YaX5 F) (List.Forall_cons _(zero_row_fine F) (List.Forall_nil _))post_checked M(knows_none F s)r t k). Qed.
Definition tight_wrapper_price:N:=YYm+YI YAK+few_check_price+tight_post.
Eval vm_compute in tight_wrapper_price.
Theorem tight_wrapper_work {F} root(start s:state 64 F):reached root start Yn3 s ->mapped s ->YlCy s ->YbM s Yn3 tight_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YI YAK+(few_check_price+tight_post)).
assert(Suffix:forall u,caller_path Yb4E YAK u Yn3 s ->mapped u ->YbM u YAK suffix).
{ intros u Path Mu.
pose proof(YSF _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(YbM u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3x YSI)
(YI YAK+(few_check_price+tight_post))).
apply(Yb58 _ _ _ _ _ few_check_price tight_post _ Mu).
- intros body ls rt Entry.
destruct(YlCw _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact tight_post_work. }
pose proof(Yb3d _ _ _ _ YYm suffix s r t k checker_cut(@Ye8 F _ YaX5 _ _ prefix_price)ltac:(unfold suffix,YYm,few_check_price;lia)Suffix M E NT W).
unfold tight_wrapper_price,suffix in*;lia.
Qed.
Theorem tight_pairs_work {F} root(start s:state 64 F):reached root start Yn3 s ->mapped s ->QdW8.frame_values s ->YbM s Yn3 tight_wrapper_price.
Proof. intros R M V;exact(tight_wrapper_work root start s R M(QdW8.YlD4 s M V)). Qed.
 
Theorem tight_pair_holds {F} (root:prog 64) (start:state 64 F):(forall s,reached root start Yn3 s ->mapped s ->QdW8.frame_values s) ->YdS lean_rate root start(strlit "pre_alt_bn128_pairing_check",([],tight_wrapper_price)).
Proof.
intro V;refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YHn lean_rate s _ _ pair_floor M H(tight_pairs_work root start s Re M(V s Re M))).
Qed.
End Qdb5.
Module Qdb6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import QaZ QU QT QbM QcT QQ QN QcL QcS QaE QJ Qaa QCt QjZ QeM Qad Qgu QaO QbH Qx8 Qag Qqx Qfg QeO QkE QdKo QaS QlY Qau Qdk Qco Qat.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition outs:=(option N*N)%type.
Definition YlMh(o:outs) (r:option(panSem.result 64)):option N:=match r with None=>fst o|Some _=>Some(snd o)end.
Definition YlMi(n:N) (o:outs):outs:=(option_map(N.add n) (fst o),n+snd o).
Definition YlMj(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.max x y)|Some x,None=>Some x|None,_=>b end.
Definition YlMk(a b:outs):outs:=(YlMj(fst a) (fst b),N.max(snd a) (snd b)).
Definition YlMl(a b:outs):outs:=match fst a with None=>(None,1+snd a)|Some x=>(option_map(fun y=>1+(x+y)) (fst b),1+N.max(snd a) (x+snd b))end.
Definition YlMm(n:N) (h:outs):outs:=(Some(n+match fst h with Some x=>x|None=>0 end),n+snd h).
Definition worst(o:outs):N:=match fst o with Some x=>N.max x(snd o)|None=>snd o end.
 
Definition ends(p:prog 64):bool:=match p with panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YlMn {F} p:ends p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->False.
Proof.
destruct p;try discriminate;intros _ s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Section Rate.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Abbreviation owed:=(owed C).
Definition YlMo(s:state 64 F)p(o:outs):=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->exists n,YlMh o r=Some n/\k+owed r t<=n+C*room s/\(resumes r=true ->has_heap t).
Definition YVE p o:=forall s,reached root start p s ->mapped s ->has_heap s ->YlMo s p o.
Local Abbreviation paid:=(Yb3 C root start).
Lemma YlMp p o:YVE p o ->paid p(worst o).
Proof.
intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(n&Q&X&Y);split;[|exact Y].
unfold worst;destruct r as[r|];cbn[YlMh]in Q;[injection Q as<-;destruct(fst o);lia|rewrite Q;lia].
Qed.
Lemma YlMq p n:paid p n ->YVE p(Some n,n).
Proof. intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);exists n;split;[destruct r;reflexivity|split;assumption]. Qed.
Lemma YlMr p n:ends p=true ->paid p n ->YVE p(None,n).
Proof.
intros L P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);exists n;split;[|split;assumption].
destruct r as[r|];[reflexivity|exfalso;exact(YlMn p L s t E)].
Qed.
Lemma YlMs p q a b:YVE p a ->YVE q b ->YVE(Seq p q) (YlMl a b).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(n&N0&X&Y);injection W as<-;cbn[YlMh]in N0;injection N0 as<-.
destruct a as[[x|]y];cbn[YlMl fst snd]in*.
+exists(1+N.max y(x+snd b));split;[reflexivity|split;[change(1+j+owed(Some z)u<=1+N.max y(x+snd b)+C*room s);lia|exact Y]].
+exists(1+y);split;[reflexivity|split;[change(1+j+owed(Some z)u<=1+y+C*room s);lia|exact Y]].
- destruct(YaL YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(n&N0&X&Y);cbn[YlMh]in N0;cbn[QeO.owed resumes]in X.
destruct a as[[x|]y];cbn[fst]in N0;[injection N0 as<-|discriminate N0].
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(m&M0&X2&Y2).
injection W as<-;cbn[YlMl fst snd];destruct r as[r|];cbn[YlMh fst snd]in*.
+injection M0 as<-;eexists;split;[reflexivity|split;[change(1+(j+h)+owed(Some r)t<=1+N.max y(x+snd b)+C*room s);lia|exact Y2]].
+rewrite M0;eexists;split;[reflexivity|split;[change(1+(j+h)+owed None t<=1+(x+m)+C*room s);lia|exact Y2]].
Qed.
Lemma YlMt a b n r:YlMh a r=Some n ->exists m,YlMh(YlMk a b)r=Some m/\n<=m.
Proof. destruct a as[[x|]y],b as[[u|]v],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlMu a b n r:YlMh b r=Some n ->exists m,YlMh(YlMk a b)r=Some m/\n<=m.
Proof. destruct a as[[x|]y],b as[[u|]v],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlMv n o r m:YlMh o r=Some m ->YlMh(YlMi n o)r=Some(n+m).
Proof. destruct o as[[x|]y],r;cbn;intro E;try discriminate E;injection E as<-;reflexivity. Qed.
Local Ltac stuck:=eexists;split;[reflexivity|split;[cbn[QeO.owed resumes YlMi snd];lia|discriminate]].
Lemma YlMw e p q a b:YVE p a ->YVE q b ->YVE(If e p q) (YlMi(YI(If e p q)) (YlMk a b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;stuck].
rewrite<-?Ya7 in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(YaL YI q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q s Edge M H _ _ _ E Nt J)as(n&N0&X&Y);destruct(YlMu a b n r N0)as(m&M0&Le).
exists(YI(If e p q)+m);split;[exact(YlMv _ _ _ _ M0)|split;[lia|exact Y]].
- destruct(YaL YI p s)as[j J];rewrite J in W;injection W as<-.
destruct(P s Edge M H _ _ _ E Nt J)as(n&N0&X&Y);destruct(YlMt a b n r N0)as(m&M0&Le).
exists(YI(If e p q)+m);split;[exact(YlMv _ _ _ _ M0)|split;[lia|exact Y]].
Qed.
Lemma YlMx key sh e q o:YVE q o ->YVE(Dec key sh e q) (YlMi(YI(Dec key sh e q))o).
Proof.
intros Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;stuck].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;stuck].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ya7 in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o1 z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o1 z j B Nt J)as(n&N0&P&G).
change(room(set_var key v s))with(room s)in P.
exists(YI(Dec key sh e q)+n);split;[exact(YlMv _ _ _ _ N0)|split;[change(YI(Dec key sh e q)+j+owed o1 z<=YI(Dec key sh e q)+n+C*room s);lia|exact G]].
Qed.
Lemma YlMy key sh f args q a o:
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->paid body a) ->YVE q o ->YVE(DecCall key sh f args q) (YlMi(YI(DecCall key sh f args q)+a)o).
Proof.
intros P Q s Re M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;stuck].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;stuck].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yh f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o1 z]eqn:B.
assert(Good:o1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o1 as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[QeO.owed resumes]in X;try solve[injection W as<-;injection E as<- <-;eexists;split;[reflexivity|split;[cbn[QeO.owed resumes YlMi snd];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;stuck].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)o2 y h Qe)as(n&N0&X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;eexists;split;[exact(YlMv _ _ _ _ N0)|split;[lazymatch goal with|-context[QeO.owed C o2 ?w]=>change(owed o2 w)with(owed o2 y)end;nia|exact Y2]].
Qed.
 
Lemma YlMz n h r:exists m,YlMh(YlMm n h)r=Some m/\n<=m.
Proof. destruct r;cbn;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlN0 n h r m:YlMh h r=Some m ->exists x,YlMh(YlMm n h)r=Some x/\n+m<=x.
Proof. destruct h as[[a|]b],r;cbn;intro E;try discriminate E;injection E as<-;eexists;(split;[reflexivity|lia]). Qed.
Lemma YlN1 kind f args a h:
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->paid body a) ->Yhm(panLang.Call kind f args)=true ->
(forall dst tag key p,kind=Some(dst,Some(tag,(key,p))) ->YVE p h) ->YVE(panLang.Call kind f args) (YlMm(YI(panLang.Call kind f args)+a)h).
Proof.
intros P Pure Hd s Re M H r t k E good W.
assert(Reduce:(exists dst tag key p x(u:state 64 F)j i,kind=Some(dst,Some(tag,(key,p))) /\reached p x p x/\True/\
evaluate(p,x)=(r,t) /\source_work YI p x=Some i/\reached root start p x/\mapped x/\has_heap x/\
k=YI(panLang.Call kind f args)+(j+i) /\j+C*room x<=a+C*room s) \/
(k+owed r t<=YI(panLang.Call kind f args)+a+C*room s/\(resumes r=true ->has_heap t))).
2:{ destruct Reduce as[(dst&tag&key&p&x&u&j&i&Kd&_&_&Ev&Wk&Rx&Mx&Hx& -> &Le)|(X&Y)].
- destruct(Hd _ _ _ _ Kd x Rx Mx Hx r t i Ev good Wk)as(m&M0&X&Y).
destruct(YlN0(YI(panLang.Call kind f args)+a)h r m M0)as(y&Y0&Ly);exists y;split;[exact Y0|split;[lia|exact Y]].
- destruct(YlMz(YI(panLang.Call kind f args)+a)h r)as(y&Y0&Ly);exists y;split;[exact Y0|split;[lia|exact Y]]. }
destruct kind as[[dst[[tag[key p]]|]]|].
2,3:right;refine(eq_rect _(fun v=>k+owed r t<=v+C*room s/\_) (paid_call C root start _ f args a 0 P Pure _ s Re M H r t k E good W)_ _);[intros;discriminate|lia].
pose proof E as E0;pose proof W as W0.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
 
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|right;injection W as<-;injection E as<- <-;split;[cbn[QeO.owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|right;injection W as<-;injection E as<- <-;split;[cbn[QeO.owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yh f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(called_run _ f args s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[QeO.owed resumes]in X;try solve[right;injection W as<-;injection E as<- <-;split;[cbn[QeO.owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- right;assert(W1:Some(YI(panLang.Call(Some(dst,Some(tag,(key,p))))f args)+(j+0))=Some k)by exact W;rewrite N.add_0_r in W1;injection W1 as<-;clear W W0.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[QeO.owed resumes];lia|discriminate]|].
destruct dst as[[kd name]|];[|injection E as<- <-;split;[cbn[QeO.owed resumes];change(room(set_locals(locals s)z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[QeO.owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[lazymatch goal with|- ?l+_<= ?w=>change(l+C*room z<=w)end;nia|intros _;exists low;exact Al].
+assert(Ne:name<>strlit "heap_ptr").
{ unfold Yhm in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[Yayz]in D;apply bool_decide_spec in D;congruence. }
destruct(YkgO low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[QeO.owed C _ ?u]=>assert(Au:YaJ(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (name,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkgP _ u Au)as Ru end.
split;[cbn[QeO.owed resumes];nia|intros _;eexists;exact Au].
- destruct(bool_decide(eid=tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|right;injection W as<-;injection E as<- <-;split;[cbn[QeO.owed resumes];change(room(empty_locals z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|right;injection W as<-;injection E as<- <-;split;[cbn[QeO.owed resumes];lia|discriminate]].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|right;injection W as<-;injection E as<- <-;split;[cbn[QeO.owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?Ya7 in W.
lazymatch type of E with evaluate(_,?entry)=_=>destruct(YaL YI p entry)as[i Hw];left;exists dst,eid,key,p,entry,entry,j,i;split;[reflexivity|split;[apply reached_root|split;[exact Logic.I|split;[exact E|split;[exact Hw|split;[exact(reached_child _ _ _ _ _ _ Re(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V))|split;[exact Mz|split;[exact(Y eq_refl)|split;[|change(room entry)with(room z);lia]]]]]]]]];change(source_work YI p entry)with(source_work YI p entry)in W;rewrite Hw in W;injection W as<-;reflexivity end.
Qed.
End Rate.
 
Section Quote.
Variables(plain:prog 64->option N) (prices rate:mlstring->option N).
Definition YlN2 p:option outs:=match QdKo.row_quote plain prices rate 400%nat p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Definition lift2(g:outs->outs->outs)a b:=match a,b with Some x,Some y=>Some(g x y)|_,_=>None end.
Fixpoint exit_quote(p:prog 64):option outs:=match p with|Seq a b=>lift2 YlMl(exit_quote a) (exit_quote b)
|If _ a b=>option_map(YlMi(YI p)) (lift2 YlMk(exit_quote a) (exit_quote b))
|Dec _ _ _ b=>option_map(YlMi(YI p)) (exit_quote b)
|DecCall _ _ f _ b=>match YkgU prices rate f with Some n=>option_map(YlMi(YI p+n)) (exit_quote b)|None=>YlN2 p end|panLang.Call(Some(_,Some(_,(_,h))))f _=>if Yhm p then match YkgU prices rate f,exit_quote h with Some n,Some o=>Some(YlMm(YI p+n)o)|_,_=>None end else None|_=>YlN2 p end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YP0:forall p n,plain p=Some n ->Yb2 root start p n.
Hypothesis YL7:YiD root start prices.
Hypothesis rate_ok:Yea C root start rate.
Lemma YlN3 p o:YlN2 p=Some o ->YVE C root start p o.
Proof.
unfold YlN2;destruct(QdKo.row_quote _ _ _ _ p)as[n|]eqn:Q;[|discriminate];intro E;injection E as<-.
pose proof(QdKo.row_quote_ok plain prices rate C root start YP0 YL7 rate_ok _ p n Q)as P.
destruct(ends p)eqn:L;[exact(YlMr C root start p n L P)|exact(YlMq C root start p n P)].
Qed.
Theorem YlN4:forall p o,exit_quote p=Some o ->YVE C root start p o.
Proof.
fix rec 1;intros p o Q;destruct p;try exact(YlN3 _ _ Q);cbn[exit_quote]in Q.
- destruct(exit_quote p)as[a|]eqn:Qa;[|discriminate Q];injection Q as<-;exact(YlMx C _ _ _ _ _ _ _(rec _ _ Qa)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlMs C _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlMw C _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct o0 as[[dst[[tag[key h]]|]]|];try exact(YlN3 _ _ Q).
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
destruct(YkgU prices rate _)as[n|]eqn:Qa;[|discriminate Q];destruct(exit_quote h)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
refine(YlN1 C _ _ _ _ _ _ _(Y03 C prices rate root start YL7 rate_ok _ _ Qa)Pure _);intros d tg ky p0 E;injection E as<- <- <- <-;exact(rec _ _ Qb).
- destruct(YkgU prices rate _)as[n|]eqn:Qa;[|exact(YlN3 _ _ Q)].
destruct(exit_quote p)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlMy C _ _ _ _ _ _ _ _ _(Y03 C prices rate root start YL7 rate_ok _ _ Qa) (rec _ _ Qb)).
Qed.
Definition exit_price p:=option_map worst(exit_quote p).
Theorem YlN5 p n:exit_price p=Some n ->Yb3 C root start p n.
Proof. unfold exit_price;destruct(exit_quote p)as[o|]eqn:Q;[|discriminate];intro E;injection E as<-;exact(YlMp C root start p o(YlN4 p o Q)). Qed.
End Quote.
End Qdb6.
Module Qdb7.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QyP QdJo QnX QdJl Qa6h Qa6q QdWW QdTM QdaH QdW8 QdWB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
 
Definition few_row:Ydi:=(strlit "pre_alt_bn128_pairing_check",([],Qdb5.tight_wrapper_price)).
Import Qdb6.
Definition rates:=few_row::(strlit "pre_modexp",([],Qdb1.modexp_short))::(strlit "pre_blake2f",([],Qdb2.blake_short))::grown_rows.
Definition leaf_price(p:prog 64):=walk lean_rate base_rows no_loops rates 200[]p.
Definition atom p:option outs:=match leaf_price p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Fixpoint choose(p:prog 64):option outs:=match p with|Seq a b=>lift2 YlMl(choose a) (choose b)
|If _ a b=>option_map(YlMi(YI p)) (lift2 YlMk(choose a) (choose b))
|_=>atom p end.
Definition quote:=option_map worst(choose run_body).
Definition few_pre:=Eval vm_compute in match quote with Some n=>n|None=>0 end.
Print few_pre.
Lemma checked:quote=Some few_pre.
Proof. vm_cast_no_check(eq_refl(Some few_pre)). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)Yht.
Definition pairs_funded:Prop:=blue_funded root start/\ forall s,reached root start Yn3 s ->mapped s ->frame_values s.
Lemma atom_ok:List.Forall(YdS lean_rate root start)rates ->forall p o,atom p=Some o ->YVE lean_rate root start p o.
Proof.
intros Rows p o;unfold atom;destruct(leaf_price p)as[n|]eqn:Q;[|discriminate];intro E;injection E as<-.
assert(P:Yb3 lean_rate root start p n).
{ intros s Re M H;refine(walk_ok lean_rate base_rows no_loops rates root start(base_hold root start Given) (no_loops_hold root start)Rows 200 p[]n s Q Re M H _).
intros x a u Bad;discriminate Bad. }
destruct(ends p)eqn:L;[exact(YlMr lean_rate root start p n L P)|exact(YlMq lean_rate root start p n P)].
Qed.
Lemma choose_ok:List.Forall(YdS lean_rate root start)rates ->forall p o,choose p=Some o ->YVE lean_rate root start p o.
Proof.
intro Rows;fix rec 1;intros p o Q;destruct p;try exact(atom_ok Rows _ _ Q);cbn[choose]in Q.
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlMs lean_rate _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlMw lean_rate _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
Qed.
Theorem few_precompile_paid:pairs_funded ->Yb3 lean_rate root start run_body few_pre.
Proof.
intros[B V];pose proof checked as Q;unfold quote in Q;destruct(choose run_body)as[o|]eqn:E;[|discriminate Q].
injection Q as Q;rewrite<-Q;refine(YlMp lean_rate root start _ _(choose_ok _ _ _ E)).
unfold rates;constructor;[exact(Qdb5.tight_pair_holds root start V)|].
constructor;[exact(Qdb1.modexp_short_holds root start Given)|].
constructor;[exact(Qdb2.blake_short_holds root start Given)|].
exact(grown_hold root start Given B).
Qed.
End Prices.
Print few_pre.
End Qdb7.
Module Qdb8.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb Qy2 QT Qaw QZ Qay Qap QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qac QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaK QPF QP5 QdaL QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QLt QBj QCv QSj QdaH QdaI QyP QdaM.
Import Q1E.
Import panSem.
Import panProps.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb Qad QbI QTs QSz.
Import List.
Import words alignment.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc QLt QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdaH QdaN QdaI QdaK QdaQ Q0p QdaR QdaS QdaL Q1R QdaO.
Import QdaM QdaT QdaK QdaO Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QTN Qrc QvG QdaV.
Import QdaW.
Import QdaV QdSb QdSc QdaX Qdak Qdal.
Import Qrc QvG QOO Qdal QdaH Qdb7.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
 
Definition count_new:N:=Eval vm_compute in QdYP.count_steps Qw9.Yje.
Definition item_new:N:=Eval vm_compute in Qdaj.item_cost.
Definition fully_new:N:=Eval vm_compute in Qdaj.decode_cost.
Definition lookup_new:N:=Eval vm_compute in QdYN.trie_lookup_price.
 
Definition leaf_new:N:=QdYO.leaf_steps.
Lemma leaf_new_price F:@Yci F YI(Yi guestFn_ws_account_leaf)leaf_new.
Proof. exact(QdYO.YlG8 F). Qed.
Definition decoder_rows:=[(strlit "ws_account_leaf",leaf_new);(strlit "trie_lookup",lookup_new);(strlit "rlp_list_count",count_new);(strlit "rlp_item",item_new);(strlit "rlp_decode_fully",fully_new)].
Definition more_extras:=List.app extras decoder_rows.
Definition exit_given:=List.app more_extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
 
Definition fast_fee_of:=match grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yi guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:YfY(grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yi guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:Ydi:=(strlit "ws_get_account_optional",([top],fast_fee)).
Eval vm_compute in(leaf_new,fast_fee).
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma decoder_given:List.Forall(YbU root start)decoder_rows.
Proof.
unfold decoder_rows;repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- refine(YgH root start "ws_account_leaf" _ leaf_new _(Ye1 _ _ _ _(leaf_new_price F)));vm_compute;reflexivity.
- refine(YgH root start "trie_lookup" _ lookup_new _(Ye1 _ _ _ _(QdYN.trie_lookup_work F)));vm_compute;reflexivity.
- refine(YgH root start "rlp_list_count" _ count_new _(Ye1 _ _ _ _(Qdaj.count_price F)));vm_compute;reflexivity.
- refine(YgH root start "rlp_item" _ item_new _(Ye1 _ _ _ _(Qdaj.item_price F)));vm_compute;reflexivity.
- refine(YgH root start "rlp_decode_fully" _ fully_new _(Ye1 _ _ _ _(Qdaj.decode_price F)));vm_compute;reflexivity.
Qed.
Lemma more_given:List.Forall(YbU root start)extras ->List.Forall(YbU root start)more_extras.
Proof. intro G;unfold more_extras;apply List.Forall_app;split;[exact G|exact decoder_given]. Qed.
Hypothesis Given:List.Forall(YbU root start)more_extras.
Lemma ws_holds:YdS lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yi guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start)100%nat _[]_ s(Ygv _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
End Rows.
End Qdb8.
Module Qdb9.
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
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb Qy2 QT Qaw QZ Qay Qap QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qac QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaK QPF QP5 QdaL QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QLt QBj QCv QSj QdaH QdaI QyP QdaM.
Import Q1E.
Import panSem.
Import panProps.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb Qad QbI QTs QSz.
Import List.
Import words alignment.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc QLt QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdaH QdaN QdaI QdaK QdaQ Q0p QdaR QdaS QdaL Q1R QdaO.
Import QdaM QdaT QdaK QdaO Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QTN Qrc QvG QdaV.
Import QdaW.
Import QdaV QdSb QdSc QdaX Qdak Qdal.
Import Qrc QvG QOO Qdal.
Import QdaH Qdb7 Qdb8.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition later_names:=List.filter(fun a=>negb(YgP(fst a) (strlit "decode_witness_to_mpt")))late_names.
Definition to_row:Ydi:=(Qdan.to_name,([top;top],Qdan.to_fee)).
Definition few_paid T X:=Yii lean_rate T X 200 late_names(ws_row::Yii lean_rate T X 200 tab_names[YhP few_pre;decode_row]).
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)more_extras.
Hypothesis Pre:YdS lean_rate root start(YhP few_pre).
Hypothesis Hot:Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers).
Lemma few_paid_hold:List.Forall(YdS lean_rate root start) (few_paid(op_rows more_extras)op_loops).
Proof.
unfold few_paid;apply Ysc;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact(ws_holds root start Given)|]].
apply Ysc;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact(decode_holds root start Hot)|constructor]]].
Qed.
End Paid.
Definition low_base T X P:=fold_live lean_rate T X P 200 later_names(to_row::ws_row::Ylb lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition low_mid T X P:=fold_live lean_rate T X P 200 Y8o(low_base T X P).
Definition low_high T X P:=fold_live lean_rate T X P 200 YTp(low_mid T X P).
Definition low_exit T X P:=fold_live lean_rate T X P 200 Y3c(low_base T X P).
Definition low_arm T X P R a:=lwalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Local Opaque evaluate Yh guestAst source_work fixed fixed_rows sharp_rows known Yc7 walk awalk lwalk fold_live op_rows op_loops Yii Ylb grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)more_extras.
Hypothesis Pre:YdS lean_rate root start(YhP few_pre).
Hypothesis Hot:Yea QdaA.witness_rate root start(QkE.Ycn QdaD.hot_layers).
Lemma low_base_hold P:List.Forall(YbU root start)P ->List.Forall(Ydd lean_rate root start) (low_base(op_rows P)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof(few_paid_hold root start Given Pre Hot)as Q.
unfold low_base;apply fold_live_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(Qdan.decode_alive root start Hot)|constructor;[exact(Y6e _ _ _ _(ws_holds root start Given))|]]].
apply YlAU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(Y6e _ _ _)Q).
Qed.
Lemma low_mid_hold:List.Forall(Ydd lean_rate root start) (low_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_base_hold more_extras Given)]. Qed.
Lemma low_high_hold:List.Forall(Ydd lean_rate root start) (low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_high;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
End Alive.
End Qdb9.
Module Q9g.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP QjJ QtT QaU QmI QdSO QdSN QdSP QvB Qdy QaI Qas Qrc QvG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Fixpoint loose(p:prog 64):bool:=match p with|panLang.Break|panLang.Continue=>true|Dec _ _ _ q=>loose q|Seq a b|If _ a b=>loose a||loose b|DecCall _ _ _ _ q=>loose q|panLang.Call(Some(_,Some _))_ _|ShMemLoad _ _ _ _|ShMemStore _ _ _=>true|_=>false end.
Fixpoint settles(p:prog 64):bool:=match p with|panLang.Return _|Raise _ _=>true|Dec _ _ _ q|DecCall _ _ _ _ q=>settles q|Seq a b=>settles a||settles b|If _ a b=>settles a&&settles b|_=>false end.
Ltac crack E:=repeat lazymatch type of E with(match ?x with _=>_ end)=_=>destruct x eqn:? end.
Lemma YlN6 {F} p:loose p=false ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->r<>Some panSem.Break/\r<>Some panSem.Continue.
Proof.
induction p;cbn[loose];intros L st t r E;try discriminate L.
all:try solve[split;intros ->;first[exact(while_not_break _ _ _ _ E)|exact(Yarw _ _ _ _ E)]].
all:try(apply orb_false_iff in L as[L1 L2]).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:crack E;try solve[eauto];try solve[injection E as<- <-;first[split;discriminate|eauto]].
all:try discriminate L.
Qed.
Lemma YlN7 {F} p:settles p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;cbn[settles];intros L st t E;try discriminate L.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try(apply andb_true_iff in L as[L1 L2]);try(apply orb_true_iff in L as[L|L]).
all:crack E;try discriminate E;try solve[eapply IHp;eauto];try solve[eapply IHp1;eauto];try solve[eapply IHp2;eauto];try solve[injection E as ->_;eapply IHp;eauto].
Qed.
Definition set_body:=Yi guestFn_htab_set.
Example set_shape:loose set_body=false/\settles set_body=true/\List.forallb(fun n=>Yl6x n<=?60718)[20;28;32;52;60]=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YwJ:N:=60718.
Lemma YlN8 {F}(s t:state 64 F)r:code s=Yh ->evaluate(set_body,s)=(r,t) ->alive r=true ->exists v,r=Some(panSem.Return v).
Proof.
intros Code E A;destruct set_shape as(L&St&_).
destruct(YlN6 _ L _ _ _ E)as[Nb Nc];pose proof(YlN7 _ St s t)as Nn.
apply(YcNj s t r Code E);destruct r as[[]|];cbn in*;try exact I;try discriminate A;try contradiction;try congruence.
match type of A with YgP ?a ?b=true=>destruct(Yey a b);[assumption|discriminate A]end.
Qed.
Theorem YlN9 {F} C(s:state 64 F)hp r value:12<=C ->YLr s hp r ->has_heap s ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->YeR C s set_body YwJ.
Proof.
intros Rate Rd Hp V o t k E Nt W A.
pose proof Rd as(M&_&_&_&Inst).
destruct(YlN8 s t o(proj1 M)E A)as[v ->].
split;[|exact(proj2(YgT set_body s t _ ltac:(vm_compute;reflexivity)M Hp E eq_refl))].
pose proof(Yl72 s t hp r value v k C Rd V Rate E W)as Credit.
assert(Size:Yl6x(Yau r)<=YwJ).
{ destruct set_shape as(_&_&Fees);cbn[List.forallb]in Fees;rewrite !andb_true_iff in Fees;destruct Fees as(F1&F2&F3&F4&F5&_);apply N.leb_le in F1,F2,F3,F4,F5.
assert(Width:YkF(Yau r))by exact(proj1(proj2 Inst)).
destruct Width as[[->|[->|[->| ->]]]| ->];unfold YwJ;assumption. }
lia.
Qed.
End Q9g.
Module QdbA.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP Qrc.
Import QdSb QdSc.
Import words.
Import panSem.
Import panProps.
Import QaZ QU QT QbM Qsz QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE QMg QJl QKj QyA QL1 QoQ QeP QoP.
Import QLa Qfi Qoe QoA QLk Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb Qad QbI QTs QSz.
Import List.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh.
Import Qbb Qy2 QT Qaw Qay QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ QbJ.
Import Qqk QU QaC QbZ Qxp Qa0 QB5 QZ7 QC4 Q0g QZU QDF QDS QAN QBC Q07 Q0R QZz QVd Q08 Q09.
Import QdaZ QPF QP5 Qdaa QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdTN QdaY QyP Qdab QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QdTN QdUB QdaY QdaZ Qdad Q0p Qdae Qdaf Qdaa Q1R Qdac.
Import Qdab Qdag QdaZ Qdac Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QTN Qrc QvG Qdai.
Import Qrc.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition none_called(f:funname):bool:=false.
Section Code.
Variable names:list mlstring.
Definition listed f:bool:=List.existsb(fun g=>YgP f g)names.
Fixpoint quiet(p:prog 64):bool:=match p with|Seq a b|If _ a b=>quiet a&&quiet b|While _ a|Dec _ _ _ a=>quiet a|DecCall _ _ f _ a=>listed f&&quiet a|panLang.Call(Some(_,Some(_,(_,h))))f _=>listed f&&quiet h|panLang.Call _ f _=>listed f|panLang.Break|panLang.Continue=>true|_=>QaAT.avoids_exception evm_tag none_called p end.
End Code.
Fixpoint callees(p:prog 64):list mlstring:=match p with|Seq a b|If _ a b=>List.app(callees a) (callees b)
|While _ a|Dec _ _ _ a=>callees a|DecCall _ _ f _ a=>f::callees a|panLang.Call(Some(_,Some(_,(_,h))))f _=>f::callees h|panLang.Call _ f _=>[f]
|_=>[]end.
Fixpoint gather n(seen todo:list mlstring):list mlstring:=match n with O=>seen|S n=>match todo with[]=>seen|f::r=>if listed seen f then gather n seen r else
gather n(f::seen) (match FLOOKUP Yh f with Some(_,(b,_))=>List.app(callees b)r|None=>r end)end end.
Definition quiet_of:=gather 2000[] [strlit "htab_set";strlit "htab_item";strlit "htab_del"].
Definition table_names:=Eval vm_compute in quiet_of.
Definition loud:=List.filter(fun f=>match FLOOKUP Yh f with Some(_,(b,_))=>negb(quiet table_names b)|None=>true end)table_names.
Eval vm_compute in(List.length table_names,loud).
Lemma quiet_checked:List.forallb(fun f=>match FLOOKUP Yh f with Some(_,(b,_))=>quiet table_names b|None=>true end)table_names=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yh table_names evm_tag.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma listed_quiet f ps b sh:listed table_names f=true ->FLOOKUP Yh f=Some(ps,(b,sh)) ->quiet table_names b=true.
Proof.
intros L D;apply List.existsb_exists in L as(g&Ig&Q);destruct(Yey f g)as[<-|];[|discriminate Q].
pose proof(proj1(List.forallb_forall _ _)quiet_checked f Ig)as X;cbv beta in X;rewrite D in X;exact X.
Qed.
Lemma looked f(vs:list(panSem.v 64))b ls rt:listed table_names f=true ->lookup_code Yh f vs=Some(b,(ls,rt)) ->quiet table_names b=true.
Proof.
intros L D;unfold lookup_code in D;destruct(FLOOKUP Yh f)as[[ps[q sh]]|]eqn:E;[|discriminate D];destruct(andb _ _);[|discriminate D];injection D as<- _ _.
exact(listed_quiet _ _ _ _ L E).
Qed.
Lemma leaf_quiet p s t v:QaAT.avoids_exception evm_tag none_called p=true ->mapped s ->evaluate(p,s)<>(Some(Exception evm_tag v),t).
Proof. intros Q M;refine(@QaAT.YLE evm_tag none_called _ F p Q s t v(proj1 M));intros F0 f0 vs0 b0 ls0 rt0 X _;discriminate X. Qed.
Theorem quiet_ok n:forall p s t v,clock s<=n ->mapped s ->quiet table_names p=true ->evaluate(p,s)=(Some(Exception evm_tag v),t) ->False.
Proof.
induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intro p;induction p as[|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s t w Ck M Q E;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E];try solve[exact(leaf_quiet _ s t w Q M E)];cbn[quiet]in Q.
-   rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:R;injection E as ->_;refine(IHp _ _ _ _ _ Q R);[exact Ck|exact M].
-   apply andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:R.
+injection E as ->_;exact(IHp1 _ _ _ Ck M A R).
+pose proof(evaluate_clock _ _ _ _ R)as Lk;refine(IHp2 u t w ltac:(lia) (YQ _ _ _ _ R M)B E).
-   apply andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[exact(IHp1 _ _ _ Ck M A E)|exact(IHp2 _ _ _ Ck M B E)].
-   pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(dec_clock s))with(clock s-1)in Lk.
pose proof(YQ _ _ _ _ R(M:mapped(dec_clock s)))as Mu.
assert(Again:evaluate(While e p,u)=(Some(Exception evm_tag w),t) ->False)by(intro X;exact(IHn(clock u)ltac:(lia) (While e p)u t w ltac:(lia)Mu Q X)).
destruct o as[[]|];try discriminate E;try exact(Again E).
injection E as -> ->_;exact(IHn(clock s-1)ltac:(lia)p(dec_clock s)u w(N.le_refl _)M Q R).
-  
assert(Lf:listed table_names f=true)by(destruct o as[[? [[? [? ?]]|]]|];[apply andb_true_iff in Q;exact(proj1 Q)|exact Q|exact Q]).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(set_locals ls(dec_clock s)))with(clock s-1)in Lk.
pose proof(YQ _ _ _ _ R(M:mapped(set_locals ls(dec_clock s))))as Mu.
pose proof(fun x y z=>IHn(clock s-1)ltac:(lia)b(set_locals ls(dec_clock s))x y z M(looked _ _ _ _ _ Lf L))as Sub.
destruct o0 as[[]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];destruct o as[[[[k x]|]h]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
+destruct o as[[d[[tag[x h]]|]]|].
*destruct(bool_decide(_=tag))eqn:Tg in E.
-- destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
apply andb_true_iff in Q as[_ Qh].
lazymatch type of E with evaluate(_,?en)=_=>exact(IHn(clock u)ltac:(lia)h en t w(N.le_refl _)Mu Qh E)end.
-- injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
*injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
*injection E as -> ->_;exact(Sub _ _(N.le_refl _)R).
-   apply andb_true_iff in Q as[Lf Qp];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(N.eqb_spec(clock s)0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u]eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock(set_locals ls(dec_clock s)))with(clock s-1)in Lk.
pose proof(YQ _ _ _ _ R(M:mapped(set_locals ls(dec_clock s))))as Mu.
destruct o0 as[[]|];try discriminate E.
+destruct(andb _ _)in E;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:T;injection E as ->_;refine(IHp _ _ _ _ _ Qp T);[|exact Mu].
cbn[set_var set_locals clock];lia.
+injection E as -> ->_;exact(IHn(clock s-1)ltac:(lia)b(set_locals ls(dec_clock s))u _(N.le_refl _)M(looked _ _ _ _ _ Lf L)R).
Qed.
Theorem called_quiet f ps b sh s t v:listed table_names f=true ->FLOOKUP Yh f=Some(ps,(b,sh)) ->mapped s ->evaluate(b,s)=(Some(Exception evm_tag v),t) ->False.
Proof. intros L D M E;exact(quiet_ok(clock s)b s t v(N.le_refl _)M(listed_quiet _ _ _ _ L D)E). Qed.
End Sound.
End QdbA.
Module QdbB.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT Qec QJk Qsw Qa1 QaY Qdf Qa34 QAQ Qbc QwP Qvk Qa35 Qdi QdO Qae QaH Qaw QaG QaO Qac QZv Qph Qad Qak QgQ QY Qa37 Qou Qa0B QbM Ql2 Qgu QcS QMB Qef QiO Qxa QuW QlC QeP QnU Qa38 QdI Qeo Qpm QgA Qa0 QcJ Qap Qmf Qbb Qgy QZ QcY Qa5 Qih Qa2z Qa3F Qos QgZ Qa2x.
Import words alignment.
Import extra.
Import list.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP QjJ QtT QaU QdSN QdSP QvB Qdy QaI Qas Qrc QvG.
Import QdVK QdSO Qa3F QcQ Qfh Q9g QdbA QmI.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh source_work.
 
Definition YlNA:prog 64:=match Yi guestFn_htab_get with DecCall _ _ _ _(Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ p)))))=>p|_=>panLang.Skip end.
Definition YlNB:prog 64:=match Yi guestFn_htab_get with DecCall _ _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition YlNC:prog 64:=Dec(strlit "klen")One(YeB 0) (Dec(strlit "stride")One(YeB 8) (Dec(strlit "keys")One(YeB 32)
(DecCall(strlit "eq")One(strlit "memeq") [Yok;Var Local(strlit "key");Var Local(strlit "klen")]YlNA))).
Definition get_tail:prog 64:=Seq(If no_leaf YlNB panLang.Skip)YlNC.
Lemma YlND:Yi guestFn_htab_get=DecCall(strlit "leaf")One(strlit "htab_find_leaf") [Var Local(strlit "t");Var Local(strlit "key")]get_tail.
Proof. reflexivity. Qed.
Definition YlNE:N:=Eval vm_compute in match YdL YvH YlNA with Some n=>n|None=>0 end.
Definition YlNF:N:=Eval vm_compute in match YdL YvH(If no_leaf YlNB panLang.Skip)with Some n=>n|None=>0 end.
Lemma YlNG:YdL YvH YlNA=Some YlNE/\YdL YvH(If no_leaf YlNB panLang.Skip)=Some YlNF.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YlNH {F} (s t:state 64 F)tab size ret k price:mapped s ->Ya s(strlit "t")tab ->Yan s tab 0(n2w size) ->size+32<dimword 64 ->YZb size=Some price ->evaluate(YlNC,s)=(Some(panSem.Return ret),t) ->source_work YI YlNC s=Some k ->k<=23+YlNE+price.
Proof.
intros M T(D&Len)Fit P E W.
destruct(YaaJ _ _ _ _ _ _ _ _ E W)as(v&a&j&Read&Run&J& ->).
rewrite(Ydj _ _ _ _ T D Len)in Read;injection Read as<-.
destruct(YaaJ _ _ _ _ _ _ _ _ Run J)as(stride&b&h&_&Body&H& ->).
destruct(YaaJ _ _ _ _ _ _ _ _ Body H)as(keys&c&g&_&End&G& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Size:eval pre(Var Local(strlit "klen"))=Some(ValWord(n2w size)))by(unfold pre;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YaZE _ _ _ _ _ _ _ _ _ End G)as(vs&fn&ls&sh&rv&z&fin&n&m&Args&L&Call&Cost&Last&LastCost& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;destruct(eval pre Yok),(eval pre(Var Local(strlit "key")));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yi guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code pre)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YaZl st size price n P eq_refl Fit Cost)as Cmp;pose proof(YQ _ st _ _ Call(M:mapped st))as Map end.
lazymatch type of Last with evaluate(_,?st)=_=>pose proof(Ye8 _ Yza _ _(proj1 YlNG)st _ _ _ Map Last ltac:(discriminate)LastCost)as Tl end.
change(5+(5+(5+(8+(n+m))))<=23+YlNE+price);lia.
Qed.
Lemma seq_split {F} p q(s t:state 64 F)ret k:evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->source_work YI(Seq p q)s=Some k ->
(exists a,evaluate(p,s)=(Some(panSem.Return ret),t) /\source_work YI p s=Some a/\k=1+a) \/
(exists u a b,evaluate(p,s)=(None,u) /\source_work YI p s=Some a/\evaluate(q,u)=(Some(panSem.Return ret),t) /\source_work YI q u=Some b/\k=1+(a+b)).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(evaluate(p,s))as[[r|]u]eqn:Q.
- injection E as -> ->;rewrite<-Ya7 in W;destruct(YaL YI p s)as(a&A);rewrite A in W;injection W as<-.
left;exists a;split;[reflexivity|split;[exact A|reflexivity]].
- rewrite<-!Ya7 in W;destruct(YaL YI p s)as(a&A),(YaL YI q u)as(b&B);rewrite A,B in W;injection W as<-.
right;exists u,a,b;repeat split;assumption.
Qed.
Lemma if_skip_none {F} e v(s u:state 64 F):evaluate(If e(panLang.Return v)panLang.Skip,s)=(None,u) ->u=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|congruence].
destruct(eval s v);[destruct(_<=?_)in E|];discriminate E.
Qed.
Lemma YlNI:exists v,YlNB=panLang.Return v.
Proof. eexists;reflexivity. Qed.
Lemma YlNJ {F} (s t:state 64 F)tab size ret k price:mapped s ->Ya s(strlit "t")tab ->Yan s tab 0(n2w size) ->size+32<dimword 64 ->YZb size=Some price ->evaluate(get_tail,s)=(Some(panSem.Return ret),t) ->source_work YI get_tail s=Some k ->k<=24+YlNF+YlNE+price.
Proof.
intros M T L Fit P E W;unfold get_tail in E,W.
destruct(seq_split _ _ _ _ _ _ E W)as[(a&Q&A& ->)|(u&a&j&Q&A&R&J& ->)].
- pose proof(Ye8 _ Yza _ _(proj2 YlNG)s _ _ _ M Q ltac:(discriminate)A)as B;lia.
- pose proof(Ye8 _ Yza _ _(proj2 YlNG)s _ _ _ M Q ltac:(discriminate)A)as B.
destruct YlNI as(v&Sh);rewrite Sh in Q;pose proof(if_skip_none _ _ _ _ Q)as ->.
pose proof(YlNH s t tab size ret j price M T L Fit P R J);lia.
Qed.
Definition YlNK size root:=option_map(fun p=>3+YNS root(size*8)+(24+YlNF+YlNE+p)) (YZb size).
Theorem YlNL {F} (s t:state 64 F)tab nodes root live tag size ret k price:mapped s ->Ya s(strlit "t")tab ->Yan s tab 0(n2w size) ->Yan s tab 40 nodes ->Yan s tab 56 root ->
(root<>n2w 0 ->Yq8 s nodes(n2w size*n2w 8)%w live tag/\ live root) ->size+32<dimword 64 ->YlNK size root=Some price ->evaluate(Yi guestFn_htab_get,s)=(Some(panSem.Return ret),t) ->source_work YI(Yi guestFn_htab_get)s=Some k ->k<=price.
Proof.
intros M T Len Nodes Root Tree Fit Quote E W;unfold YlNK in Quote;destruct(YZb size)as[p|]eqn:P;try discriminate Quote.
change(Some(3+YNS root(size*8)+(24+YlNF+YlNE+p))=Some price)in Quote.
rewrite YlND in E,W;destruct(YaZE _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&sh&rv&z&fin&j&h&Args&L&Call&J&Tail&H& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;destruct(FLOOKUP(locals s)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=YNS root(size*8)).
{ eapply(YaYj entry tab(n2w size)nodes root live tag(size*8)M eq_refl);[| | |exact Call|discriminate|exact J].
- intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];assumption.
- exact Tree.
- rewrite w2n_n2w,N.mod_small by lia;lia. }
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Eq:cont=set_clock(clock cont) (set_var(strlit "leaf")rv s))by(apply YaXv;[reflexivity|exact Frame]).
assert(T0:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof(YlNJ cont fin tab size ret h p(YQ _ entry _ _ Call M)T0 ltac:(rewrite Eq;exact Len)Fit P Tail H).
change(3+(j+h)<=price);assert(price=3+YNS root(size*8)+(24+YlNF+YlNE+p))by congruence;lia.
Qed.
Definition get_60:N:=Eval vm_compute in match YlNK 60(n2w 1)with Some p=>p|None=>0 end.
Lemma YlNM size(root:word 64):(size=20 \/size=28 \/size=32 \/size=52 \/size=60) ->exists p,YlNK size root=Some p/\p<=get_60.
Proof.
intro Width;unfold YlNK,YNS,YaYh;destruct(bool_decide(root=n2w 0));destruct Width as[->|[->|[->|[->| ->]]]];vm_compute;eexists;(split;[reflexivity|discriminate]).
Qed.
Example get_body_shape:loose(Yi guestFn_htab_get)=false/\settles(Yi guestFn_htab_get)=true/\quiet table_names(Yi guestFn_htab_get)=true/\
QeO.floor_ok(Yi guestFn_htab_get)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yhqm {F}(s t:state 64 F)r:mapped s ->evaluate(Yi guestFn_htab_get,s)=(r,t) ->alive r=true ->exists v,r=Some(panSem.Return v).
Proof.
intros M E A;destruct get_body_shape as(L&St&Q&_).
destruct(YlN6 _ L _ _ _ E)as[Nb Nc];pose proof(YlN7 _ St s t)as Nn.
destruct r as[[]|];cbn in A;try discriminate A;try contradiction;try congruence;try(eexists;reflexivity).
match type of A with YgP ?a ?b=true=>destruct(Yey a b)as[->|];[|discriminate A]end.
destruct(quiet_ok(clock s)_ s t _(N.le_refl _)M Q E).
Qed.
Theorem YlNN {F} C(s:state 64 F)hp r:YLr s hp r ->has_heap s ->YeR C s(Yi guestFn_htab_get)get_60.
Proof.
intros Rd Hp o t k E Nt W A.
pose proof Rd as(M&T&_&_& (_&Width&_&Data)).
destruct(Yhqm s t o M E A)as[v ->].
destruct(YgT _ s t _(proj2(proj2(proj2 get_body_shape)))M Hp E eq_refl)as[Room Ht];split;[|exact Ht].
destruct Data as(_&_&_&_&_&pos&next&live&slots&Lay&Head&_&_&_&_&Shape).
pose proof Lay as(_&_&_&_&_&Len&_&_&Nodes&_).
assert(Sizes:Yau r=20 \/Yau r=28 \/Yau r=32 \/Yau r=52 \/Yau r=60)by(unfold YkF in Width;tauto).
assert(Le:k<=get_60).
{ assert(Fit:Yau r+32<dimword 64)by(destruct Sizes as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct Shape as[(_&Empty&_)|(_&root&tag& (Index&_))].
- destruct(YlNM(Yau r) (n2w 0)Sizes)as(p&Q&Lp);refine(N.le_trans _ _ _ _ Lp).
refine(YlNL s t _ _(n2w 0)live(fun x=>x)_ v k p M T Len Nodes _ _ Fit Q E W);[|intro Z;contradiction].
split;[|exact Empty].
destruct Lay as(_&_&_&_&_&_&_&_&_&_&S48).
pose proof(proj1 S48)as D48;pose proof(proj1(Head 64 next ltac:(cbn;auto)))as D64;rewrite(proj2 M)in*;exact(YlBv _ D48 D64).
- destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
destruct(YlNM(Yau r)root Sizes)as(p&Q&Lp);refine(N.le_trans _ _ _ _ Lp).
exact(YlNL s t _ _ root live tag _ v k p M T Len Nodes Root(fun _=>conj Tree Top)Fit Q E W). }
pose proof(N.mul_le_mono_l _ _ C Room);lia.
Qed.
Print get_60.
End QdbB.
Module Qtp.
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
Import Qeb QaB Qcy Qar QT QU QQ Qn5 QML Qab QiQ QJ Qgl Qac QnS QaI QN QaQ QbZZ.
Import words alignment.
Import list.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq Qfg QeO QFS QJ Qaa Qcs Qco QbL Qax QbH Qag QaS.
Import alist.
Import Qn2.
Import QyP QtT QaU QdSO QdSN QdSP QvB Qdy QaI Qas Qrc QvG QoX QaH QfS Qcp QY Qae Q9g Qaj8 QXo QaW QYk Qbd Qbq QOO QmI Qn2 QjJ.
Import SourceSemantics.
Import Qsw Qad Qec Qam QuP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Section Read.
Context {F:Type}.
Variable C:N.
Hypothesis Rate:12<=C.
Variables(root:prog 64)(start:state 64 F).
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first key:word 64.
Definition marks(stage:option bool)(x:state 64 F):Prop:=Yao x bs pl rows n bo arr tx log builder msg fence first/\
match stage with Some b=>account_key_phase b x tx key \/Ye6 x tx 8 20 key|None=>True end/\Ya x(strlit "addr")key.
Lemma marks_frame i(s t:state 64 F):marks i s ->Yl t=Yl s ->Ya t(strlit "addr")key ->marks i t.
Proof.
intros(R&K&_)E A;split;[exact(Ycm s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[|exact A].
destruct i as[b|];[|exact I].
destruct K as[K|K];[left;exact(Qaj8.account_key_phase_frame b s t tx key E K)|right;exact(YnK s t tx 8 20 key E K)].
Qed.
 
Definition YlNO(s:state 64 F)base off:Prop:=exists hp row,Yo s hp/\w2n hp<=w2n Yz/\Yan s base off(Yx row) /\Ybd s hp row.
Lemma YlNP(s:state 64 F):Yao s bs pl rows n bo arr tx log builder msg fence first ->YlNO s tx 8/\YlNO s bs 72.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts0&Block&Tx&Warm&Group&Unique&Bounds).
split.
- destruct(Ybn _ _ _ _(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
- destruct(Ybn _ _ _ _ YaF Block ltac:(apply List.in_or_app;right;now left))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
Qed.
Definition mark_at(nm:string)off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[YcPb(strlit nm)off;Var Local(strlit "addr");panLang.Const(n2w 1)].
Lemma mark_alive nm base off(s:state 64 F):FLOOKUP(globals s)(strlit nm)=Some(ValWord base) ->YlNO s base off ->Ya s(strlit "addr")key ->mapped s ->has_heap s ->YeR C s(mark_at nm off) (YI(mark_at nm off)+(YwJ+0)).
Proof.
intros G(hp&row&Ptr&Lim&Slot&Ready)A M H.
apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
intros body ls rt(vs&Args&L&Z).
pose proof(YcPc s(strlit nm)base off _ G Slot)as Loaded.
cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args.
change(eval s(panLang.Const(n2w 1)))with(Some(ValWord(n2w 1:word 64)))in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yl en=Yl s)by reflexivity.
refine(YlN9 C en hp row(Word(n2w 1))Rate _ H _);[|reflexivity].
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(YBu s en hp row E Ready).
Qed.
Variables(T:mlstring ->list rng ->option(N*rng))(X:renv ->exp 64 ->prog 64 ->option N)(P R:list Ydi).
Hypothesis Ts:forall f args out,T f args=Some out ->YA1 root start f args out.
Hypothesis Xs:YG5 root start X.
Hypothesis Ps:List.Forall(YdS C root start)P.
Hypothesis Rs:List.Forall(Ydd C root start)R.
Lemma walk_alive p j(s:state 64 F):lwalk C T X P R 200[]p=Some j ->reached root start p s ->mapped s ->has_heap s ->YeR C s p j.
Proof. intros Q Re M H;exact(lwalk_ok C T X P R root start Ts Xs Ps Rs 200%nat p[]j s Q Re M H(knows_none F s)). Qed.
Lemma YlNQ i(s:state 64 F):marks i s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx).
Proof. intros((hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts0&_) &_);exact(conj Bs Ts0). Qed.
 
Definition YlNR(d:bool):word 64:=if d then tx else bs.
Definition YlNS(d:bool):=if d then "ts" else "bs".
Definition YD0(d:bool):list(exp 64):=[YcPb(strlit(YlNS d))16;Var Local(strlit "addr")].
Lemma YlNT(d:bool) (s:state 64 F):Yao s bs pl rows n bo arr tx log builder msg fence first ->YlNO s(YlNR d)16.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts0&Block&Tx&Warm&Group&Unique&Bounds).
destruct d;cbn[YlNR].
- destruct(Ybn _ _ _ _(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
- destruct(Ybn _ _ _ _(Build_record_table 16 20 24 128)Block ltac:(apply List.in_or_app;left;unfold block_rows;cbn[List.In];auto 8))as(pre&item&post&Eq& (Slot&_)).
exists hp,item;split;[exact H|split;[exact Limit|split;[exact Slot|]]].
apply(proj1 Group);rewrite Eq;repeat rewrite in_app_iff;cbn[List.In];tauto.
Qed.
Local Abbreviation get_fee:=QdbB.get_60.
Lemma YlNU i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(YD0 d)q)s ->mapped s ->has_heap s ->
(forall en,marks i en ->reached root start q en ->mapped en ->has_heap en ->YeR C en q b) ->YeR C s(DecCall(strlit "w")sh(strlit "htab_get")(YD0 d)q)(YI(DecCall(strlit "w")sh(strlit "htab_get")(YD0 d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply YLC;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlNT d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(YlNS d))=Some(ValWord(YlNR d)))by(destruct(YlNQ i s K);destruct d;assumption).
pose proof(YcPc s(strlit(YlNS d)) (YlNR d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold YD0 in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yl en=Yl s)by reflexivity.
refine(QdbB.YlNN C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(YBu s en hp row E Ready).
- intros en Cr Me He Keep;refine(Q en _(reached_child _ _ _ _ _ _ At Cr)Me He).
assert(A:Ya en(strlit "addr")key)by(unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K))).
refine(marks_frame i s en K _ A).
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yi guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(Yx2 st u v(proj1 M)E)end.
Qed.
Lemma skip_none e r(s u:state 64 F):evaluate(If e(panLang.Return r)panLang.Skip,s)=(None,u) ->u=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|congruence].
destruct(eval s r);[destruct(_<=?_)in E|];discriminate E.
Qed.
Definition after(b:bool):option bool:=if b then Some false else None.
Lemma YlNV b(s u:state 64 F):marks(Some b)s ->mapped s ->evaluate(mark_at "ts" 8,s)=(None,u) ->marks(after b)u.
Proof.
intros(Rm&K&A)M E;change(mark_at "ts" 8)with(YdZ 8 "addr")in E.
pose proof(YDM s u key A E)as Au.
destruct K as[K|K].
- destruct(Qaj8.account_mark_step b s u bs pl rows n bo arr tx log builder msg fence first key Rm K M A E)as(Ru&Next).
exact(conj Ru(conj(match b as b0 return(b0=true ->account_key_phase false u tx key) ->match after b0 with Some b1=>account_key_phase b1 u tx key \/Ye6 u tx 8 20 key|None=>True end with true=>fun N0=>or_introl(N0 eq_refl)|false=>fun _=>I end Next)Au)).
- destruct(Yg9Q s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Rm K A E)as(Ru&Ku).
exact(conj Ru(conj(match b as b0 return match after b0 with Some b1=>account_key_phase b1 u tx key \/Ye6 u tx 8 20 key|None=>True end with true=>or_intror Ku|false=>I end)Au)).
Qed.
Definition mark_fee:N:=YI(mark_at "ts" 8)+(YwJ+0).
Lemma YlNW i(s:state 64 F):marks i s ->mapped s ->has_heap s ->YeR C s(mark_at "ts" 8)mark_fee.
Proof. intros K M H;exact(mark_alive "ts" tx 8 s(proj2(YlNQ i s K))(proj1(YlNP s(proj1 K)))(proj2(proj2 K))M H). Qed.
 
Definition YlNX:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition record_body:prog 64:=Seq(mark_at "bs" 72)YlNX.
Definition record_call:prog 64:=panLang.Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")].
Variable zero_fee:N.
Hypothesis Zero:lwalk C T X P R 200[]YlNX=Some zero_fee.
Definition YlNY:N:=YI record_call+(1+(YI(mark_at "bs" 72)+(YwJ+0)+zero_fee)+0).
Lemma one_argument f body0(s:state 64 F)body ls rt:FLOOKUP Yh f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros D M A(vs&Args&L&_);cbn[OPT_MMAP]in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite D in L;destruct body0 as[b0 sh0];destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma YlNZ i(s:state 64 F):marks i s ->reached root start record_call s ->mapped s ->has_heap s ->YeR C s record_call YlNY.
Proof.
intros K At M H;apply alive_call;[exact M| |reflexivity|discriminate|discriminate].
intros body ls rt En.
destruct(one_argument(strlit "record_pre_state_read") (record_body,One)s body ls rt ltac:(vm_compute;reflexivity)M(proj2(proj2 K))En)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ En))as Rb;cbn[fst]in Eb;subst body.
set(en:=set_locals ls(dec_clock s))in*.
assert(Kn:marks i en)by exact(marks_frame i s en K eq_refl A).
apply Ysa;[exact(mark_alive "bs" bs 72 en(proj1(YlNQ i en Kn))(proj2(YlNP en(proj1 Kn)))A M H)|].
intros u E Hu;exact(walk_alive _ _ u Zero(reached_child _ _ _ _ _ _ Rb(seq_right_run _ _ _ _ E))(YQ _ _ _ _ E M)Hu).
Qed.
 
Definition YNL:prog 64:=match Yi guestFn_get_pre_state_account_optional with Seq _(DecCall _ _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Definition block_index:list(exp 64):=match Yi guestFn_get_pre_state_account_optional with Seq _(DecCall _ _ _ a _)=>a|_=>[]end.
Definition YlNa:list(exp 64):=match Yi guestFn_get_account_optional with Seq _(DecCall _ _ _ a _)=>a|_=>[]end.
Definition pair_shape:shape:=Comb[One;One].
Definition Yni:prog 64:=DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))).
Definition YlNb:prog 64:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))).
Definition YlNc:prog 64:=Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")block_index(Seq YNL(Seq record_call Yni))).
Definition YlNd:prog 64:=Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")YlNa(Seq YNL YlNb)).
Example read_shapes:YlNc=Yi guestFn_get_pre_state_account_optional/\YlNd=Yi guestFn_get_account_optional/\
block_index=YD0 false/\YlNa=YD0 true/\exists e r,YNL=If e(panLang.Return r)panLang.Skip.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|do 2 eexists;reflexivity]]]]. Qed.
Variables test_fee witness_fee back_fee:N.
Hypothesis Test:lwalk C T X P R 200[]YNL=Some test_fee.
Hypothesis Witness:lwalk C T X P R 200[]Yni=Some witness_fee.
Hypothesis Back:lwalk C T X P R 200[] (panLang.Return(Var Local(strlit "a")))=Some back_fee.
Definition YlNe:N:=1+(mark_fee+(YI(DecCall(strlit "w")pair_shape(strlit "htab_get")block_index panLang.Skip)+(get_fee+(1+(test_fee+(1+(YlNY+witness_fee))))))).
Definition Yy2:N:=1+(mark_fee+(YI(DecCall(strlit "w")pair_shape(strlit "htab_get")YlNa panLang.Skip)+(get_fee+(1+(test_fee+(YI YlNb+(YlNe+back_fee))))))).
Lemma YlNf i d q b(s:state 64 F):marks(Some i)s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YD0 d) (Seq YNL q)))s ->mapped s ->has_heap s ->
(forall en,marks(after i)en ->reached root start q en ->mapped en ->has_heap en ->YeR C en q b) ->YeR C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YD0 d) (Seq YNL q)))
(1+(mark_fee+(YI(DecCall(strlit "w")pair_shape(strlit "htab_get")(YD0 d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K At M H Q;apply Ysa;[exact(YlNW _ s K M H)|].
intros u E Hu;pose proof(YlNV i s u K M E)as Ku;pose proof(YQ _ _ _ _ E M)as Mu.
refine(YlNU(after i)pair_shape d(Seq YNL q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Ae Me He;apply Ysa;[exact(walk_alive _ _ en Test(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He)|].
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Theorem YlNg(s:state 64 F):marks(Some false)s ->reached root start(Yi guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->YeR C s(Yi guestFn_get_pre_state_account_optional)YlNe.
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K At M H;unfold YlNc in*;rewrite Rg in*.
refine(YlNf false false(Seq record_call Yni)_ s K At M H _).
intros en Ke Ae Me He;apply Ysa;[exact(YlNZ None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He)|].
intros u E Hu;exact(walk_alive _ _ u Witness(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YQ _ _ _ _ E Me)Hu).
Qed.
Theorem YlNh(s:state 64 F):marks(Some true)s ->reached root start(Yi guestFn_get_account_optional)s ->mapped s ->has_heap s ->YeR C s(Yi guestFn_get_account_optional)Yy2.
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K At M H;unfold YlNd in*;rewrite Rg in*.
refine(YlNf true true YlNb _ s K At M H _).
intros en Ke Ae Me He;apply YLC;[exact Me| |].
- intros body ls rt Enter.
destruct(one_argument(strlit "get_pre_state_account_optional") (Yi guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(YlNg _(marks_frame(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive _ _ z Back(reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
End Qtp.
Module Ql0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qais QfI Qbe QaB QY QT QU Qvc QQ QaWS Qab Qac Qah Qaf QJ Qbm QN QdC Qa2b Qae Qbo Qam Qait Qay Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QagO QT QCZ QU QbLr Q7r QaD QQw QaN QQ Qa6 Qab Qe8 QdT Qah Q43 Qaf Qao QJ Qbu Qaa QN QdC Qaz Qbv Qam.
Import QbkN QagP QbLp Qaiv Qaiu Qbo Qae Qad QcR Qfb QaU.
Import alignment.
Import QjF Qac QVL QcXH Q5V QQZ Qdo QaI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjh QbkL QbkM QD4 Qbf3 QSa Qxl QbYf QCu Qb6 Q7J QbkO QKp QEP Qar QT QCZ QU Qan Qaj Qvc Qm5 QaD QgB QQ QbS Qa6 Qfb Qs4 Qn5 Qab Qai Qaf QJ Qb8 Qo6 QWO QcXI QnS Qaa QN QdC QG QmR QcI2 Qaz Qbv Qae Qam QCI QbLq Q1Y Qcl Qdu QaA8 QcP QIW QJz QdT QcR Q3s Qd4S Qug QNg QjK QOj QGq Q0f QN7 Qli QPq Qaj8 Q43 QbLv Qbh Qgl Qbu Qax Qtp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Local Abbreviation optional:=(Yi guestFn_get_account_optional).
Definition YlNi {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e.
Definition Yxx {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->YlNi e.
Definition read_mark(p:prog 64):bool:=Ypk p optional.
Theorem YlNj {F} names allow root(s:state 64 F):forallb(Yws names read_mark allow)(functions guestAst)=true ->excludes_site read_mark allow root=true ->code s=Yh ->
(forall f c x args b ls rt,named names f=true ->reached root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Yxx b(set_locals ls(dec_clock x))) ->Yxx root s.
Proof.
intros Closed Ok C All e At.
destruct(YsZ names read_mark allow Closed root s optional e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Section Move.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation getting:= (strlit "get_account").
Theorem transfer_prefix_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
(forall p args,YN p getting args ->YcF move en R p getting args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall site x,reached move en site x ->Ydcl site=true ->R x.
Proof.
intros M Init Same Heap Carry Read Commit.
intros site x0 Vis Mk;refine(Ydcs en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YddM en pre R M Init Same Read At)as Before.
destruct(YddN en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YQ _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 ProofBatch0157.QGq.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 ProofBatch0157.QGq.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfuw u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdVq u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yz<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YQ _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 ProofBatch0157.QGq.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 ProofBatch0157.QGq.move_writer_decls))L)as ->.
exact(Commit _ y v(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YlNk input ctxt initial k ws item L en lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->Yba start ws ->YtZ log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiO en bs tx msg fence first sender) ->
(YcL bs recipient \/YiO en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yxx move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Yb8 en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall site x,reached move en site x ->Ydcl site=true ->P x).
{
apply(transfer_prefix_any en P M(conj(conj Initial(Yjd en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ych en x y bs tx Snap(Y6x x y bs tx(f_equal fst Same)Domain Byte))].
apply(YiUF bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(YuW x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ych en x y bs tx Snap(YiTe x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yo in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhe x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yxy x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/YiO z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yqv en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yqv en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Yb8 z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(YgUY input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhtQ input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\YeW z bs key \/Ye6 z tx 8 20 key/\Ye6 z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yd6 z bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q7J.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Yf5 z bs tx key Ix Look).
- right;exact(YguE z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ych en z y bs tx(YdX en x z bs tx eq_refl Snap)
(Y7x input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(YiTn input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb
D(fun p u=>YiYM input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ym9 en u move(Yi guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/YiO u bs tx msg fence first key)).
{ destruct(YNd en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yqv en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yqv en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:YoB tx key \/YiO u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgzS u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Yla u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiYL bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ych en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhe u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
intros e At.
destruct(YfvU en e(proj1 M)At)as(site&caller&args&ls&rt&ols&ort&Ac&Here&En&Rd&Eq&Role).
assert(Pc:P caller).
{ destruct Role as[(-> &_)|(tail& -> &_)];[exact(conj(conj Initial(Yjd en bs tx))(conj Live(fun X V=>V)))|exact(All _ _ Ac eq_refl)]. }
destruct Pc as(_&Tables&Word).
pose proof(Yel caller e bs pl rows n bo arr tx log builder msg fence first
ltac:(subst e;reflexivity)ltac:(subst e;reflexivity)ltac:(subst e;reflexivity)Tables)as Te.
assert(Oe:Yb8 en e bs tx msg fence first).
{ intros X V;exact(Ya4 caller e _ _ _ _ _ ltac:(subst e;reflexivity)X(Word X V)). }
assert(Case:exists key,Ya e(strlit "addr")key/\
(YcL bs key \/YiO e bs tx msg fence first key)).
{ destruct(Yfva en e sender recipient(proj1 M)At Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yqv en e _ _ _ _ _ _ Oe K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yqv en e _ _ _ _ _ _ Oe K)]. }
destruct Case as(key&A&Safe);pose proof Te as(Rm&Ix&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;split;[exact Rm|split;[|exact A]].
destruct Safe as[Sep|NewKey].
- assert(Look:Yd6 e bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q7J.transfer_low_key e bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(proj1(Yf5 e bs tx key Ix Look)).
- right;exact(proj1(YguE e bs tx msg fence first key NewKey Ix)).
Qed.
End Move.
End Ql0.
Module QdbC.
Import lemmas.
Import asm.
Import HostMemory.
Import Qjt QCd QOM QOi Qee QiA QU Qan Qah Qo6 QMk.
Import SiteTracker Qac QDc QuO QvI QLB QhC QaV QpQ QdN Qax.
Import Qbn Qbe Qdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEy Qey Qhe QD4 QPB Qb6 QKp QgK QeH Qar QY QT Qag Qav QcR QaJ Qap Qbg QaT QaF Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QaU QQ QbS Qa6 Qab Qai Qbl Qc9 QdT QdG QzQ Qaf Qao Qts QJ Qb8 QhD QvA QN7 Qaa QaR QN Qaq QdC QG Qaz Qbv Qm1 Qla Qas QuE QmR QJj Qj4 QOF Qug QNg QOj QjK QGq QPq Qli QNm QMf QSc Qax Qtp Ql0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation move:= (Yi guestFn_move_ether).
Definition read_prologue_users:list funname:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "move_ether")))(Nat.iter 24(fun l=>List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(Qax.excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)))[strlit "get_account_optional"]).
Definition read_prologue_reach f:=in_list prologue_family f&&negb(in_list read_prologue_users f).
Example prologue_read_table:forallb(Yws[strlit "move_ether"]read_mark read_prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_read_root:Qax.excludes_site read_mark read_prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_reads {F}(en:state 64 F)ev msg:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiC en msg ->Yxx prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(YlNj[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(Yht4 en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:YgB).
Theorem prologue_reads buf ws X kb input ctxt s0 k lower en ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ydu cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->Yba start ws ->Step en ->late_run lower prologue en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/YiO en bs tx anchor fence first sender) ->
(YcL bs recipient \/YiO en bs tx anchor fence first recipient) ->Yxx prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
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
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(YlNj[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root(YP _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPB.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(YuW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb8 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcL block key \/YiO en block tx anchor fence first key ->YcL block key \/YiO m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yqv en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:Ydu cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(Yyv cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YtZ j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YV in*;tauto. }
exact(YlNk input ctxt s0 k ws item inner m lower buf address(Yss tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient
D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End QdbC.
Module Qyg.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qbl Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF QoD Qbo QuE Qdo.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee QeH QY QT QU Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ QZ Qap Qbg QaF Qaj Qvc Qm5 QjX QQ Qab QBm Qai QJ Qac QDh Qaa Qm3 QN QkC QdC QG Qae Qbf Qad Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN Qb6 QJj Qaf Qgw QAn Qmv QNi Qa2 Qmy Qao Qjq Qj0 Qak.
Import QaL QaG SiteTracker QqA QvA QCd QFa Qau Qj4 QbS.
Import QyW QRT QSc QjK Qli QHO Qax Qtp Ql0 QdbC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
Definition account_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_account_optional"].
Definition read_safe f:=negb(in_list account_users f).
Example read_safe_closed:forallb(YaG read_mark read_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ready_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yh ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Yxx b(set_locals ls(dec_clock x))) ->Yxx root s.
Proof.
intros C O All e At.
destruct(Yn1 read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma frame_start_ready(entry:S):code entry=Yh ->
(forall p,reached Yj1 entry prologue p ->Yl p=Yl entry ->Yxx prologue p) ->Yxx Yj1 entry.
Proof.
intros C All.
refine(ready_lexical[strlit "frame_prologue"]Yj1 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
Theorem open_ready(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfK z prologue p ->open_facts z p m child ->Yxx prologue p) ->Yxx YfK z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(ready_lexical[strlit "frame_start"]YfK z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yj1)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_ready;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Theorem open_quiet_ready(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiC z m ->Yxx YfK z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
refine(quiet_prologue_reads p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(Yg1W p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yj in*;rewrite Upper;[exact Flag|rewrite Yq by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Section Pins.
Context(cacheTag:YgB).
Theorem open_site_ready ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YfK z ->late_run lower YfK z ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybv z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Yxx YfK z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybv op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb8 z p bs tx msg fence first).
{ exact(YeO z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydu cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKH cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
exact(prologue_reads cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient
D U P(Yn _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te
ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To)
(YLg _ _ _ _ _ _ _(YgW z p _ _ _ _ _ sender Pass Sender))
(YLg _ _ _ _ _ _ _(YgW z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End Qyg.
Module QBk.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qbl Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF QoD Qbo QuE Qdo.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee QeH QY QT QU Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ QZ Qap Qbg QaF Qaj Qvc Qm5 QjX QQ Qab QBm Qai QJ Qac QDh Qaa Qm3 QN QkC QdC QG Qae Qbf Qad QNg QOj Qbm QRQ QRd Qag Qci QcR QxN Qb6 QJj Qaf Qgw QAn Qmv QNi Qa2 Qmy Qao Qjq Qj0 Qak.
Import QaL QaG SiteTracker QqA QvA QCd QFa Qau Qj4 QbS.
Import QyW QRT QSc QjK QHO Qax Qtp QdbC QQY Qjh Qug Qli Qyg Ql0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation optional:=(Yi guestFn_get_account_optional).
Lemma YlNl {F} bs pl rows n bo arr tx log builder msg fence first key(e:state 64 F):marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e ->YlNi e.
Proof. intro M;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact M. Qed.
Lemma YlNm(e:state 64 HostMemory.HostMemory):Yi3X e ->YlNi e.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&_&_&Rm&Ix&A&Look).
refine(YlNl bs pl rows n bo arr tx log builder msg fence first key e(conj Rm(conj(or_introl _)A))).
exact(proj1(Yf5 e bs tx key Ix Look)).
Qed.
Lemma YlNn {F}(s:state 64 F)f body0 sh0 body ls rt:code s=Yh ->FLOOKUP Yh f=Some([(strlit "addr",One)],(body0,sh0)) ->YlNi s ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=body0/\YlNi(set_locals ls(dec_clock s)).
Proof.
intros C D(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K) (vs&Args&L&_).
pose proof(proj2(proj2 K))as A;cbn[extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
apply(YlNl bs pl rows n bo arr tx log builder msg fence first key).
refine(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some true)s(set_locals _(dec_clock s))K _ _);reflexivity.
Qed.
Lemma YlNo {F} k sh f body0 sh0 rest(e:state 64 F):code e=Yh ->FLOOKUP Yh f=Some([(strlit "addr",One)],(body0,sh0)) ->excludes_site read_mark read_safe rest=true ->read_mark(DecCall k sh f[Var Local(strlit "addr")]rest)=false ->
(forall z:state 64 F,code z=Yh ->YlNi z ->Yxx body0 z) ->YlNi e ->Yxx(DecCall k sh f[Var Local(strlit "addr")]rest)e.
Proof.
intros C D Ex Mk Go R u At.
destruct(step_call _ _ _ _ _ _ read_mark optional u Mk ltac:(vm_compute;reflexivity)At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
- destruct(YlNn e f body0 sh0 b ls rt C D R En)as(-> &Rz).
exact(Go(set_locals ls(dec_clock e))C Rz u In).
- exfalso.
assert(Cm:code(set_var k val(set_locals(locals e)m))=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(Qax.YaU _ _ read_safe_closed rest _ _ u Cm Ex In)as X;vm_compute in X;discriminate X.
Qed.
Theorem YlNp {F}(e:state 64 F):code e=Yh ->YlNi e ->Yxx optional e.
Proof.
intros C R u At;rewrite(proj2(Ywo(Yuf optional)optional e optional u ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C At ltac:(vm_compute;reflexivity)));exact R.
Qed.
Local Example shapes:exists r1 r2 r3 r4,Yi guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r1/\
Yi guestFn_is_account_alive=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r2/\
Yi guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]r3/\
Yi guestFn_calculate_delegation_cost=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]r4/\
excludes_site read_mark read_safe r1=true/\excludes_site read_mark read_safe r2=true/\excludes_site read_mark read_safe r3=true/\excludes_site read_mark read_safe r4=true.
Proof. do 4 eexists;repeat split;vm_compute;reflexivity. Qed.
Local Example declarations:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)) /\
FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)) /\
FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlNq {F}(e:state 64 F):code e=Yh ->YlNi e ->Yxx(Yi guestFn_get_account)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&E&_&_&_&X&_);rewrite E.
refine(YlNo _ _ _ _ _ r1 e C(proj1 declarations)X _(fun z Cz Rz=>YlNp z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlNr {F}(e:state 64 F):code e=Yh ->YlNi e ->Yxx(Yi guestFn_is_account_alive)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&E&_&_&_&X&_);rewrite E.
refine(YlNo _ _ _ _ _ r2 e C(proj1 declarations)X _(fun z Cz Rz=>YlNp z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlNs {F}(e:state 64 F):code e=Yh ->YlNi e ->Yxx(Yi guestFn_ext_code_of)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&E&_&_&_&X&_);rewrite E.
refine(YlNo _ _ _ _ _ r3 e C(proj1(proj2 declarations))X _(fun z Cz Rz=>YlNq z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem YlNt {F}(e:state 64 F):code e=Yh ->YlNi e ->Yxx(Yi guestFn_calculate_delegation_cost)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&_&E&_&_&_&X);rewrite E.
refine(YlNo _ _ _ _ _ r4 e C(proj2(proj2 declarations))X _(fun z Cz Rz=>YlNs z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
End QBk.
Module QUQ.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QVL Qjh Qhe QHV QaF QgB Qs4 Qn5 Q7W Qo6 QWO Q9F QnS Q9S QdR3.
Import Qpg QPi Quu Qsi Qaf QcXP QcX7 Q9R Q6T Qkh Qax Qan QAU Q0I Q8e Q7F Q9p Q4T QPe QcXt QdR6 QV6 Q9j QaB QRi Qty QC1 Qcx QaH Qr1 Qk3 Qyh QgH Qbl Qah Qby Qbm QaQ QcY QhO Qea QlH Qak1 QWV QIy QuE QmH QCV Q0H QSP Qb0 QbU Qbn QjI Qbu QvA Qa5 Qm1 Qla Qas Q5V QwN Q55 QNO Qb6 Qb5 QT QU QEB Qnm Qes QaJ QbV Qf1 QbK Qaj QVD QrR Q7x Qrs Q88 QpP QG6 QbS QbO Qab Qai Qcr Qb8 QeI Qgl Qac Q8r Qny QcRm QcVx QhD Qaa QaI Qaz QiK Qau Qar QQZ QcVt Qdo QkL Qij QbVj Q37 Qo3 QY Qag Qh7 QZ Qap Qye QaD QaU QQ Qi2 Qxn Qao QJ QDt QqA QN QG Qae Qam Qad QL9 QXT Q9o QdC Qdv Q7T QbYE Q65 Q3Z QXH QdRA QdR9 QdR7 QEC.
Import QVt QyW Qbp QaN SiteTracker QQY QVk Qyg Ql0 QBk Q7V Q7o QZd Qee Q3h QPD Q7J QmR QRH QJc QEe Qx7 Qxo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YlNu mark(p target:prog 64):prefix_target mark[]p=Some target ->forall(s:S)c x f args,lreach p s c x ->YN c f args ->
(exists c',reached(before_mark mark p)s c' x/\YN c' f args/\
(c'=c \/exists k sh q,c=DecCall k sh f args q/\c'=DecCall k sh f args(before_mark mark q))) \/exists v,lreach target v c x.
Proof.
revert target;induction p;intros tg T st c x fn xs L Here;cbn[prefix_target]in T;cbn[before_mark];match type of T with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection T as<-;right;exists st;exact L];try discriminate T.
- destruct(YXP _ _ _ _ L)as[(-> &_)|(a&v&E&Later)];[contradiction Here|].
cbn[existsb]in T;inversion E;subst.
match goal with H:eval st _=Some _|-_=>pose proof H as Ev end.
destruct(IHp tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
refine(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yvh _ _ _ _(l_dec _ _ _ _ _ _ Ev eq_refl)))R).
- destruct(_&&_)%bool in T;[|discriminate T].
destruct(YXP _ _ _ _ L)as[(-> &_)|(a&v&E&Later)];[contradiction Here|].
inversion E;subst.
+left;exists c;split;[|split;[exact Here|now left]].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yvh _ _ _ _(l_seql _ _ _))) (Yac _ _ _ _ Later)).
+match goal with H:evaluate(_,st)=(None,_) |-_=>pose proof H as Ev end.
destruct(IHp2 tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yvh _ _ _ _(l_seqr _ _ _ _ Ev)))R).
- destruct(YXP _ _ _ _ L)as[(-> & ->)|(a&v&E&Later)].
+destruct Here as(<- & <-);left;eexists;split;[apply reached_root|split;[split;reflexivity|right;do 3 eexists;split;reflexivity]].
+cbn[existsb]in T;inversion E;subst.
destruct(IHp tg T _ _ _ _ _ Later Here)as[(c' &R&H1&H2)|R];[left|right;exact R].
exists c';split;[|split;assumption].
refine(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yvh _ _ _ _ _))R).
eapply l_cont;eassumption||reflexivity.
Qed.
Definition Y8I:list funname:=[strlit "get_account";strlit "is_account_alive";strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation small_call:=(Yn8 Y8I).
Local Abbreviation other_getter:=(fun q=>Yn8[strlit "get_account"]q&&negb(sender_site q)).
Example small_checked:prefix_target Yb0[](Yi(YaA 241))=Some YRX/\prefix_target Yb0[](Yi(YaA 242))=Some YRY/\
excludes_site small_call(fun _=>true)YRX=true/\excludes_site small_call(fun _=>true)YRY=true/\
excludes_site other_getter(fun _=>true)(Yi(YaA 241))=true/\excludes_site other_getter(fun _=>true)(Yi(YaA 242))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlNv(e:S)bs pl rows n bo arr tx log builder msg fence first key:Yao e bs pl rows n bo arr tx log builder msg fence first ->YbZ e bs tx ->Ycv bs tx msg fence first e key ->Ya e(strlit "addr")key ->YlNi e.
Proof.
intros Rm Ix[Sep|New]A;refine(YlNl bs pl rows n bo arr tx log builder msg fence first key e(conj Rm(conj _ A))).
- assert(Look:Yd6 e bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key e bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(proj1(Yf5 e bs tx key Ix Look)).
- destruct New as(Al&_&Own).
right;exact(proj1(YguE e bs tx msg fence first key(conj Al Own)Ix)).
Qed.
Theorem YlNw {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first c x f args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi(YaA op))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->List.In f Y8I ->lreach(Yi(YaA op))h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Yxx b(set_locals ls(dec_clock x)).
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 Targ In L Here Enter.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(Yl3y input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yry s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
pose proof(Yac _ _ _ _ L)as Rc.
pose proof(path_mapped _ _ _ _ Mh Rc)as Mx.
assert(Tx:lower<=clock x).
{ destruct(evaluate(c,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Rc)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct small_checked as(T1&T2&X1&X2&G1&G2).
assert(At:exists c',reached(YeC op)h c' x/\YN c' f args/\
(c'=c \/exists k0 sh q,c=DecCall k0 sh f args q/\c'=DecCall k0 sh f args(before_mark Yb0 q))).
{ assert(Tg:exists target,prefix_target Yb0[](Yi(YaA op))=Some target/\excludes_site small_call(fun _=>true)target=true)by(destruct Op as[->| ->];eexists;split;eassumption).
destruct Tg as(target&T&X).
destruct(YlNu _ _ _ T _ _ _ _ _ L Here)as[A|(v&Lv)];[exact A|exfalso].
pose proof(Y9X small_call small_call _(Y9Y small_call small_call _ _ _ _ X Lv))as No.
rewrite(Yxc Y8I _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact In|apply bool_decide_spec;reflexivity]))in No;discriminate No. }
destruct At as(site&At&Hs&Img).
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- assert(Yes:sender_site site=true).
{ assert(X:excludes_site other_getter(fun _=>true)(Yi(YaA op))=true)by(destruct Op as[->| ->];assumption).
pose proof(Y9X other_getter other_getter _(Y9Y other_getter other_getter _ _ _ _ X L))as No;cbv beta in No.
rewrite(Yxc[strlit "get_account"]_ _ _ Here eq_refl)in No;apply Bool.negb_false_iff in No.
destruct Img as[->|(k0&sh&q& -> & ->)];exact No. }
destruct(Yl49 input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Buf At Yes Hs)as(Ix&Keep&Reg).
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(Yi5j op h x ev bs pl rows n bo arr tx log builder msg fence first site args b ls rt
Op Mh Fr Ev At Yes Hs Enter Ix(YKy op s h x ev bs pl rows n bo arr tx log builder msg fence first Fr Eq RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first s x addr Reg Key)))as(key&Key&Arg).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfp x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
apply YlNq;[exact(proj1 Mx)|].
refine(YlNv en bs pl rows n bo arr tx log builder msg fence first key Rm Id _ Arg).
destruct Key as[SeparateKey|New];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ eq_refl)New).
- assert(op=241)as ->.
{ destruct Op as[->| ->];[reflexivity|exfalso].
pose proof(YaU _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
destruct site;cbn[YN]in Hs;try contradiction;destruct Hs as[->_];discriminate No. }
assert(Mk:alive_call site=true)by(destruct site;cbn[YN]in Hs;try contradiction;destruct Hs as[->_];reflexivity).
destruct(Yi7E input ctxt s0 k lower 241 h x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YV8
D U P(or_introl eq_refl)Mh Fr Floor Order J Cbk Root At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7F _ paid_alive_path _ _ _(YP _ _(proj1 Mh)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfp z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(Rm&_&Id).
pose proof(YWz 241 h ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mh Fr(proj1 J)site x args b ls rt At Hs Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
apply YlNr;[exact(proj1 Mx)|].
exact(YlNv inner bs pl rows n bo arr tx log builder msg fence first _ Rm Id(or_introl(or_intror Range))Arg).
- assert(Sd:YlNi(set_locals ls(dec_clock x))).
{ apply YlNm;exact(Yi6l input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt
D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlNs(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
- assert(Sd:YlNi(set_locals ls(dec_clock x))).
{ apply YlNm;exact(Yi6l input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt
D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yi guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlNt(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
Qed.
End QUQ.
Module QAr.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO Q3T QD7 Qax Qtp Ql0 QdbC Qyg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yi guestFn_start_child).
Local Abbreviation message_site:=Qth.child_msg_site.
Lemma read_start_one(e:S):code e=Yh ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfK(YjB e) ->Yxx YfK(YjB e)) ->Yxx child_body e.
Proof.
intros C K All.
refine(ready_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yxc _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap1 e K))in Run;injection Run as<-.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_ready(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
(forall z m,reached Ybo g YfK z ->generic_open g z m ev rec ->Yxx YfK z) ->Yxx Ybo g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(ready_lexical[strlit "start_child"]Ybo g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbN _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply read_start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YjB e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YjB e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YjB e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YL2;rewrite<-(proj2 Mx);exact Dm0. }
unfold Ybz;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF6 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNV;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Theorem generic_quiet_ready(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymd g ->Yxx Ybo g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_ready z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
Section Pins.
Context(cacheTag:YgB).
Theorem generic_paid_ready ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo g ->late_run lower Ybo g ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydu cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybv g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Yxx Ybo g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_ready cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgW g z _ _ _ _ _ sender Pass Sender)(YgW g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End QAr.
Module QP0.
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
Import Qxo QNW Qb5 QPZ QO5 Qm3 Qbf QiK QcXx QdRB.
Import QmH QCV Q0H QSP Qa5.
Import QOZ QuE Q5T QPD Qx7 Qh5 QbU Qbg Qf1 QjI Qcr Qbu QcXu QDt QvA Qi1 Qks Qae Qad Qd0 QDf Q2Q QOn QaC Ql3 Qcf QsL QAB QjF Qkg QkU Qqi Qkh Qav QCF QaN QfZ QcRV QR9 QnT QcV9 QQZ QaA QU7 Qbbl QcLn QcLl QcLm Qnm QgB QcRO QcRG QcVB QcVC QSr QkC.
Import QcXh QbI QZc Qyf QeH QEJ QcMn Qsi QbS Qfb QcRT QcVE QcOg QhC Qas QcXi QdQg QdQf QdQb QdQc QdQZ QdQU QdQe QdQd QyR QcOQ Q9f QcLW Qla Qbp QcVD QcOR QcOU QcOh QcNX QcMe QB9 QdQh QdQi Q0m Qhe QBp QIy QNO QY QU QcMZ QWN QEr QaU Qgv QRl Qbn QrR Quu Qrs Qce Qb8 QcOm QcRB QcXj Q8i QcXm Qny QcR3 QuO QeZ Qp6 Qtv QfL Qko Qfa Qb0 Qan Qn9 Qba Qap QaF QaD Qbx Qa1 QaK Qab QjN QqQ Qah QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qaa QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI.
Import QdV QBU QAh.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qea Qaf Qao QKS QDe Qdo QlH QaW Qlx QuJ QpP QcON QjX Qkd QyZ QDh Q6I Qaz Qug SiteTracker QcR QdQC QdQF QdQN QdQk Qpe QX6 Q3l QjK Qli.
Import QbD QdQj QdQs QdRF QdRG QdC Q3Z Qm1 Q7E QNr QJc QEe Qj0 Qjq Qeq Qbe QvE QyW QyT QEC QVt QID Qax Qtp Ql0 QdbC Qyg QAr QUQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YlNx:=strlit "generic_call"::Y8I.
Example read_paid_closed:forallb(YaG read_mark read_safe)(functions guestAst)=true/\
excludes_site read_mark(fun f=>in_list YlNx f||read_safe f)(Yi guestFn_op_call)=true/\
excludes_site read_mark(fun f=>in_list YlNx f||read_safe f)(Yi guestFn_op_callcode)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation generic_only:=(Yn8[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Section TrackCache.
Context(cacheTag:YgB).
Theorem YlNy {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi(YaA op))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->let builder:=BuilderKeyBuffer buf in
Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YEc s tx ->
(forall g sp sender recipient,reached QG.entry_call start Ybo g ->(forall r t,evaluate(Ybo,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybv g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Yxx Ybo g) ->Yxx(Yi(YaA op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YVr cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=YaA op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site read_mark(fun f=>in_list YlNx f||read_safe f)(Yi f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 read_paid_closed))|exact(proj2(proj2 read_paid_closed))]).
destruct(Yn1 read_mark(in_list YlNx)read_safe(proj1 read_paid_closed)(Yi f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|Small].
2:{ exact(YlNw input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first c caller f args b ls rt
D Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 Targ Small L Here Enter t In). }
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yi f0)h Ybo en)by exact(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yi f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb0(Yi f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybv pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaK;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yep s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Yl3t s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl4O input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl3w cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl4P input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YYi h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yi0 pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yep pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaK;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QP0.
Module QNu.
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
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YlNz(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yjg 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->Yxx(bodyof f)h).
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlO0 op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->(op=241 \/op=242) ->reached YA s(Yi(YaA op))h ->Yl h=Yl s ->Yxx(Yi(YaA op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YB6 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(YlNy(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Yl3u s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(generic_paid_ready(item,(0,address))ws kb(Yn0 s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaN _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma YlO1 op f k:(op=241 \/op=242) ->bodyof f=Yi(YaA op) ->YlNz f k.
Proof.
intros Op B;unfold YlNz,opcode_place;rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds Yr1)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(YlO0 op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem YlO2:YlNz(strlit "op_call")241.
Proof. apply(YlO1 241);[now left|vm_compute;reflexivity]. Qed.
Theorem YlO3:YlNz(strlit "op_callcode")242.
Proof. apply(YlO1 242);[now right|vm_compute;reflexivity]. Qed.
End QNu.
Module QYp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE QRH QZ QaM QcLF QEs Qk7 QbRQ QAU Qkh QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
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
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QVL Qjh Qhe QHV QaF QgB Qs4 Qn5 Q7W Qo6 QWO Q9F QnS Q9S QdR3.
Import Qpg QPi Quu Qsi Qaf QcXP QcX7 Q9R Q6T Qkh Qan QAU Q0I Q8e Q7F Q9p Q4T QPe QcXt QdR6 QV6 Q9j QaB QRi Qty QC1 Qcx QaH Qr1 Qk3 Qyh QgH Qbl Qah Qby Qbm QaQ QcY QhO Qea QlH Qak1 QWV QIy QuE QmH QCV Q0H QSP Qb0 QbU Qbn Qbu QvA Qa5 Qm1 Qla Qas Q5V QwN Q55 QNO Qb6 Qb5 QT QU QEB Qnm Qes QaJ QbV Qf1 QbK Qaj QVD QrR Q7x Qrs Q88 QpP QG6 QbS QbO Qab Qai Qcr Qb8 QeI Qgl Qac Q8r Qny QcRm QcVx QhD Qaa QaI Qaz QiK Qau Qar QQZ QcVt Qdo QkL Qij QbVj Q37 Qo3 QY Qag Qh7 QZ Qap Qye QaD QaU QQ Qi2 Qxn Qao QJ QDt QqA QN QG Qae Qam Qad QL9 QXT Q9o QdC Qdv Q7T QbYE Q65 Q3Z QXH QdRA QdR9 QdR7 QEC.
Import QVt QyW Qbp QaN SiteTracker QQY QVk Qyg Ql0 QBk Q7V Q7o QZd Qee Q3h QPD Q7J QmR QRH QJc QEe Qx7 Qxo.
Import Qax Q8d QcMC Qk7 QEs QjI QUQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YlO4 {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(Yn _ _ _ _ _ _ Rz R)as At.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgV op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3g]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgcF op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNA x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yh)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yh),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi5D input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnU en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(Yis x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
Definition YWK:list funname:=[strlit "ext_code_of";strlit "calculate_delegation_cost"].
Local Abbreviation Yidh:=(Yn8 YWK).
Definition YlO5 op:=match prefix_target Yhd[](Yi(Yid op))with Some q=>q|None=>panLang.Skip end.
Example light_checked:prefix_target Yhd[](Yi(Yid 244))=Some(YlO5 244) /\prefix_target Yhd[](Yi(Yid 250))=Some(YlO5 250) /\
excludes_site Yidh(fun _=>true)(YlO5 244)=true/\excludes_site Yidh(fun _=>true)(YlO5 250)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlO6 {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first c x f args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi(Yid op))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yl h=Yl s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->List.In f YWK ->lreach(Yi(Yid op))h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->Yxx b(set_locals ls(dec_clock x)).
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Buf Arena RM Lay Links W1 W2 In L Here Enter.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(YlO4 input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yry s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
pose proof(Yac _ _ _ _ L)as Rc.
pose proof(path_mapped _ _ _ _ Mh Rc)as Mx.
assert(Tx:lower<=clock x).
{ destruct(evaluate(c,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Rc)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct light_checked as(T1&T2&X1&X2).
assert(At:exists c',reached(YdM(Yi(Yid op)))h c' x/\YN c' f args).
{ assert(Tg:exists target,prefix_target Yhd[](Yi(Yid op))=Some target/\excludes_site Yidh(fun _=>true)target=true)by(destruct Op as[->| ->];eexists;split;eassumption).
destruct Tg as(target&T&X).
destruct(YlNu _ _ _ T _ _ _ _ _ L Here)as[(c' &A1&A2&_)|(v&Lv)];[exists c';split;assumption|exfalso].
pose proof(Y9X Yidh Yidh _(Y9Y Yidh Yidh _ _ _ _ X Lv))as No.
rewrite(Yxc YWK _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact In|apply bool_decide_spec;reflexivity]))in No;discriminate No. }
destruct At as(site&At&Hs).
destruct In as[<-|[<-|[]]].
- assert(Sd:YlNi(set_locals ls(dec_clock x))).
{ apply YlNm;exact(Yi6c input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt
D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlNs(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
- assert(Sd:YlNi(set_locals ls(dec_clock x))).
{ apply YlNm;exact(Yi6c input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site _ args b ls rt
D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Hs Enter). }
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yi guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YlNt(set_locals ls(dec_clock x)) (proj1 Mx)Sd).
Qed.
End QYp.
Module QdbD.
Import Qdo.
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
Import QEy Qjt QD4 QCd QOM QOi Qee Qb6 QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qts QJ Qb8 Qah Qo6 QMk QN7 Qaa QN QdC SiteTracker QG Qaz Qbv.
Import QJj Qac QDc QuO QvI QLB QhC QaV QpQ QdN Qax QaU Qbn QdT Qao Qbe QbS QjK QGq QNm QMf.
Open Scope N_scope.
Import Ql0.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics.
Import extra.
Import QPq Qli.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YlO7 input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys move en ->Yba start ws ->YtZ log items item ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->late_run lower move en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->Yxx move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(YlNk input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient(YLg _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem YlO8 input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
Yba boot ws ->YtZ log items item ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt,reached YA s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->late_run lower body(set_locals ls(dec_clock x)) ->Yxx body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in*end.
exact(YlO7 input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Work Gap U P Late(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR(YLP bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QdbD.
Module QdbE.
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
Import Qbe Qjt QbW4 QIx QPl QDc QbYK QbhL QCd QbYL QOZ Qee QanQ Qb6 QbUD Qd0 Qcs QT Qag QU QtI Qcc QzE Qb0w Qan Qap QaF QgB Qet QAK QQ Qa6 QbO Qab Qai Qj0 QRa Qao QJ Qac Qjq Qaa QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Example second_checked:contextual_prefix_check(fun _=>false)YgTj YgTk YgTi=true.
Proof. vm_compute;reflexivity. Qed.
Import QbhM.
 
Theorem YlO9 input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped h ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->lower<=clock x ->exists key,Ycv bs tx msg fence first x key/\
YdR x bs pl rows n bo arr tx log builder msg fence first/\
Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here Tx.
destruct(Ygjj input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl)Tx)as(y&key&My&I&Addr&Orig&Key&Path&Next).
exists key;assert(Ready:Ycv bs tx msg fence first x key/\YdR x bs pl rows n bo arr tx log builder msg fence first/\
Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")]).
{ unfold Y3e in Next,Path.
apply YgU in Next;destruct Next as[[-> ->]|(p&l0&ret&val&u&E&Run&Sh&Shape&Later)].
- exact(conj Key(conj I(conj Orig(eq_sym(proj2 Here))))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in*.
assert(Rw:reached opcode h YgTi w).
{ exact(reached_child _ _ _ _ _ _ Path(Yvh _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(Y6f _ _ _ _(Yac _ _ _ _ Later)))).
destruct(YgpH input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first
_ p l0 ret val D(Yn _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl)U P My I Orig Key Floor Order E Run Tu)as(Pass&Iu&_).
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Ev:YF w ev).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
split.
{ exact(YgpJ w x ev bs tx msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(YgW y w bs tx msg fence first key(YeO y u w bs tx msg fence first Pass(Ya4 u w bs tx msg fence first eq_refl))Key)
(Yfg6 y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact(YgTn w x ev bs pl rows n bo arr tx log builder msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(Yis u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(Yfg6 y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact Ready.
Qed.
End QdbE.
Module QdbF.
Import QuO Qdo.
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
Import Qjt QcI QD4 Qee QHf Qar Qb5 Qes Qn9 QaJ QbV QbK QjB Qrs Qab Qai QJ Qb8 QcXA QcXC Qo6 QcXJ QMk QeN QN Qaq QdC Qas QG Qae.
Import Qac QuO QLB QhC QaV QpQ QdN Qax QaU Qao QbS SiteTracker Qaa QQ Qaf Qav Qaj QU QT QaD.
Import Qbe QDc QOZ QbUD Qcc Qap QbU Qbn QAK QbO QdT Qah QcR QvI Qug QjK QGq QNm QMf QdQ4.
Open Scope N_scope.
Import SourceSemantics.
Import Qli QdQ5 QdQ6 QdQ7.
Import Parameters.
Import QZ Qad Qb6 QCd Quu Qyg Ql0 QBk QUQ QYp QdbD QdbE QbXn Qci.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Definition YlOA:list funname:=[strlit "move_ether";strlit "is_account_alive";strlit "get_account"].
Lemma YlOB:excludes_site read_mark(fun f=>named YlOA f||read_safe f)opcode=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlOC:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlOD:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma one_argument(x:S)f v key body0 body ls rt:code x=Yh ->FLOOKUP Yh f=Some([(strlit "addr",One)],(body0,One)) ->Ya x v key ->QJ.entry_call x f[Var Local v]body ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")key.
Proof.
intros C Fn H(vs&Read&L&_);cbn[extra.OPT_MMAP eval]in Read;unfold Ya in H;rewrite H in Read;injection Read as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as _<- _|discriminate L].
unfold Ya;cbn[set_locals locals];reflexivity.
Qed.
 
Theorem YlOE input ctxt s0 k(s h:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->late_run lower YA s ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yu3 s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Yba start ws ->
(forall c k,YZ item c k ->YV log YJ c k) ->
(forall q,List.In q inner ->Yaw(fun b len=>YcJ s ev b len \/YnZ ws item b len)q) ->
(forall b len,YcJ s ev b len ->forall c k,YZ item c k ->YV b len c k) ->
@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->reached YA s opcode h ->Yl h=Yl s ->Yxx opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(destruct(evaluate(YA,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(Yl34 input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo
D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor&Order&Handles).
pose proof Fields as(rt0&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f0&low&a0&b0&
(_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsR&Linked) &_).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybv s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:YtZ log inner item).
{ intros b1 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len(or_intror(or_intror Cell))Seg)as Away;unfold YV in*;tauto. }
assert(Fr:YH ev)by exact(proj1(proj1(YaN _ _ _ Nest))).
set(Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in*.
pose proof(@YLP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@YiUF HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW L))Ev). }
assert(Same:forall x z:S,mapped x ->Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,YOC q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->YaX o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(YgRX h x z ev q o(proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,YCN f=true ->lreach opcode h q u ->YN q f xs ->QJ.entry_call u f xs b1 ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->Yaf o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold YCN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbV 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1&_&B1&_).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+exact(Move x z(Y4s x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Bd Fl)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z(YWb x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Bd Fl)Px).
+apply Ymj in W.
pose proof((proj1(List.forallb_forall _ _))YgRY f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Bd Fl)as(v& ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(ready_lexical YlOA opcode h(proj1 Mh)YlOB _).
intros f c x args b1 ls rt Nf Ac0 Here En.
pose proof(Yac _ _ _ _ Ac0)as Ac.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(path_mapped _ _ _ _ Mh Ac)as Mx.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 Eq B)as Bh.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
unfold named,YlOA in Nf;cbn[existsb]in Nf;rewrite !orb_true_iff,!bool_decide_spec in Nf.
destruct Nf as[->|[->|[->|Nf]]];[| | |discriminate Nf].
- destruct(YiRQ opcode h Step lower YOC YCN Mh Same Atom Calls c x destruct_checked Ph Ac Lx)as[(L&_&Px)|[(a&v&Leaf&_&_&_&In)|(a&v&f&xs&b2&ls2&rt2&_&Lex&Here2&En2&_&_&In)]].
+exact(YlO8 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower
D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq L Here Px En(late_reached _ _ _ _ _ Late Inside)).
+rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here).
+destruct(no_move_inside h a v f xs b2 ls2 rt2 c x args(proj1 Mh)(Yac _ _ _ _ Lex)Here2 En2 In Here).
- destruct(YTw h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 c args Mh Bh Floor Ac0 Here)as(Ix&Addr& ->).
rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En).
pose proof(one_argument x _ _ _ _ _ _ _(proj1 Mx)YlOC Addr En)as Arg.
pose proof(Yfp x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo0&Hi0&_);change(scratchStart<=w2n ev)in Lo0;change(w2n ev+280<=2965299200)in Hi0.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
apply YlNr;[exact(proj1 Mx)|].
exact(YlNv _ bs pl rows n bo arr tx log builder msg fence first _ Rm Id(or_introl(or_intror Range))Arg).
- destruct(YlO9 input ctxt s0 k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 c args lower
D(Yn _ _ _ _ _ _ Site Hit)U P Mh Eq Bh Target Floor Order Ac0 Here Lx)as(key&Key&Ix&Addr& ->).
rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En).
pose proof(one_argument x _ _ _ _ _ _ _(proj1 Mx)YlOD Addr En)as Arg.
pose proof(Yfp x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as(Rm&_&Id).
apply YlNq;[exact(proj1 Mx)|].
refine(YlNv _ bs pl rows n bo arr tx log builder msg fence first key Rm Id _ Arg).
exact(YgW x(set_locals ls(dec_clock x))bs tx msg fence first key(Ya4 x(set_locals ls(dec_clock x))bs tx msg fence first eq_refl)Key).
Qed.
End QdbF.
Module QdbG.
Import QuO Qdo.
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
Import QeZ Qp6 Qtv QfL Qee Qb6 Qar Qko Qfa Qb0 Qes Qan Qn9 QaJ Qba Qap QbV QaF QbK Qaj QaD Qbx Qa1 QQ QaK QbO Qab QjN Qku Qai QqQ QJ Qac Qah Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qie Qid QhD Qaa QaR QN QG QnR QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI QdC QdV Qli QjK Qpe QBU.
Open Scope N_scope.
Import Qci Qzr Ql0 QdbF QNu QAj QzB QAC QzR.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
 
Theorem YlOF input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->eval s Yaq=Some(ValWord(n2w 255)) ->late_run lower YA s ->reached YA s opcode h ->Yl h=Yl s ->Yxx opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YsI x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
assert(Os:Yui s).
{ exact(YEB x s Begin Order). }
assert(Fields:Yu3 s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(Yi1a s ev rec tail l Os Ca X)))))). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
refine(YlOE input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)D U Prior Site Fetch Late Layout(proj2(proj2(proj2 Ls)))Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _(conj Rows Place)Hit Eq).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q I d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
Import Qk6 Qn6.
Import QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7 QZy Qax Qtp Ql0 QAr QP0.
Open Scope N_scope.
Import Qci QNu.
Local Opaque evaluate Yh guestAst evaluate_decls.
Theorem YlOG:YlNz(strlit "op_selfdestruct")255.
Proof.
unfold YlNz,opcode_place.
assert(B:bodyof(strlit "op_selfdestruct")=Yi guestFn_op_selfdestruct)by(vm_compute;reflexivity);rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds Yr1)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(YlOF input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
End QdbG.
Module Q1o.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yi(YaA(quiet_op b))).
Theorem YlOH op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->(op=244 \/op=250) ->reached YA s(Yi(Yid op))h ->Yl h=Yl s ->forall f c y args b ls rt,List.In f YWK ->lreach(Yi(Yid op))h c y ->YN c f args ->QJ.entry_call y f args b ls rt ->Yxx b(set_locals ls(dec_clock y)).
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Late Op Hit Eq f c y args bb ls rt In L Here En.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YB6 s floor0 ev aa ak msg Access Wl)as(W1&W2).
exact(YlO6 input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first c y f args bb ls rt
D Site Hit U Prior Run Low Op Eq(path_mapped _ _ _ _ M Site)Fr Gap(proj1 X)Buf Arena Runtime Layout Wl W1 W2 In L Here En).
Qed.
Example read_quiet_shape b:prefix_target Yhd[](quiet_body b)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yoy(quiet_op b))))(quiet_tail b)) /\
hasc(strlit "generic_call")(quiet_tail b)=false/\
excludes_site(Yn8[strlit "generic_call"])(fun _=>true)(YdM(quiet_body b))=true/\
excludes_site read_mark(fun f=>named(strlit "generic_call"::YWK)f||read_safe f)(quiet_body b)=true/\
keeps_key(strlit "cur_cont")Ymw(YdM(quiet_body b))=true.
Proof. destruct b;vm_compute;repeat split;reflexivity. Qed.
Theorem YlOI b(h x:S)c a:lreach(quiet_body b)h c x ->YN c(strlit "generic_call")a ->a=fst(YkC(Yoy(quiet_op b))) /\exists pre,evaluate(YdM(quiet_body b),h)=(None,pre) /\Yy pre=Yy x.
Proof.
intros L Here.
destruct(read_quiet_shape b)as(Cut&N1&Fr&_).
destruct(cut_state(Yn8[strlit "generic_call"])Yhd ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(quiet_body b)_ h c x Cut Fr(Yxc[strlit "generic_call"]_ _ _ Here eq_refl)L)as(v&pre&In&_&_&Run&Same).
destruct(YgU _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls&rt&val&t&_&_&_&_&Tail)].
- destruct Here as[_ E];split;[first[exact E|exact(eq_sym E)]|exists pre;auto].
- exfalso;exact(YgF _ _ _ _ _ _ Tail Here N1).
Qed.
Theorem YlOJ b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->reached YA s(quiet_body b)h ->Yl h=Yl s ->Yxx(quiet_body b)h.
Proof.
intros D start U Prior OH Site Begin Late Hit Eq;pose proof OH as(_&Bank&_).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yep x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeX h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(read_quiet_shape b)as(_&_&_&Ok&Kc).
refine(ready_lexical(strlit "generic_call"::YWK)(quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;apply orb_true_iff in N as[N|N].
2:{ assert(Bd:quiet_body b=Yi(Yid(quiet_op b)))by(destruct b;reflexivity).
apply existsb_exists in N as(g0&Ing&Eg0);apply bool_decide_spec in Eg0;subst g0.
rewrite Bd in Hit,L.
exact(YlOH(quiet_op b)input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior OH Site Begin Late
ltac:(destruct b;auto)Hit Eq f c y args p ls rt Ing L Here En). }
apply bool_decide_spec in N;subst f.
destruct(YlOI b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybo)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybo g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybo,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywe input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:YaA(quiet_op b)=guestFn_op_staticcall \/YaA(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(YaA(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yar _ _(proj2 active_writer_table)(YdM(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymd g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFY(quiet_op b)y vs Ybo ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_ready g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(Yez input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma YlOK b f k:bodyof f=quiet_body b ->YlNz f k.
Proof.
intros B;unfold YlNz,opcode_place;rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds Yr1)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(YlOJ b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem YlOL:YlNz(strlit "op_delegatecall")244.
Proof. apply(YlOK true);vm_compute;reflexivity. Qed.
Theorem YlOM:YlNz(strlit "op_staticcall")250.
Proof. apply(YlOK false);vm_compute;reflexivity. Qed.
End Q1o.
Module Q4c.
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
Import QbgQ Qfa Qb0 Qan QaJ Qap QS1 QFy Qaj Qgv Quu QQ QbS Qbk Qab Qai QJ Qah Q98 QTG QUV Qaa QN Qaq QkC QG Qad QdX QuA Qcr6 QAK Q1y Q7L Qee QBm Q6i QVS QaR QL9 QgB QHS Q1o QNu QBk Qyg.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Import SiteTracker.
Definition Y4m:prog 64:=Yi guestFn_op_selfbalance.
Definition YlON:prog 64:=DecCall(strlit "a")One(strlit "get_account")[YHZ]balance_tail.
Example self_checked:hasc(strlit "get_account")YtF=false/\hasc(strlit "get_account")balance_tail=false/\
excludes_site read_mark(fun f=>named[strlit "get_account"]f||read_safe f)Y4m=true/\
keeps_key(strlit "ev")Ymw YtF=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlOO {F} a b(s u:state 64 F)q:lreach(Seq a b)s q u ->q=Seq a b \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(YfS7 _ _ _ _ R)as[[->_]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma YlOP:Y4m=Seq YtF YlON.
Proof. vm_compute;reflexivity. Qed.
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlOQ input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->reached YA s Y4m h ->Yl h=Yl s ->Yxx Y4m h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct Core as(b1&t1&B1&T1&Cache&Reads);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-.
assert(Active:YF s ev)by exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))Eg)Ev).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YfP bs tx msg fence first s h ev Eq Ta)as(cm&target&Pt&Name&Key&Lm).
assert(Ah:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Active).
destruct self_checked as(N1&N2&Ok&Ke).
refine(ready_lexical[strlit "get_account"]Y4m h(proj1 Mh)Ok _).
intros f c y args b ls rt N L Here En.
assert(f=strlit "get_account")as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
rewrite YlOP in L.
assert(Pick:exists mid,evaluate(YtF,h)=(None,mid) /\lreach YlON mid c y).
{ destruct(YlOO _ _ _ _ _ L)as[->|[In|(mid&Fee&In)]];
[contradiction Here|exfalso;exact(YgF _ _ _ _ _ _ In Here N1)|exists mid;auto]. }
destruct Pick as(mid&Fee&In).
destruct(YgU _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)];
[|exfalso;exact(YgF _ _ _ _ _ _ Tail Here N2)].
assert(args=[YHZ])as ->by(destruct Here as[_ E];first[exact E|exact(eq_sym E)]).
pose proof(YQ _ _ _ _ Fee Mh)as Mm.
assert(b=Yi guestFn_get_account)as ->by(rewrite(Qci.entry_body mid _ _ _ _ _(proj1 Mm)En);reflexivity).
set(en:=set_locals ls(dec_clock mid)).
pose proof(YiB0 h mid en ev Mh Ah Fr Fee eq_refl)as Outer.
pose proof(Yi5V s h en ev(YRf s h ev(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq))Outer)as All.
destruct(All)as(Dom&B&Keep&Words).
assert(Ae:YF en ev).
{ change(YF mid ev);unfold YF.
rewrite(Yar _ _(proj1 active_writer_table)(YtF,h)(proj1 Mh)Ke _ _ Fee);exact Ah. }
pose proof(YFg ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en(conj Active(conj Runtime(conj Cache Reads)))Keep(eq_trans Ae(eq_sym Active))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
destruct EnIx as(_&Live&_&Re).
pose proof(proj2(YBT h en ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YzR s h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)Runtime)Outer))as Pass.
pose proof(Ywn bs tx msg fence first en target(Ylu bs tx msg fence first h en target Pass Key)Re)as Query.
assert(Phase:YGz true en tx target).
{ destruct Query as[[Lo|Hi]|[R _]].
- left;right;exact(Yi3u en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target Live Re Lo).
- left;left;exact(conj(proj1 Re)Hi).
- right;exact R. }
assert(Rng:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lm as[->|Q];[left|now right].
pose proof Runtime as(hp0&_&_&_&_&_&Cap&_&_&_&Fit1&CapEnd&_).
change(w2n Yz)with scratchStart in Cap;lia. }
assert(PtM:Yj mid ev 112=panSem.Word cm).
{ unfold Yj;rewrite(Y9o h mid ev None _ Mh Ah);[exact Pt| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(NaM:Yj mid cm 32=panSem.Word target).
{ unfold Yj;rewrite(Y9o h mid ev None _ Mh Ah);[exact Name| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Rng as[Rng|Rng];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Rng;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YlNq en(proj1(YQ _ _ _ _ Fee Mh))(YlNl bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target en(conj Live(conj Phase _)))).
pose proof En as(vs&Args&Look&_).
rewrite(Yfb4 mid ev cm target vs Mm Fr Ae PtM NaM Args)in Look.
rewrite(proj1 Mm)in Look;unfold lookup_code in Look.
assert(Dg:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite Dg in Look;destruct(andb _ _)in Look;[|discriminate Look];injection Look as<- _.
unfold Ya,en;cbn[set_locals locals];reflexivity.
Qed.
End Heads.
Theorem YlOR:YlNz(strlit "op_selfbalance")71.
Proof.
unfold YlNz,opcode_place.
assert(B:bodyof(strlit "op_selfbalance")=Y4m)by(vm_compute;reflexivity);rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds Yr1)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
exact(YlOQ input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Hit Eq).
Qed.
End Q4c.
Module QdbH.
Import Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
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
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import Qde QgC Qey QbO QbV Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU Qar.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu Qau Qcw QcM Qlw QoU Qh8 Qk9 QdE QkJ QaJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QbK QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh QJ Qac Qil Qb4 QmL Qct Qaa Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qaj Qta QQ Qai Que QN QjE QG QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR.
Import panSem.
Import Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qaj QQ Qh2.
Import QaJ Qde FrameIterationWork QbZ QpK Qcg.
Import QAj QzB QBI QAC QzR QBy Qli.
Import Qzr QjK Qug IRBackCapBuilderShift QXH Qrc QeO Qn2 QvG.
Import QdbG QbSh Q3s QHO Ql0 Qyg QNu Q1o Q4c.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst evaluate_decls.
 
Definition YNz:list(funname*N):=[(strlit "op_call",241);(strlit "op_callcode",242);(strlit "op_delegatecall",244);(strlit "op_staticcall",250);(strlit "op_selfbalance",71);(strlit "op_selfdestruct",255)].
Lemma YlOS:List.Forall(fun c=>YlNz(fst c)(snd c))YNz.
Proof. repeat constructor;[exact YlO2|exact YlO3|exact YlOL|exact YlOM|exact YlOR|exact YlOG]. Qed.
 
Definition numbers(p:prog 64):list N:=List.map(fun e:exp 64=>match e with panLang.Const w=>1+w2n w|_=>0 end)(fst(Qk7.YkC p)).
Fixpoint same_numbers(a b:list N):bool:=match a,b with[]%list,[]%list=>true|cons x a,cons y b=>(x=?y) &&same_numbers a b|_,_=>false end.
Definition Ysh f(p:prog 64):bool:=Ypk p(bodyof f) &&same_numbers(numbers p)(numbers(bodyof f)).
Lemma YDq f p:Ysh f p=true ->Ypk p(bodyof f)=true.
Proof. intro H;apply andb_true_iff in H as[H _];exact H. Qed.
Definition pick(l:list(funname*list funname))f:list funname:=match List.find(fun a=>bool_decide(fst a=f))l with Some a=>snd a|None=>[]end.
Definition code_family:=Eval vm_compute in List.map(fun c:funname*N=>(fst c,Yuf(bodyof(fst c))))YNz.
 
Definition YtL(f g:funname):bool:=true.
Example code_checks:List.forallb(fun c=>let f:=fst c in
round_check f(snd c) &&forallb(Yws[f](Ysh f)(YtL f))(functions guestAst) &&Qax.excludes_site(Ysh f)(YtL f)YU&&forallb(YaG(fun p=>Ypk p(bodyof f))(in_list(pick code_family f)))(functions guestAst) &&forallb(Qax.excludes_site(fun p=>Ypk p(bodyof f))(in_list(pick code_family f)))(YOO(bodyof f)) &&forallb(in_list(pick code_family f))(ep_callees(bodyof f)) &&Ysh f(bodyof f))YNz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlOT:covered_starts(fun _ _ s0 k=>Yjg 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YU h ->forall c,List.In c YNz ->forall z,reached YU h(bodyof(fst c))z ->Yxx(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yjg 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->Yxx(bodyof(fst c))h)_ YlOS)as All.
refine(YbT _ _ _(Yav _ _ covered_ground_holds(Yav _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(YAC start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yh)by exact(YjC start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YsZ[f](Ysh f)(YtL f)Th YU h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yh)by exact(YjC h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(Ywo _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(YDq _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
 
Theorem YlOU d C(region:prog 64)(rows:list Ydi):covered_starts(fun _ _ s0 k=>Yjg d s0 k ->forall s t,reached QG.entry_call(set_clock k s0)region s ->evaluate(region,s)=(None,t) ->List.Forall(Ydd C region s)rows) ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)region s ->evaluate(region,s)=(None,t) ->List.Forall(Ydd C region s)rows).
Proof.
intro A;refine(YkhR d _ _ A _).
intros input ctxt s0 k Cm B s t Hs Run.
pose proof(B(raised d s)(raised d t)(YGx d _ _ _ _ Hs)(YN4 d _ _ _ _ Run ltac:(discriminate)))as Rows.
refine(List.Forall_impl _ _ Rows);intros a Row ps body sh D x vs At M H Lo Sh Rg r u w E N W Al.
pose proof(YkhH _ _ _ _ Cm(Yn _ _ _ _ _ _ Hs At))as Cs.
refine(Row ps body sh D(raised d x)vs(YGx d _ _ _ _ At)M H Lo Sh Rg r(raised d u)w(YN4 d _ _ _ _ E N)N _ Al).
rewrite(YkhQ _ d body x Cs);exact W.
Qed.
End QdbH.
