From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0001 ProofBatch0034 ProofBatch0004 ProofBatch0015 ProofBatch0012 ProofBatch0025 ProofBatch0003 ProofBatch0035 ProofBatch0156 ProofBatch0158 ProofBatch0155 ProofBatch0154 ProofBatch0120 ProofBatch0119 ProofBatch0068 ProofBatch0010 ProofBatch0019 ProofBatch0024 ProofBatch0006 ProofBatch0161 ProofBatch0173 ProofBatch0008 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0002 ProofBatch0017 ProofBatch0018 ProofBatch0041 ProofBatch0044 ProofBatch0043 ProofBatch0020 ProofBatch0042 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0023 ProofBatch0038 ProofBatch0076 ProofBatch0072 ProofBatch0039 ProofBatch0163 ProofBatch0159 ProofBatch0021 ProofBatch0125 ProofBatch0078 ProofBatch0029 ProofBatch0051 ProofBatch0047 ProofBatch0040 ProofBatch0028 ProofBatch0054 ProofBatch0059 ProofBatch0074 ProofBatch0060 ProofBatch0139 ProofBatch0067 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0126 ProofBatch0085 ProofBatch0075 ProofBatch0134 ProofBatch0070 ProofBatch0065 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0061 ProofBatch0037 ProofBatch0073 ProofBatch0046 ProofBatch0053 ProofBatch0080 ProofBatch0036 ProofBatch0140 ProofBatch0118 ProofBatch0142 ProofBatch0087 ProofBatch0132 ProofBatch0141 ProofBatch0130 ProofBatch0127 ProofBatch0144 ProofBatch0148 ProofBatch0146 ProofBatch0150 ProofBatch0151 ProofBatch0081 ProofBatch0090 ProofBatch0113 ProofBatch0111 ProofBatch0091 ProofBatch0106 ProofBatch0055 ProofBatch0077 ProofBatch0056 ProofBatch0022 ProofBatch0049 ProofBatch0117 ProofBatch0095 ProofBatch0088 ProofBatch0057 ProofBatch0050 ProofBatch0045 ProofBatch0082 ProofBatch0160 ProofBatch0164 ProofBatch0063 ProofBatch0089 ProofBatch0094 ProofBatch0093 ProofBatch0098 ProofBatch0102 ProofBatch0092 ProofBatch0131 ProofBatch0103 ProofBatch0104 ProofBatch0105 ProofBatch0112 ProofBatch0157 ProofBatch0153 ProofBatch0152 ProofBatch0084 ProofBatch0064 ProofBatch0169 ProofBatch0030 ProofBatch0009 ProofBatch0083 ProofBatch0170 ProofBatch0165 ProofBatch0066 ProofBatch0058 ProofBatch0123 ProofBatch0099 ProofBatch0100 ProofBatch0147 ProofBatch0121 ProofBatch0122 ProofBatch0116 ProofBatch0086 ProofBatch0135 ProofBatch0166 ProofBatch0031 ProofBatch0101 ProofBatch0124 ProofBatch0097 ProofBatch0107 ProofBatch0096 ProofBatch0071 ProofBatch0033 ProofBatch0136 ProofBatch0162 ProofBatch0079 ProofBatch0172 ProofBatch0149 ProofBatch0145 ProofBatch0133 ProofBatch0171.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation Parameters.
From Stdlib Require Lia Relations ZArith List FunctionalExtensionality Logic.FunctionalExtensionality.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
Module Qdtj.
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
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qat QaE Qpn Qaf Qao Qau QgE.
Import QdL9 QdLC QdPr QdJU QdIp QTz QpJ Qke QhT Qek Qel Qe4 Qim Qni QkE QdJT QbC QlZ Qbc QaO QaT Qcl Qbj QU QdKN QdKo Qfg QcS Qn2 QeO QtT Qqx Qab.
Import QdPs QdPt.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdPu Q3u Qdtg Qdti Qdth.
Definition Ywx:N:=10000000000000.
Definition del_paid_price:N:=Eval vm_compute in paid_scan(below(strlit "i")YkYr)deletion_row(Yl1u item_price)live_row Ykmk.
Lemma del_paid_is:paid_scan(below(strlit "i")YkYr)deletion_row(Yl1u item_price)live_row Ykmk=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
Theorem deletions_paid:Yjx YGd YEY ->YLF ->covered_starts(fun _ _ s0 k=>Yb3 Ywx QG.entry_call(set_clock k s0)QdJU.YkYt del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>YkZ0(set_clock k s0)Ykmk))by(refine(YbT _ _ _(Ykn8 YcZ Yfy));intros input ctxt s0 k H u R _;exact(H u R)).
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _(Yklk A B) (Yav _ _ Dels YlsN)))).
intros input ctxt s0 k(Facts& (L&_) &Count&Live);unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(YIb QG.entry_call(set_clock k s0)Yq7 L)as E.
rewrite<-del_paid_is;refine(Yl21 _ M Ywx item_price live_row Ykmk _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps&rt&D);exact(E _ ps Yl1v rt item_price D Yl22).
- exact(YlsP _ _ L Live).
Qed.
End Qdtj.
Module Qdtk.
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
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy.
Open Scope N_scope.
Import QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Import Qac Qek Qel Qe4 QCf Qam Qaf QU0 QdM4 QdM5 QdM6.
Open Scope N_scope.
Import QdM7 QdU6 QGg Qfg QdUf QdYY QdYf QdYg QdYr QdYq.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition fixed_builder:N:=Eval vm_compute in YNx scan_base.
Lemma builder_add d:YNx(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YNx scan_base);unfold YNx.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->forall d,(forall z,reached Yai sys YbJ z ->room sys<=room z+d) ->Yb3 YlHg Yai sys(Yi guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _(Yksq YcZ Yfy)
(Yav _ _(Ykso YcZ Yfy)(Yav _ _(transaction_delta YcZ Yfy) (Yav _ _ economical_rate YlGr)))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Bound s At Ms Hs.
change(reached Yai sys YnQ s)in At;change(Yff YlHg s YnQ(fixed_builder+scan_byte*d)).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Yksm sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta YlHg sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YKr witness_rate YlHg x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(Ylh _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal x y r w(Yn _ _ _ _ _ _ Rs Rx)Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
End Facts.
Print fixed_builder.
Print scan_base.
End Qdtk.
Module Qdtl.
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
 
Import Q6p QdZ9 QdZB QdZC QdZE QdZI QdZD.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start Yno u ->0+1+1<=clock u ->Yo u array ->funded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(YgD start M B(YgE _(proj1 M)Sites))as(U0&P0).
destruct(Ycp _ _ _ U0 P0)as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(Yy1 input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YlIa input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Definition slot_room:N:=8186.
Definition address_limit:N:=13097.
Definition row_counts(start:state 64 HostMemory.HostMemory):=
(forall m goal x,YkYP m goal YDl Yno ->spine_slot m(strlit "nal")YXp=true ->m Yno=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,YkYP m goal(Yfd "al_keys")YuZ ->spine_slot m(strlit "nkeys")YuZ=true ->goal<>YuZ ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _ YkOq covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yno u ->Yo u array ->YhoX u array).
{ intros u array Ru Hp;apply(YkOr 2 start u array);refine(Rows0(Yf0 2 u)array(YlO 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YkYQ start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybwp start u Yno M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:funded_count u)by exact(Decoded(Yf0 2 u)array(YlO 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yno in P0.
inversion P0;subst;[exfalso;unfold Yno in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YXp _|-_=>assert(Edge:child_run Yno u YXp(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold Yno;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybwm u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(YxA _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yz)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&_& (p&c&ws&_&Q&_&_&Fund) &Tag&Field).
rewrite Field in Q;injection Q as<-;specialize(Fund Tag);rewrite w2n_n2w,N.mod_small in Fund by lia;lia.
- intros m goal x Route Slot Off R;destruct(YkYQ start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeG _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybwp start u Yno M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_room).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YemL u t array Cu H Fit Nal Way)|unfold slot_room;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
assert(Ct:funded_count u)by exact(Decoded(Yf0 2 u)array(YlO 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n' &Nal' &Fit' &Rows').
unfold Ya in Nal';rewrite Nal in Nal';injection Nal' as Eq;rewrite !N.mod_small in Eq by lia;subst n'.
destruct(Rows' ltac:(lia))as(t0&Tx' &Price&Tag&_).
unfold Ya in Tx';rewrite Tx in Tx';injection Tx' as<-.
exact(YlIV u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(conj Price(conj Tag(conj Wide Slot216)))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(YxA _ _ _ _ _ _ Path Slot);exact Kc.
+exact Lc.
Qed.
 
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYe(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYg(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YkYd s ->q<>YkYd ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m YkYX YkYd)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYf(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y7m warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYh as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y7m copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYi as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y7m YkYX YkYd)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct YkYj as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:Yb2 QG.entry_call start warm_body row ->Yb2 QG.entry_call start warm_loop(scan_cost(below(strlit "i")YkYZ)warm_body row(address_limit+1)).
Proof.
apply YkOv;[discriminate|exact(YkYl)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YkYZ in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Ycdr(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold YkYZ;cbn[eval OPT_MMAP];pose proof(YkYk x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:Yb2 QG.entry_call start YX1 row ->Yb2 QG.entry_call start copy_loop(scan_cost(below(strlit "i")YkYa)YX1 row address_limit).
Proof.
apply YkOv;[discriminate|exact(YkYm)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "nal")YX1 st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYk x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:Yb2 QG.entry_call start YkYc row ->Yb2 QG.entry_call start YkYd(scan_cost(below(strlit "i")YkYb)YkYc row slot_room).
Proof.
apply YkOv;[discriminate|exact(YkYn)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "nkeys")YkYc st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYk x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs,slot_room in*;lia].
Qed.
End Loops.
End Qdtl.
Module Qdtm.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import Qzi QdJ0 Qyn QdJ1 QdJR QaGD Q4P QZw.
Import QdJS Qqx QdJT.
 
Definition YlsQ:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nal")))
(Dec(strlit "acc2")One(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 208)]);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 24)]])
(Dec(strlit "ns")One(panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 16)]))
(Dec(strlit "j")One(panLang.Const(n2w 0))
(Seq YkYI(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))))).
Lemma YlsR:copy_loop=YlsQ.
Proof. vm_compute;reflexivity. Qed.
Definition YlsS:N:=2*10^12.
Definition YlsT(ak k:word 64)m t a:=chain(ak+k*n2w 52)%w 52 m/\a<=1000+3000*m+9000*t.
Lemma YlsU t n:t<2^63 ->n<2^63 ->(if word_cmp asm.Less(n2w t:word 64)(n2w n)then n2w 1 else n2w 0:word 64)<>n2w 0 ->t<n.
Proof.
intros T N0 H;rewrite(QdLQ.small_less t n T N0)in H;destruct(N.ltb_spec t n);[assumption|contradiction H;reflexivity].
Qed.
Theorem YlsV F(s:state 64 F)r n:mapped s ->Ya s(strlit "i")(n2w r) ->Ya s(strlit "nal")(n2w n) ->r<=n ->n<=20000 ->QcT.YbM s copy_loop YlsS.
Proof.
intros M Hi Hn Le Small;rewrite YlsR.
destruct(YkPJ F s[strlit "tx";strlit "al_keys";strlit "k"])as(vs&L&En).
destruct vs as[|tx[|ak[|k[|? ?]]]];try discriminate L;clear L.
refine(goes_work F YkYL 40 YlsQ s((strlit "i",ValWord(n2w r))::(strlit "nal",ValWord(n2w n))::ZIP([strlit "tx";strlit "al_keys";strlit "k"],[tx;ak;k]))YlsS(YkYM F)M _ _).
{ intros x v u A B;cbn[assoc]in A.
destruct(Yey x(strlit "i"))as[->|_];[injection A as<-;unfold Ya in Hi;rewrite Hi in B;injection B as<-;reflexivity|].
destruct(Yey x(strlit "nal"))as[->|_];[injection A as<-;unfold Ya in Hn;rewrite Hn in B;injection B as<-;reflexivity|].
exact(En x v u A B). }
intros w Ws;clear M Hi Hn En Ws s;unfold YlsS;change(2*10^12)with 2000000000000.
cbn[ZIP];unfold YlsQ,YkYI,YkYL.
destruct tx as[[tx]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(Yfm(fun l _ a=>exists m t,l=[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m)%w)] /\t<=n/\YlsT ak k m t a)).
1:{ exists 0,r;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[exact Le|split;[left;reflexivity|unfold after;lia]]]. }
intros l u a(m&t& -> &Lt&Ch&Co);pose proof(YkXz _ 52 m eq_refl Ch)as Top;unfold Yje in Top.
reduce;split;[cbv beta;unfold YlsT,after in*;lia|split;intro G;walk].
all:cbv beta;unfold YlsT in*.
all:try(apply YlsU in G;[|lia|lia]).
all:try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>match E with(strlit "j",_)::(strlit "ns",?ns)::(strlit "acc2",?acc)::_=>apply(Yfm(fun l _ b=>exists m1 jj,l=(strlit "j",ValWord jj)::(strlit "ns",ns)::(strlit "acc2",acc)::[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m1)%w)] /\chain(ak+k*n2w 52)%w 52 m1/\b<=2000+3000*m1+9000*t));
[eexists m,_;split;[reflexivity|split;[exact Ch|unfold after in*;lia]]|]end end).
clear dependent a. intros l1 u1 b1(m1&jj& -> &Ch1&Co1);pose proof(YkXz _ 52 m1 eq_refl Ch1)as Top1;unfold Yje in Top1.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G1;walk].
all:cbv beta;try solve[nums].
all:try(lazymatch goal with S:copied[Val(Word(?x+(?y+n2w ?mm)*n2w 52)%w);_;_]_,C:chain _ 52 ?mm|- exists _ _,_=>exists(mm+1);eexists;split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]];cbn[copied]in S;let P:=fresh "P" in pose proof(YkY9 _ _ S ltac:(vm_compute;discriminate))as P;replace(x+(y+n2w mm)*n2w 52)%w with(x+y*n2w 52+n2w(52*mm))%w in P by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia);apply(YkXy _ 52 mm eq_refl C P);change(2^63)with 9223372036854775808;lia end).
exists m1,(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|split;[exact Ch1|nums]]].
}
all:match goal with|- goes _ _(While _ _) (_::_::?R)_ _ _ _ _ _=>apply(Yfm(fun l _ a=>exists t,l=(strlit "i",ValWord(n2w t))::(strlit "nal",ValWord(n2w n))::R/\t<=n/\a<=1000+9000*t));
[exists r;split;[reflexivity|split;[exact Le|unfold after;lia]]|]end.
all:intros ? ? ? (t& -> &Lt&Co);reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try(apply YlsU in G;[|lia|lia]);try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E _ ?a0 _ _ _ _=>apply(Yfm(fun l _ b=>l=E/\b=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;try solve[nums]]]end).
all:try(exists(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|nums]]).
Qed.
End Qdtm.
Module Qdtn.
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
Import Q6p QdZ9 QdZB QdZC QdZE QdZI QdZD QdIp QdJT Qdtl.
 
Section Loop.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Local Definition cursor_at(st:state 64 HostMemory.HostMemory):=exists j n,Ya st(strlit "i") (n2w j) /\Ya st(strlit "nal") (n2w n) /\j<=n/\n<=address_limit.
Lemma YlsW s:reached QG.entry_call start copy_loop s ->cursor_at s.
Proof.
refine(YkOu QG.entry_call start(below(strlit "i")YkYa)YX1 cursor_at _ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(copy_entry start M q u x R E No)as(Z&y&Ry& ->);destruct(copy_count start Counts _ Ry)as(n&H&Le).
exists 0,n;split;[exact Z|split;[|split;[lia|exact Le]]].
exact(YkYk y(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H).
- intros x v t r _(j&n&Hj&Hn&Le&Fit)G Nz _ Run Way.
assert(Small:n<2^63)by(unfold address_limit in Fit;change(2^63)with 9223372036854775808;lia).
assert(En:eval x YkYa=Some(ValWord(n2w n)))by exact Hn.
assert(Wn:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkOO x(strlit "i")YkYa j(n2w n)v Hj En ltac:(lia)ltac:(rewrite Wn;exact Small)G Nz)as Lt;rewrite Wn in Lt.
pose proof(Yarx _ _ _ YkYm(dec_clock x)(n2w j)Hj)as X;rewrite Run in X.
exists(j+1),n;split;[|split;[exact(Ycdr(strlit "nal")YX1 x t r _(proj1(proj2 loop_shapes))Way En Run)|split;[lia|exact Fit]]].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X].
Qed.
Theorem YlsX:Yb2 QG.entry_call start copy_loop Qdtm.YlsS.
Proof.
intros s r t k R Ms;destruct(YlsW s R)as(j&n&Hj&Hn&Le&Fit).
exact(Qdtm.YlsV _ s j n Ms Hj Hn Le ltac:(unfold address_limit in Fit;lia)r t k).
Qed.
End Loop.
End Qdtn.
Module Qdto.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import Qzi QdJ0 Qyn QdJ1 QdJR Qam QDi QdKN QkE.
 
Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl")))
(DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)]
(Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]])))
(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=622099160000.
Definition log_loop_price:N:=2421*10^18.
Definition push_specs:specs:=[(strlit "lst_push",Ygf push_price)].
Lemma YlsY:FLOOKUP Yh(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yi guestFn_lst_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlsZ F:@spec_ok F(strlit "memcpy") (Ygf 622099159000).
Proof.
intros ps body sh D s w vs kx kr M W L S[Hx Hr].
refine(Qzi.YkRy F _ _ _ D _ _ _ kx kr M W L S _).
assert(A:match vs with[_;_;panSem.Val(Word n)]=>YiL(w2n n)|_=>0 end<=622099159000).
{ destruct vs as[|a[|b[|[[n]|?|? ?][|? ?]]]];unfold YiL,Yje;lia. }
split;[intros;apply Hx;lia|intros;apply Hr;[lia|exact I]].
Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yi guestFn_lst_push));[tables;[exact(YY3 F)|exact(YlsZ F)]|exact YlsY|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[l]|?|? ?] [|[[sz]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
all:unfold guestFn_lst_push;walk;try solve[apply Hx;unfold push_price,after in*;lia|apply Hr;[unfold push_price,after in*;lia|exact I]].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YiL,Yje in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Yci F YI log_loop log_loop_price.
Proof.
refine(YsU F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(2421*10^18)with 2421000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(Yfm(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m/\a<=2000+622099161000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkXz _ 8 m eq_refl Ch)as Top;unfold Yje in Top.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in*;lia].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in*;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w|- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite<-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkXy _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(Yfm(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End Qdto.
Module Qdtp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaaV.
Definition Ylsa(p:prog 64):=match p with|Seq panLang.Skip(DecCall nm _ _ _ _)=>bool_decide(nm=strlit "ak")|_=>false end.
Definition Ylsb:=spine_route Ylsa YOG.
Definition Ylsc:=fold_left Yqn(map strlit["tx_is_blob";"tx_is_setcode";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";"msg_new"])Ybcc.
Lemma Ylsd {F} low:@YsC(YaJ low)F Ylsc.
Proof. exact(YoE Yqn(@YsC(YaJ low)F)
(@YCP(YaJ low)(YsP low)F)_ _(Ybcd low)). Qed.
Lemma Ylse:unique_route Ylsb Ylsa YOG Ybdz.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylsf:arena_check Ylsc(before_mark Ylsa YOG)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylsg {F}(s t:state 64 F)keys n stop:mapped s ->Yo s stop ->w2n keys+52*w2n n+8<=w2n stop<=w2n Yz ->Ya s(strlit "al_keys")keys ->Ya s(strlit "nkeys")n ->follows_route Ylsb YOG s Ybdz t ->Ya t(strlit "al_keys")keys/\Ya t(strlit "nkeys")n/\
exists h,Yo t h/\w2n keys+52*w2n n+8<=w2n h<=w2n Yz.
Proof.
intros M Hp Bound Keys Nkeys Path;pose proof(proj1 M)as C.
split;[unfold Ya;rewrite(Ymc _ _ _ _(strlit "al_keys")s t Ylse eq_refl C Path);exact Keys|].
split;[unfold Ya;rewrite(Ymc _ _ _ _(strlit "nkeys")s t Ylse eq_refl C Path);exact Nkeys|].
pose proof(YtK _ _ Ylsa _ _ s t Ylse eq_refl C Path)as P.
destruct(YfJ _ _ _ _ _ P)as(z&Run&Eq).
set(low:=w2n keys+52*w2n n+8).
assert(At:YaJ low(globals s))by(exists stop;auto).
pose proof(YpQ _(YsP low)_(Ylsd low)_ Ylsf s z None M At Run Logic.I)as H.
pose proof(f_equal snd Eq)as G;change(globals z=globals t)in G;unfold YaJ in H;rewrite G in H;exact H.
Qed.
End Qdtp.
Module Qdtq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import QlD Ql6 Qtq QXt Qaa6 Qab Q6o QaRd Q6V.
Lemma Ylsh {F}(s last:state 64 F)tab m:mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->w2n m+176<=w2n tab ->follows_route[binding_tail;seq_second;seq_second]Ybch s Y4t last ->Ybcl last m.
Proof.
intros M Hp Base Lim Al Room Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(Yma _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YbWW entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
pose proof(Ybcb entry z tab(n2w 20)(n2w 64)_(proj1 M)Hp Lim eq_refl eq_refl ltac:(reflexivity)Body)as Storage.
assert(Init:YaJ 0(globals entry))by(exists tab;split;[exact Hp|lia]).
pose proof(Y2v entry z _ _ 0 Ybcj M Init Body(or_intror(ex_intro _ _ eq_refl)))as Top.
pose proof(Ybcf z tab keys nodes order(n2w 0)20 24 64 Lay Storage Top)as Back.
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>exact(proj1(Ybcm st t tab keys nodes order m(YQ _ _ _ _ Body M) (YaS _ _ _)Room(conj Lay H)Empty Back E))end.
Qed.
Theorem Ylsi {F}(start last:state 64 F)m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y4t last ->Ya last(strlit "m")m ->Ybcl last m.
Proof.
intros M Base At Msg.
destruct(YeG _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(MuMsg:Ya u(strlit "m")m)by(unfold Ya;rewrite<-(Ymc _ _ _ _(strlit "m")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Msg).
pose proof Path as Steps;rewrite(proj1 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Tail).
pose proof Site as Su;rewrite(proj1 address_constructor_syntax)in Su.
pose proof(reached_child _ _ _ _ _ _ Su Edge)as Bind.
destruct(YbvZ start v Ybch M Base eq_refl Bind)as(tab&Hp&Lo&Hi&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(Ybci,u)=(None,v) |- _=>destruct(Ybl _ _ _ _ E)as(_&G);assert(Hu:Yo u tab)by(unfold Yo in*;rewrite<-G;exact Hp);exact(Ylsh v last tab m(YQ _ _ _ _ E Mu)Hp Lo Hi Al(Ycbp start u m tab M Base Site MuMsg Hu)Tail)end.
Qed.
End Qdtq.
Module Qdtr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V.
Theorem Ylsj {F}(start s t:state 64 F)tab m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YQq s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd2j s tab ->YbvX s tab ->follows_route[seq_second;seq_second]YQq s Ybdz t ->Ya t(strlit "aa")tab/\Yd2j t tab/\Yj t m 40=Yj s m 40.
Proof.
intros M Base At Aa Low Table(array&n&A&Nl&Bound)Prefix.
pose proof(path_mapped _ _ _ _ M At)as Map.
assert(Heap:YbvW YQq s tab).
{ intros v Site;destruct(Ybe7 start s tab M Base At Aa v Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(Ybva start s v hp M Base At Site Hp)))). }
rewrite(proj1 access_commands)in Prefix;destruct Prefix as(r&v& [= <-] &Reset&b&z& [= <-] &Loop&_& <-).
inversion Reset;subst;match goal with E:evaluate(Assign _ _ _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
lazymatch type of Loop with child_run _ ?st _ _=>set(en:=st)in*end.
inversion Loop;subst.
assert(Reach:reached YQq s access_loop en).
{ rewrite(proj1 access_commands);eapply reached_child;[eapply reached_child;[apply reached_root|exact Reset]|apply seq_left_run]. }
lazymatch goal with E:evaluate(access_loop,en)=(None,?u) |- _=>apply(Yd2x _ _ tab m array n Heap(Ybvb start s tab M Base At Aa)0 en u Reach Map ltac:(apply Yat;[discriminate|exact Aa])Low Table);
[apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact Nl]|apply YaS|apply N.le_0_l|exact Bound|exact E]end.
Qed.
Theorem Ylsk {F}(start s u t:state 64 F)m tab:mapped start ->base_addr start=n2w sourceBase ->Ybvo start ->reached QG.entry_call start Y4t s ->Ybcl s m ->Ya s(strlit "m")m ->Ya s(strlit "aa")tab ->follows_route Ybdt Y4t s YQq u ->follows_route[seq_second;seq_second]YQq u Ybdz t ->Ya t(strlit "aa")tab/\Yd2j t tab/\Yj t m 40=Yj s m 40.
Proof.
intros M Base Inputs Site Init Msg Aa Warm Rows.
pose proof(path_mapped _ _ _ _ M Site)as Map.
destruct(Ybdw start M Base s tab Site Aa)as(base&Ptr&Space).
destruct(Yd31 start s u m base tab M Base Site Map Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&Gas).
pose proof(Ybvl s u tab m base Map Init Aa Ptr Space Warm(Ybvp start s m tab M Base Inputs Site Init Msg Aa))as Array.
destruct Init as(a&ks&ns&ord&A&Low&Rest);unfold Ya in A;rewrite Aa in A;injection A as<-.
destruct(Ylsj start u t tab m M Base(Yn _ _ _ _ _ _ Site(YdJ _ _ _ _ _ Warm))Au Low(Yd2l u tab keys nodes order L)Array Rows)as(Af&End&G).
exact(conj Af(conj End(eq_trans G Gas))).
Qed.
End Qdtr.
Module Qdts.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaf Qaa Qah Qbr QaM.
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg Q0N Q6p QaGF QZw QZ Qb1r QaC Qb2k Qkg QuT QbI Qbc Qcf QaGC Qcd QGs Q7O Q8T Q9a Qa0 Qb2i Qtq Q6o Q8F Qv6 Qrj Q2K Q2U QiU Qbz Qxx Qb2l Q6U Q6V Qdtq Q6G.
Definition Ylsl:=spine_route Ybcn Yenl.
Example message_to_sender_route:unique_route(binding_tail::Ylsl)Ybcn YYW Y4t/\slot_route(strlit "m")Ylsl Yenl=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylsm {F}(start s:state 64 F):mapped start ->reached QG.entry_call start Y4t s ->exists m,Ya s(strlit "m")m.
Proof.
intros M Site;destruct message_to_sender_route as(U&Frame).
destruct(YeG _ _ _ _ _ _ U(proj1 M)Site)as(en&Origin&q&u& [= <-] &Edge&Tail).
pose proof(YP _ _(proj1 M)_ _ Origin)as C.
destruct(Yma _ _ _ _ _ _ _ _ en u U C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Call& ->).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj en _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(Ybvq(set_locals ls(dec_clock en))z val C Call)as(m&P& -> &_).
exists m;unfold Ya;lazymatch type of Tail with follows_route _ _ ?st _ _=>rewrite(Ymc Ylsl Ybcn Yenl Y4t(strlit "m")st s(proj2 U)Frame(Yfi _ _ _ _ C Edge)Tail);apply YaS end.
Qed.
End Qdts.
Module Qdtt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU Qaab QaaV Qaaa QaaW QaEo QQw Qaac Qdtp Qb2G.
Definition Ylsn(p:prog 64):=match p with|Seq(Assign Local _ _) (Seq(While(Cmp Less _(Var Local k))_)_)=>bool_decide(k=strlit "nkeys")|_=>false end.
Lemma Ylso:unique_route[seq_second;binding_tail]Ylsn Ybdz Yd3J.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdtt.
Module Qdtu.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaf Qaa Qah Qbr QaM.
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg Q0N Q6p QaGF QZw QZ Qb1r QaC Qb2k Qkg QuT QbI Qbc Qcf QaGC Qcd QGs Q7O Q8T Q9a Qa0 Qb2i Qtq Q6o Q8F Qv6 Qrj Q2K Q2U QiU Qbz Qxx Qb2l Q6U Q6V Qdtq Q6G Qdtr QaaG Qy8 Qdtp Qdts.
Example reached_address_rows_route:unique_route[seq_second;seq_second]Ylsa YQq Ybdz.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylsp {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Ybvo start ->reached QG.entry_call start Ybdz s ->exists aa,Ya s(strlit "aa")aa/\Yd2j s aa.
Proof.
intros M B Arrays Site.
destruct(YeG _ _ _ _ _ _ reached_address_rows_route(proj1 M)Site)as(v&V&Rows).
destruct(YeG _ _ _ _ _ _ Ybvk(proj1 M)V)as(w&W&Warm).
destruct(Ylsm start w M W)as(m&Msg).
pose proof(Ylsi start w m M B W Msg)as Init.
destruct Init as(aa&k&n&o&Aa&Room&Data).
assert(Init:Ybcl w m)by(exists aa,k,n,o;auto).
destruct(Ylsk start w v s m aa M B Arrays W Init Msg Aa Warm Rows)as(As&Layout&_).
exists aa;auto.
Qed.
End Qdtu.
Module Qdtv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU QaaV QaaW QaaX QaaY QaaZ Qg5 Qaaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V.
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
Import Qdf QbR Qfh Qa3 Qas QaI QmI QdSO Qrc Qfg QeO Q9g.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh source_work.
 
Lemma Ylsq {F}(s:state 64 F)tab cap keys nodes order pos next size lanes half:Y3v s tab keys nodes order size(8*lanes)cap pos next ->Ybce s keys nodes order cap ->2<=cap ->0<w2n next<=cap+1 ->w2n next=2*w2n pos ->cap=2*half ->sourceBase<=w2n tab ->YkF size ->1<=lanes ->exists hp r,Yx r=tab/\Yo s hp/\w2n hp<=w2n Yz/\w2n tab<=w2n hp/\Ybd s hp r.
Proof.
intros(Fresh&root&live&tag& [Route Link] &Before)(Ak&An&Ao&hp&Hp&Grow&Lim)Min Nx Two ->Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yx:=tab;Yau:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YJz;unfold YYS,table_stride,YcX;cbn[Yx Yau table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
right;exists pos,next;split;[split;[exact Fresh|exists root,live,tag;auto]|split;[lia|exact Two]].
Qed.
Lemma Ylsr {F}(s:state 64 F)tab keys nodes order size lanes half:fresh_layout s tab keys nodes order(n2w 0)size(8*lanes) (2*half) (n2w 1) ->Yd7 s tab ->Ybce s keys nodes order(2*half) ->1<=half ->sourceBase<=w2n tab ->YkF size ->1<=lanes ->exists hp r,Yx r=tab/\Yo s hp/\w2n hp<=w2n Yz/\w2n tab<=w2n hp/\Ybd s hp r.
Proof.
intros Fresh Empty(Ak&An&Ao&hp&Hp&Grow&Lim)Min Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yx:=tab;Yau:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YJz;unfold YYS,table_stride,YcX;cbn[Yx Yau table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
left;split;[exact(proj1 Fresh)|split;[exact(proj2 Fresh)|exact Empty]].
Qed.
Definition ready_table {F}(s:state 64 F)tab:=exists hp r,Yx r=tab/\Yo s hp/\w2n hp<=w2n Yz/\w2n tab<=w2n hp/\Ybd s hp r.
Lemma Ylss {F}(s:state 64 F)tab:sourceBase<=w2n tab ->Yd2j s tab ->ready_table s tab.
Proof.
intros Base(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even).
exact(Ylsq s tab cap keys nodes order pos next 20 3 half Link Back Min Nx Two Even Base ltac:(unfold YkF;auto)ltac:(lia)).
Qed.
Lemma Ylst {F}(s:state 64 F)tab:sourceBase<=w2n tab ->storage_table_state s tab ->ready_table s tab.
Proof.
intros Base[(keys&nodes&order&Fresh&Empty&Back)|(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even)].
- exact(Ylsr s tab keys nodes order 52 7 8 Fresh Empty Back ltac:(lia)Base ltac:(unfold YkF;auto)ltac:(lia)).
- exact(Ylsq s tab cap keys nodes order pos next 52 7 half Link Back Min Nx Two Even Base ltac:(unfold YkF;auto)ltac:(lia)).
Qed.
Lemma ready_heap {F}(s:state 64 F)tab:ready_table s tab ->has_heap s.
Proof. intros(hp&r&_&Hp&Lim&_);exists 0,hp;split;[exact Hp|lia]. Qed.
Lemma Ylsu {F}(s:state 64 F)tab:sourceBase<=w2n tab ->ready_table s tab ->room s<=251658241.
Proof.
intros Base(hp&r&_&Hp&Lim&Le&_);rewrite(YAd s hp Hp Lim);unfold sourceBase in Base;change(w2n Yz)with 2952790016 in*;lia.
Qed.
 
Definition insertion(name:varname)(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;e;Const(n2w 1)].
Lemma Ylsv {F}(s:state 64 F)name e tab:mapped s ->Ya s name tab ->ready_table s tab ->YeR 12 s(insertion name e) (YI(insertion name e)+(YwJ+0)).
Proof.
intros M Aa(hp&r&Addr&Hp&Lim&_&Ready).
apply alive_call;[exact M| |reflexivity|intros;discriminate|intros;discriminate].
intros body ls rt(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval s)[Var Local name;e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Aa;rewrite Aa in Args.
destruct(eval s e)as[v|];[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch goal with|- YeR _ ?x _ _=>set(en:=x)end.
refine(YlN9 12 en hp r(panSem.Word(n2w 1))ltac:(lia)_(ex_intro _ 0(ex_intro _ hp(conj Hp(conj(N.le_0_l _)Lim))))eq_refl).
split;[exact M|split;[unfold Ya;rewrite Addr;reflexivity|split;[exact Hp|split;[exact Lim|exact(QXo.YBu s en hp r eq_refl Ready)]]]].
Qed.
 
Theorem Ylsw {F} C g b(I:state 64 F ->N ->Prop)row fail:
(forall s n v r u k,I s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(b,dec_clock s)=(r,u) ->r<>Some TimeOut ->source_work YI b(dec_clock s)=Some k ->match r with None|Some panSem.Continue=>k+C*room u<=row+C*room s/\exists m,m<n/\I u m|_=>k<=fail end) ->forall n s r t,I s n ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work YI(While g b)s=Some k ->k<=YI(While g b)+(YI(While g b)+row)*n+fail+C*room s.
Proof.
intro Step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t J E Good k W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:Ck;[injection W as<-;lia|apply N.eqb_neq in Ck].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(Nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI b(dec_clock s))as[j Jw].
pose proof(Step _ _ _ _ _ _ J G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)Ck B Nt Jw)as Next.
rewrite<-Ya7,Jw in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;try solve[injection W as<-;nia].
all:destruct Next as(Paid&m&Less&Inv);destruct(YaL YI(While g b)u)as[h H];pose proof(IH _ Less u _ _ Inv E Good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qdtv.
Module Qdtw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU QaaV QaaW QaaX QaaY QaaZ Qg5 Qaaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU Qaab QaaV Qaaa QaaW QaEo QQw Qaac Qdtp Qb2G.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad Qay Qab QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaf Qaa Qah Qbr QaM.
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg Q0N Q6p QaGF QZw QZ Qb1r QaC Qb2k Qkg QuT QbI Qbc Qcf QaGC Qcd QGs Q7O Q8T Q9a Qa0 Qb2i Qtq Q6o Q8F Qv6 Qrj Q2K Q2U QiU Qbz Qxx Qb2l Q6U Q6V Qdtq Q6G Qdtr QaaG Qy8 Qdtp Qdts.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QaGH QbWx QaGI QbWy QaGC QbWz QbX2 QbWv Qb2G QaXP.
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
Import QcHD QcFe Qax QPI Qkh QaX Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QtT QaO Qbj QdIo QdIp QdJS Q4P QaT Qcl Qqx QdJT Q6p QdZ9 QdZB QdZC QdZE QdZI QdZD.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V Qeo QCL QaaR QaP Q42 Qk0 Qby Qfs QaaE Qaa4 QaaU QaaV QaaW QaaX QaaY QaaZ Qg5 Qaaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Qab QaaL QaaG QaaN Q6U Q6V.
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
Import Qdf QbR Qfh Qa3 Qas QaI QmI QdSO Qrc Qfg QeO Q9g Qdtt Qdtu Qdtr QaaL Qaaa Qaab QaaW Qy8 QbM Qat QdIp QdIn QbX3 QcFe Qdtl Qdtv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh source_work.
 
Example loops_same:QdJT.warm_loop=access_loop/\QdJT.YkYd=storage_loop/\QdJT.Y7m QdJT.warm_mark QdJT.warm_loop=YQq/\QdJT.Y7m QdJT.YkYX QdJT.YkYd=Yd3J.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example bodies_same:Ybdy=Seq(insertion(strlit "aa")access_key)Ybcr/\Yd3M=Seq(insertion(strlit "ak")Yus)Ybcr.
Proof. vm_compute;split;reflexivity. Qed.
Definition round_fee:N:=60800.
Example keys_small:YI(insertion(strlit "aa")access_key)<=60/\YI(insertion(strlit "ak")Yus)<=60.
Proof. vm_compute;split;discriminate. Qed.
Lemma Ylsx {F}:@Yci F YI Ybcr 20.
Proof.
assert(Q:exists n,YdL(fun _=>None)Ybcr=Some n/\n<=20)by(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]).
destruct Q as(n&Q&Le);intros z r t k Mz E Nt W.
pose proof(Ye8(fun _=>None)ltac:(intros f ps p sh m _ X;discriminate X)Ybcr n Q z r t k Mz E Nt W);lia.
Qed.
Lemma Ylsy {F}(s:state 64 F)name e tab:YI(insertion name e)<=60 ->mapped s ->Ya s name tab ->ready_table s tab ->YeR 12 s(Seq(insertion name e)Ybcr)round_fee.
Proof.
intros Small M Aa Ready.
refine(YpE 12 s _ _ _(Ysa 12 s _ _ _ 20(Ylsv s name e tab M Aa Ready)_)_).
- intros u E Hu;pose proof(YQ _ _ _ _ E M)as Mu;exact(YDk 12 u Ybcr 20 eq_refl Mu Hu(fun r t k=>Ylsx u r t k Mu)).
- unfold round_fee,YwJ;lia.
Qed.
Lemma Ylsz {F}(s:state 64 F)e j(n w:word 64):Ya s YuX(n2w j) ->eval s e=Some(ValWord n) ->j<=w2n n ->eval s(Cmp Less(Var Local YuX)e)=Some(ValWord w) ->w<>n2w 0 ->j<w2n n.
Proof.
intros I N0 J G Nz;destruct(N.eq_dec j(w2n n))as[->|Ne];[|lia];exfalso.
rewrite n2w_w2n in I;cbn[eval]in G;unfold Ya in I;rewrite I,N0 in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs,Z.ltb_irrefl in G;injection G as<-;contradiction.
Qed.
 
Theorem Ylt0 {F} m i g b rest(start u s:state 64 F)q:YkYU m i(While g b)rest ->panSem.code start=Yh ->reached QG.entry_call start q u ->child_run q u(While g b)s ->q<>While g b ->rest<>While g b ->exists x,reached QG.entry_call start(Seq(Assign Local i(panLang.Const(n2w 0))) (Seq(While g b)rest))x/\s=set_var i(ValWord(n2w 0))x/\
evaluate(Assign Local i(panLang.Const(n2w 0)),x)=(None,s).
Proof.
intros((D&Only) &Par&Hit)C Ru Edge No Other.
pose proof(YkYV m u s q _ D(YP _ _ C _ _ Ru)Edge Hit)as Mk.
pose proof(Yc4 _ _ _ _ _ C Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(inversion Edge;subst;[reflexivity|congruence]).
destruct(Yko _ _ _ _ _ Par C Ru Hit)as(x&Rx&Step).
inversion Step as[| |? ? ? v Run| | | | | | |];subst;pose proof Run as Keep.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
exists x;split;[exact Rx|split;[reflexivity|exact Keep]].
Qed.
Lemma Ylt1 {F}(s:state 64 F)k(a b:word 64):Ya s k a ->Ya s k b ->a=b.
Proof. unfold Ya;intros A B;rewrite A in B;exact(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>a end)B). Qed.
Section Warm.
Context(start:state 64 HostMemory.HostMemory).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Definition Ylt2(s:St)(n:N):=exists(v:St)tab array c j,reached QG.entry_call start YQq v/\Ya v(strlit "aa")tab/\
reached YQq v access_loop s/\mapped s/\Ya s(strlit "aa")tab/\Yd2j s tab/\Ya s(strlit "al_addrs")array/\
Ya s(strlit "nal")c/\Ya s YuX(n2w j) /\j<=w2n(c+n2w 1)%w/\YNt s tab array(w2n(c+n2w 1)%w) /\n=w2n(c+n2w 1)%w-j.
Lemma Ylt3(v:St)tab:reached QG.entry_call start YQq v ->Ya v(strlit "aa")tab ->YbvW YQq v tab.
Proof.
intros At Aa t Site;destruct(Ybe7 start v tab M Base At Aa t Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(Ybva start v t hp M Base At Site Hp)))).
Qed.
Lemma Ylt4(s u:St)n w:Ylt2 s n ->eval s Ybdx=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(Ybdy,dec_clock s)=(None,u) ->exists m,m<n/\Ylt2 u m.
Proof.
intros(v&tab&array&c&j&At&Av&Path&Ms&Aa&Layout&A&Nl&I&J&Bound& ->)G Nz Tick Iter.
assert(Lt:j<w2n(c+n2w 1)%w)by exact(Ylsz s _ j _ w I(Ybe s _ _ _ Nl)J G Nz).
pose proof(Ybvb start v tab M Base At Av)as Low.
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Body.
assert(Room:w2n(n2w 0:word 64)+176<=w2n tab)by(unfold sourceBase in Low;change(w2n(n2w 0:word 64))with 0;lia).
destruct(Yd2w YQq v(dec_clock s)u tab(n2w 0)array _ j(Ylt3 v tab At Av)Low Body Ms Aa Room Layout A I Lt Bound Iter)as(Au&Lu&Bu&Iu&_).
pose proof(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick Iter(or_introl eq_refl)))as Next.
exists(w2n(c+n2w 1)%w-(j+1));split;[lia|].
exists v,tab,array,c,(j+1);split;[exact At|split;[exact Av|split;[exact Next|split;[exact(YQ _ _ _ _ Iter Ms)|split;[exact Au|split;[exact Lu|]]]]]].
split;[unfold Ya;rewrite(QaO.Ybi(strlit "al_addrs")Ybdy eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaO.Ybi(strlit "nal")Ybdy eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact Iu|split;[lia|split;[exact Bu|reflexivity]]].
Qed.
Hypothesis Arrays:Ybvo start.
Hypothesis Counts:Qdtl.row_counts start.
Lemma Ylt5(x:St):reached QG.entry_call start YQq x ->evaluate(Assign Local(strlit "i")(panLang.Const(n2w 0)),x)=(None,set_var(strlit "i")(ValWord(n2w 0))x) ->exists n,n<=Qdtl.address_limit+1/\Ylt2(set_var(strlit "i")(ValWord(n2w 0))x)n.
Proof.
intros V Reset.
destruct(Qdtl.warm_count start Counts x ltac:(rewrite(proj1(proj2(proj2 loops_same)));exact V))as(c&Nl&Le).
destruct(YeG _ _ _ _ _ _ Ybvk(proj1 M)V)as(w&W&Warm).
pose proof(path_mapped _ _ _ _ M W)as Mw;pose proof(path_mapped _ _ _ _ M V)as Mx.
destruct(Ylsm start w M W)as(m&Msg).
pose proof(Ylsi start w m M Base W Msg)as Init.
pose proof Init as(tab&k0&n0&o0&Aa&Low&_).
destruct(Ybdw start M Base w tab W Aa)as(base&Ptr&Space).
destruct(Yd31 start w x m base tab M Base W Mw Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&_).
pose proof(Ybvl w x tab m base Mw Init Aa Ptr Space Warm(Ybvp start w m tab M Base Arrays W Init Msg Aa))as(array&c' &A&Nl' &Bound).
assert(c'=n2w c)by(unfold Ya in Nl,Nl';rewrite Nl in Nl';injection Nl' as<-;reflexivity);subst c'.
set(s:=set_var(strlit "i")(ValWord(n2w 0))x).
assert(Cnt:w2n(n2w c+n2w 1:word 64)%w<=Qdtl.address_limit+1).
{ rewrite word_add_n2w,w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|lia]. }
exists(w2n(n2w c+n2w 1:word 64)%w-0);split;[lia|].
exists x,tab,array,(n2w c),0;split;[exact V|split;[exact Au|split]].
- pose proof(proj1 access_commands)as Shape;rewrite Shape.
eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run _ _ x s)]|apply seq_left_run].
exact Reset.
- split;[exact Mx|split;[unfold s;apply Yat;[discriminate|exact Au]|split;[exact(Yd2l x tab keys nodes order L)|]]].
split;[unfold s;apply Yat;[discriminate|exact A]|split;[unfold s;apply Yat;[discriminate|exact Nl]|split;[apply YaS|split;[lia|split;[exact Bound|reflexivity]]]]].
Qed.
Lemma Ylt6(s:St):reached QG.entry_call start access_loop s ->exists n,n<=Qdtl.address_limit+1/\Ylt2 s n.
Proof.
refine(YkOu QG.entry_call start Ybdx Ybdy(fun s=>exists n,n<=Qdtl.address_limit+1/\Ylt2 s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(Ylt0 _ _ _ _ _ start u x q YkYe(proj1 M)R E No ltac:(vm_compute;discriminate))as(y&Ry& -> &Reset).
change(reached QG.entry_call start(QdJT.Y7m QdJT.warm_mark QdJT.warm_loop)y)in Ry.
rewrite(proj1(proj2(proj2 loops_same)))in Ry;exact(Ylt5 y Ry Reset).
- intros x w t r _(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfT _(proj2(proj2 access_commands))_ _ _ Run)]);subst r.
destruct(Ylt4 x t n w I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
 
Definition Ylt7:=YI access_loop+(YI access_loop+round_fee)*(Qdtl.address_limit+1)+12*251658241.
Theorem Ylt8 fail:Yb2 QG.entry_call start Ybdy fail ->Yb2 QG.entry_call start access_loop(Ylt7+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(Ylt6 s R)as(n&Le&I).
set(inv:=fun x m=>Ylt2 x m/\reached QG.entry_call start access_loop x).
assert(Bound:k<=YI access_loop+(YI access_loop+round_fee)*n+fail+12*room s).
{ refine(Ylsw 12 Ybdx Ybdy inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(v&tab&array&c&j&At&Av&Path&Mx&Aa&Layout&_).
pose proof(Ybvb start v tab M Base At Av)as Low.
pose proof(YfT _(proj2(proj2 access_commands))_ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:YeR 12(dec_clock x)Ybdy round_fee).
{ rewrite(proj1 bodies_same);exact(Ylsy(dec_clock x) (strlit "aa")access_key tab(proj1 keys_small)Mx Aa(Ylss(dec_clock x)tab Low Layout)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(Ylt4 x u m w Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(v&tab&array&c&j&At&Av&_&_&_&Layout&_).
pose proof(Ybvb start v tab M Base At Av)as Low.
pose proof(Ylsu s tab Low(Ylss s tab Low Layout))as Rs.
unfold Ylt7;nia.
Qed.
 
Hypothesis Keys:YemR start.
Definition slot_state(s:St)(n:N):=exists tab array c j,sourceBase<=w2n tab/\(0<w2n c ->w2n array+52*w2n c+7<=w2n tab) /\mapped s/\Ya s(strlit "ak")tab/\storage_table_state s tab/\
Ya s(strlit "al_keys")array/\Ya s(strlit "nkeys")c/\Ya s YuX(n2w j) /\j<=w2n c/\n=w2n c-j.
Lemma Ylt9:ordinary_with_bytes Yd3M=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slot_next(s u:St)n w:reached QG.entry_call start storage_loop s ->slot_state s n ->eval s storage_guard=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(Yd3M,dec_clock s)=(None,u) ->exists m,m<n/\slot_state u m.
Proof.
intros Site(tab&array&c&j&Low&Bound&Ms&Ak&Table&A&Nl&I&J& ->)G Nz Tick Iter.
assert(Lt:j<w2n c)by exact(Ylsz s(Var Local(strlit "nkeys"))j c w I Nl J G Nz).
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as At.
destruct(Yd3U start(dec_clock s)u tab array(w2n c)j M Base At Ms Ak Low Table A I Lt(Bound ltac:(lia))Iter)as(AkU&IU&Layout&_).
exists(w2n c-(j+1));split;[lia|].
exists tab,array,c,(j+1);split;[exact Low|split;[exact Bound|split;[exact(YQ _ _ _ _ Iter Ms)|split;[exact AkU|split;[right;exact Layout|]]]]].
split;[unfold Ya;rewrite(QaO.Ybi(strlit "al_keys")Yd3M eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaO.Ybi(strlit "nkeys")Yd3M eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact IU|split;[lia|reflexivity]].
Qed.
Lemma YltA(u:St):reached QG.entry_call start Yd3J u ->exists n,n<=Qdtl.slot_room/\slot_state(set_var(strlit "i")(ValWord(n2w 0))u)n.
Proof.
intros U.
destruct(Qdtl.slots_count start Counts u ltac:(rewrite(proj2(proj2(proj2 loops_same)));exact U))as(c&Nl&Le).
destruct(YeG _ _ _ _ _ _ Ylso(proj1 M)U)as(s&Site&Construct).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ M U)as Mu;pose proof(proj1 Ms)as C.
destruct(Ylsp start s M Base Arrays Site)as(aa&Aa&Table).
destruct(YeG _ _ _ _ _ _ Ylse(proj1 M)Site)as(fields&At&Prefix).
destruct(YemS start fields M Base Keys At)as(keys&k&stop&Key&Nk&Limit&Hp&Room).
assert(Cast:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
destruct(Ylsg fields s keys(n2w k)stop(path_mapped _ _ _ _ M At)Hp ltac:(rewrite Cast;exact Room)Key Nk Prefix)as(Ks&Ns&storage&H&Bound).
destruct(Yd3S start s Ybdz M Base eq_refl Site)as(tab&Ht&Low&Top&Al).
assert(tab=storage)by(unfold Yo in H;rewrite Ht in H;injection H as<-;reflexivity);subst tab.
destruct(Yd3L s u aa storage Ms Ht Low Top Al Table Aa Construct)as(_&Ak&an&ao&ac&sk&sn&so&Fresh&Empty&Back&_).
assert(Ku:Ya u(strlit "al_keys")keys)by(unfold Ya;rewrite(Ymc _ _ _ _(strlit "al_keys")s u Ylso eq_refl C Construct);exact Ks).
assert(Nu:Ya u(strlit "nkeys")(n2w k))by(unfold Ya;rewrite(Ymc _ _ _ _(strlit "nkeys")s u Ylso eq_refl C Construct);exact Ns).
assert(Eq:(n2w k:word 64)=n2w c)by exact(Ylt1 u _ _ _ Nu Nl).
exists(w2n(n2w k:word 64)-0);split;[rewrite Eq,w2n_n2w,N.sub_0_r;eapply N.le_trans;[apply N.Div0.mod_le|exact Le]|].
exists storage,keys,(n2w k),0;split;[exact Low|split;[intros _;lia|split;[exact Mu|split;[apply Yat;[discriminate|exact Ak]|split;[left;exists sk,sn,so;exact(conj Fresh(conj Empty Back))|]]]]].
split;[apply Yat;[discriminate|exact Ku]|split;[apply Yat;[discriminate|exact Nu]|split;[apply YaS|split;[lia|reflexivity]]]].
Qed.
Lemma YltB(s:St):reached QG.entry_call start storage_loop s ->exists n,n<=Qdtl.slot_room/\slot_state s n.
Proof.
refine(YkOu QG.entry_call start storage_guard Yd3M(fun s=>exists n,n<=Qdtl.slot_room/\slot_state s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(Qdtl.slots_entry start M q u x R E No)as(_&y&Ry& ->).
rewrite(proj2(proj2(proj2 loops_same)))in Ry;exact(YltA y Ry).
- intros x w t r Rx(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfT _ Ylt9 _ _ _ Run)]);subst r.
destruct(slot_next x t n w Rx I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
Definition YltC:=YI storage_loop+(YI storage_loop+round_fee)*Qdtl.slot_room+12*251658241.
Theorem YltD fail:Yb2 QG.entry_call start Yd3M fail ->Yb2 QG.entry_call start storage_loop(YltC+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(YltB s R)as(n&Le&I).
set(inv:=fun x m=>slot_state x m/\reached QG.entry_call start storage_loop x).
assert(Bound:k<=YI storage_loop+(YI storage_loop+round_fee)*n+fail+12*room s).
{ refine(Ylsw 12 storage_guard Yd3M inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(tab&array&c&j&Low&_&Mx&Ak&Table&_).
pose proof(YfT _ Ylt9 _ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:YeR 12(dec_clock x)Yd3M round_fee).
{ rewrite(proj2 bodies_same);exact(Ylsy(dec_clock x) (strlit "ak")Yus tab(proj2 keys_small)Mx Ak(Ylst(dec_clock x)tab Low Table)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(slot_next x u m w Rx Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(tab&array&c&j&Low&_&_&_&Table&_).
pose proof(Ylsu s tab Low(Ylst s tab Low Table))as Rs.
unfold YltC;nia.
Qed.
End Warm.
 
Theorem YltE:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Ybvo start/\YemR start).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ YkOq))).
intros input ctxt s0 k(D&Facts&Rows0).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
cbv zeta;set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yno u ->Yo u array ->YhoX u array).
{ intros u array Ru Hp;apply(YkOr 2 start u array);refine(Rows0(Yf0 2 u)array(YlO 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
apply(YgQR start M B).
- intros u array Ru Hp;destruct(Rows u array Ru Hp)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
exists n,be,key;repeat(split;[assumption|]);intro Pos;destruct(Data Pos)as(tx&records&Tx&In&_);exists tx,records;auto.
- intros u tx n Ru Tx Nal Pos Small.
destruct(Ybwp start u Yno M B eq_refl Ru)as(array&H&_).
destruct(Rows u array Ru H)as(n' &be&key&Nal' &Small' &_&_&_&_&Data).
assert(n'=n)by(pose proof(f_equal w2n(Ylt1 u _ _ _ Nal' Nal))as Eq;change(dimword 64)with 18446744073709551616 in*;rewrite !w2n_n2w,!N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);exact Eq);subst n'.
destruct(Data Pos)as(tx' &records&Tx' &_&Field&Wide).
assert(tx'=tx)by(unfold Ya in Tx,Tx';rewrite Tx in Tx';injection Tx' as<-;reflexivity);subst tx'.
exact(conj Wide Field).
Qed.
Definition YltF:N:=Eval vm_compute in Ylt7.
Definition YltG:N:=Eval vm_compute in YltC.
Example totals:Ylt7=YltF/\YltC=YltG.
Proof. vm_compute;split;reflexivity. Qed.
Example rows_same:QdJT.warm_body=Ybdy/\QdJT.YkYc=Yd3M.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem YltH:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall row,
(Yb2 QG.entry_call start QdJT.warm_body row ->Yb2 QG.entry_call start QdJT.warm_loop(YltF+row)) /\
(Yb2 QG.entry_call start QdJT.YkYc row ->Yb2 QG.entry_call start QdJT.YkYd(YltG+row))).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _ Qdtl.covered_row_counts YltE)))).
intros input ctxt s0 k(D&Facts&Counts&Arrays&Keys);cbv zeta in*.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
intro row;rewrite(proj1 rows_same),(proj2 rows_same),(proj1 loops_same),(proj1(proj2 loops_same)),<-(proj1 totals),<-(proj2 totals).
split;intro Row;[exact(Ylt8 _ M B Arrays Counts row Row)|exact(YltD _ M B Arrays Counts Keys row Row)].
Qed.
End Qdtw.
Module Qdtx.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qf7 QPN QOg QsU QaP Qae Qad QQ QZ QaL QaG QY QT QN Qbc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YltI {F}(s:state 64 F)l(P:footprint)n cap:=exists hp data,Yo s hp/\Yfg s l data n cap/\0<cap/\n<=cap/\w2n l+24<=w2n data/\
w2n data+8*cap<=w2n hp<=w2n Yz/\forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Theorem YltJ {F}(s z t:state 64 F)l P n cap key e rv value:mapped s ->YltI s l P n cap ->evaluate(Yi guestFn_lst_push,YLX s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YltI t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp&data&Heap&Words&Pos&Size&Header& (End&Limit) &Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcMq s l P).
{ apply(YdWK s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(YeB3(YLX s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdWL s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
injection Value as<-.
intros writer Val Write.
destruct(YbK writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n(if n<?cap then hp else Yab hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt(if n<?cap then hp else Yab hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yab hp(n2w(8*cap*2))),base;split.
+unfold Yo;rewrite(proj2(Ybl _ _ _ _ Write));exact Frontier.
+split.
*destruct New as(B' &N' &K');unfold Yfg,Yj in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt base);lia);lia.
*split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&HD&DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End Qdtx.
Module Qdty.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QaE Qat QcS.
Local Opaque source_work.
Theorem YltK {F}(s t:state 64 F)l data n cap esz rv:Ya s(strlit "l")l ->Ya s(strlit "esz")esz ->Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word n ->Yj s l 16=panSem.Word cap ->w2n n<w2n cap ->evaluate(Yi guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->forall k,source_work YI(Yi guestFn_lst_push)s=Some k ->k<=1000.
Proof.
intros List Size Data N Cap Room Run k W.
rewrite Ya7 in W.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(Ytb s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(Ytb one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
unfold Yi,guestFn_lst_push in W;cbn[work_layer panLang.body]in W;rewrite Read in W.
unfold one in ReadCap;unfold set_var in ReadCap;rewrite ReadCap in W.
lazymatch type of W with context[evaluate(If ?g ?a ?b,?u)]=>change u with entry in W end.
rewrite evaluate_eqn in W;cbn[evaluate_body eval]in W;rewrite Ne,Ce in W;cbn[ValWord word_cmp]in W;rewrite Low in W.
rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
rewrite Ne in W;cbn[ValWord]in W;rewrite Low in W;cbn[negb ValWord]in W.
repeat rewrite(proj2(bool_decide_spec _)eq_refl)in W.
cbn[negb]in W.
lazymatch type of W with context[evaluate(?p,?u)]=>destruct(evaluate(p,u))as[[rr|]tt]end;injection W as<-;vm_compute;discriminate.
Qed.
End Qdty.
Module Qdtz.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QcX QbJ QPt QLv Qdtx Qdty QaE Qat QcS.
Local Opaque source_work.
Lemma YltL {F}(s t:state 64 F)bo l(P:footprint)n cap k:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->YltI s l P n cap ->evaluate(YvK,s)=(None,t) ->source_work YI YvK s=Some k ->n<cap ->k<=1200.
Proof.
intros M Bo(Dom&Ptr)Live Run W Small.
pose proof(YIk _ _ _ _ _ _ _ Run)as Tick.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y0h false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIk _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtR _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[w ->].
destruct(YdVj false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YLf s _ _ _(YdC s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya9(strlit "bo")(YQ8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Ya7 in W;unfold YvK in W;cbn[work_layer]in W;unfold YhX in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),Call in W.
rewrite Eq in Call,W.
destruct Live as(hp&data&H& (B&Len&K) &Pos&Size&Head& (End&Lim) &_).
assert(Fit:cap<dimword 64)by(change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
destruct(YaL YI(Yi guestFn_lst_push)(YLX s l))as(j&J).
pose proof(YltK(YLX s l)z l data(n2w n)(n2w cap)(n2w 8)rv eq_refl eq_refl B Len K
ltac:(rewrite !w2n_n2w;repeat rewrite N.mod_small by lia;lia)Call j J)as Cost.
rewrite J in W.
assert(same:forall a m,Some(a:N)=Some m ->a=m)by congruence.
destruct(andb _ _)eqn:G;[|unfold Yji,YoM,QcL.YzA in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end].
lazymatch type of W with context[source_work _ ?p ?st]=>destruct(YaL YI p st)as[h A];rewrite A in W;rewrite Ya7 in A;cbn[work_layer]in A;lazymatch type of A with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]last]eqn:Ex end;unfold Yji,YoM,QcL.YzA in A;cbn[option_map]in A;apply same in A;rewrite<-A in W;unfold Yji,YoM,QcL.YzA in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end end.
Qed.
End Qdtz.
Module Qdu0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QcX QbJ QPt QLv Qdtx.
Theorem YltM {F}(s t:state 64 F)bo l(P:footprint)n cap:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->YltI s l P n cap ->evaluate(YvK,s)=(None,t) ->YltI t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y0h false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIk _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtR _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[w ->].
destruct(YdVj false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YLf s _ _ _(YdC s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya9(strlit "bo")(YQ8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(YltJ s z mid l P n cap(YIh false)(Y6b false)rv w M Live Call Val Store)as After.
destruct(YcY _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
End Qdu0.
Module Qdu1.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import Qzi QdJ0 Qyn QdJ1 QdJR Qam QDi QdKN QkE Qdto QPt QbM.
Definition YltN:N:=Eval vm_compute in match YdL YkVH YvK with Some k=>k|None=>0 end.
Print YltN.
Lemma YltO F:@Yci F YI YvK YltN.
Proof. exact(Ye8 _(YkVK F)YvK YltN ltac:(vm_compute;reflexivity)). Qed.
End Qdu1.
Module Qdu2.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QcX QbJ QPt QLv Qdtx Qdty QaE Qat QcS.
Local Opaque source_work.
Import Qdtz Qdu0 Qdu1 QdRH Qjb.
Definition YltP n cap:=1300*(400000000-n)+3825909825802*(64-N.log2 cap).
Definition YltQ:N:=250000000000000.
Lemma vector_cap {F}(s:state 64 F)l P n c:YltI s l P n c ->0<c/\n<=c/\c<400000000/\N.log2 c<64.
Proof.
intros(h&data&_&_&Pos&Size&_&End&_).
change(w2n Yz)with 2952790016 in End.
repeat split;try lia;apply N.log2_lt_pow2;[lia|change(2^64)with 18446744073709551616;lia].
Qed.
Theorem YltR {F}(s t:state 64 F)bo l(P:footprint)r k:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yan s bo 40 l ->YB4 s l P ->evaluate(YsG,s)=(r,t) ->r<>Some TimeOut ->source_work YI YsG s=Some k ->k<=YltQ.
Proof.
intros M Bo Cell Slot(hp&data&n&c&V)Run NT W.
set(I:=fun(u:state 64 F)(v:N)=>exists i d,mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yan u bo 40 l/\YltI u l P i d/\v=YltP i d).
assert(Init:I s(YltP n c)).
{ exists n,c;refine(conj M(conj Bo(conj Slot _)));split;[exists hp,data;exact V|reflexivity]. }
unfold YsG in Run,W.
enough(B:k<=4+YltN+YltP n c)by(unfold YltQ,YltN,YltP in*;lia).
refine(Yl4U YI _ YvK I YltN _(YltP n c)s r t Init Run NT k W).
intros x m v out z(i&d&Mx&Bx&S&Live& ->)G NZ Tick E Good j J.
pose proof(YltO F(dec_clock x)_ _ _ Mx E Good J)as Cost.
destruct out as[res|];[destruct res;try lia;exfalso;exact(YEu YvK eq_refl _ _ E)|].
destruct(YltM(dec_clock x)z bo l P i d Mx Bx S Live E)as(New&Kept).
exists(YltP(i+1) (if i<?d then d else 2*d)).
assert(Next:I z(YltP(i+1) (if i<?d then d else 2*d))).
{ exists(i+1),(if i<?d then d else 2*d).
split;[exact(YQ _ _ _ _ E Mx)|split].
- rewrite(Yar _ _(proj1 block_output_name_checked) (_,dec_clock x) (proj1 Mx) (eq_refl:keeps_key(strlit "bo")Yny YvK=true)_ _ E);exact Bx.
- split;[split|split].
+rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
+unfold Yj;rewrite Kept by exact Cell;exact(proj2 S).
+exact New.
+reflexivity. }
change(YI(While(panLang.Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "nl")))YvK))with 4.
destruct(vector_cap _ _ _ _ _ Live)as(Pos&Le&Top&Bits).
split;[|split;[exact Next|]].
all:unfold YltP,YltN in*;destruct(i<?d)eqn:Cmp;[apply N.ltb_lt in Cmp;pose proof(YltL(dec_clock x)z bo l P i d j Mx Bx S Live E J Cmp);lia|rewrite N.log2_double by lia;lia].
Qed.
End Qdu2.
Module Qdu3.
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
Import Qdtl Q4K Q1c QdLD.
Definition YltS(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Dec x _ _ _)=>bool_decide(x=strlit "acc") &&bool_decide(n=strlit "nal")|_=>false end.
Definition YltT:=Seq YTP YuZ.
Definition YltU:=Dec(strlit "i")One(panLang.Const(n2w 0))YltT.
Lemma YltV:
(forallb(YqQ YltS YlH)(functions guestAst)=true/\YeY(Yi4 YltS)QG.entry_call=[YltT;YTP]) /\
YpW(heads YltS)YltU/\YltS YTP=true/\YeY YltS QG.entry_call=[YTP].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YltW:YkYP(heads YltS)YltT YDl Yno/\
spine_slot(heads YltS) (strlit "nal")YXp=true/\heads YltS Yno=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma YltX q u s:reached QG.entry_call start q u ->child_run q u YTP s ->q<>YTP ->Ya s(strlit "i") (n2w 0) /\exists n,Ya s(strlit "nal")(n2w n) /\n<=address_limit.
Proof.
intros Ru Edge No.
destruct YltV as((D&Only) &Par&Hit&_).
pose proof(YkYV YltS u s q _ D(YP _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc4 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold YltT in Edge;inversion Edge;subst;reflexivity).
destruct YltW as(A&B&C);split;[|exact(proj1 Counts _ _ u A B C Ru)].
destruct(Yko _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
unfold YltU in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;apply YaS.
Qed.
Theorem YltY row:Yb2 QG.entry_call start YIx row ->Yb2 QG.entry_call start YTP(scan_cost(below(strlit "i")YkYa)YIx row address_limit).
Proof.
change YTP with(While(below(strlit "i")YkYa)YIx).
apply YkOv;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "nal")YIx st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YltX q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists(n2w n);split;[exact H|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|exact Le].
Qed.
End Loops.
End Qdu3.
Module Qdu4.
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
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QVg Qak QcX Qa0 QbJ Qir Qjy Qh0 QSm QbR Qat QcB QbM.
Definition dst:=YdLI(strlit "stable_lp").
Lemma destination {F} (s t:state 64 F):evaluate(YdLJ,s)=(None,t) ->exists data i,Ya s(strlit "stable_lp")data/\ Ya s(strlit "i")(n2w i).
Proof.
unfold YdLJ;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(YdLI(strlit "stable_lp")))as[[[a]| |]|]eqn:A;try discriminate.
intro E;clear E;unfold YdLI in A;cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "stable_lp"))as[[[d]| |]|]eqn:D;destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);rewrite n2w_w2n;split;assumption.
Qed.
Import Qjb QaT QG.
Definition remaining {F}(s:state 64 F):N:=match eval s dst with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):mapped s ->evaluate(YdLL,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(Ya3 _ _ _ _ Run)as(u&Put&Step).
destruct(destination _ _ Put)as(data&i&D&I).
destruct(YtR _ _ _ _ Put)as(v&V);destruct(Yg4 _ _ _ V)as[w ->].
destruct(YbK _ _ _ _ _ _(YdLO s _ data i D I)V Put)as(Domain&_).
rewrite(proj2 M)in Domain;apply YCp in Domain as(_&Limit).
destruct(YcY _ _ _ _ Step)as(v&A& ->).
pose proof(proj1(Ybl _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybe _ _ _ _ Iu)in A;injection A as<-.
unfold remaining,dst;rewrite(YdLO s _ data i D I).
erewrite(YdLO _ _ data(i+1)).
- replace((i+1)*8)with(i*8+8)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC.
change heapEnd with 33806089704 in Limit.
cbn[ValWord]. rewrite Yq by(change(dimword 64)with 18446744073709551616;lia). lia.
- apply Yat;[discriminate|unfold Ya;rewrite Loc;exact D].
- rewrite<-word_add_n2w;apply YaS.
Qed.
Definition row_fee:=Eval vm_compute in match YdL(fun _=>None)YdLL with Some n=>n|None=>0 end.
Lemma YltZ {F}:@Yci F YI YdLL row_fee.
Proof. apply(Ye8(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition Ylta:N:=YI YdLM+(YI YdLM+row_fee)*33806089705.
Lemma Yltb {F}:@Yci F YI YdLM Ylta.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s dst)as[[[a]| |]|];lia).
unfold YdLM in Run,W.
refine(N.le_trans _ _ _(Ynt YI _ YdLL(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(YltZ(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x dst)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YEu YdLL eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YQ _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition Yltc(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(Store _ _)_)=>bool_decide(n=strlit "nl")|_=>false end.
Lemma stable_origin:YeY Yltc QG.entry_call=[YdLM].
Proof. vm_compute;reflexivity. Qed.
Print Ylta.
End Qdu4.
Module Qdu5.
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
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QdLC QaT Qaa Qqx QdIo QdJT QdJU QdJS QdKO QdKn QTz Q4P QtT QaO QeO QkE QdKN QdKo QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QbM QdLD Qdtl Qdto.
Import ListNotations. Open Scope N_scope.
Definition copy_price:N:=Eval vm_compute in scan_cost(below(strlit "i")YkYa)YX1 copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in Qdtw.YltF+warm_row.
Definition slots_price:N:=Eval vm_compute in Qdtw.YltG+YknD.
Print warm_price.
Print slots_price.
Import Qdu2 QPt QbR Qat QJ Qdu3 Q4K Q1c.
Definition Yltd:=Eval vm_compute in match YdL(fun _=>None)YIx with Some n=>n|None=>0 end.
Lemma Ylte:YdL(fun _=>None)YIx=Some Yltd.
Proof. vm_compute;reflexivity. Qed.
Lemma Yltf {F}:@Yci F YI YIx Yltd.
Proof. apply(Ye8(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact Ylte]. Qed.
Definition Yltg:=Eval vm_compute in scan_cost(below(strlit "i")YkYa)YIx Yltd address_limit.
Import Qdu4.
Definition tx_loops:=[(Yltc,Ylta);(YltS,Yltg);(copy_mark,Qdtm.YlsS);(inner_mark,YkYK);(YkYo,YknF);(warm_mark,warm_price);(YkYX,slots_price);(log_mark,YltQ);(YkYq,YknG)].
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yjh Yq7 message_rows row_table row_price YMN YeY tx_loops copy_price warm_price slots_price YknF YknG.
Theorem tx_loops_ok(Warm:forall row,
(Yb2 QG.entry_call start QdJT.warm_body row ->Yb2 QG.entry_call start QdJT.warm_loop(Qdtw.YltF+row)) /\
(Yb2 QG.entry_call start QdJT.YkYc row ->Yb2 QG.entry_call start QdJT.YkYd(Qdtw.YltG+row))):row_counts start ->YkZ0 start Ykn9 ->List.Forall(YbU QG.entry_call start)Yq7 ->Yb2 QG.entry_call start YsG YltQ ->Ykie QG.entry_call start tx_loops.
Proof.
intros Counts Dels G Log;pose proof(YIb QG.entry_call start Yq7 G)as E.
destruct YknM as(R1&R2&R3&R4&R5);destruct YknN as(S1&S2&S3&S4&S5&S6&S7).
assert(Inner:Ykie QG.entry_call start YknC).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(YknX start _ _ _(proj1 M)S1(Ye1 _ _ _ _(YkYN _))). }
assert(Empty:Ykie QG.entry_call start[])by apply List.Forall_nil.
pose proof(YWN QG.entry_call start YknC _ E Inner _ _(some_value _ _ R1))as B1.
pose proof(YWN QG.entry_call start[]_ E Empty _ _(some_value _ _ R2))as B2.
pose proof(YWN QG.entry_call start[]_ E Empty _ _(some_value _ _ R3))as B3.
pose proof(YWN QG.entry_call start[]_ E Empty _ _(some_value _ _ R4))as B4.
pose proof(YWN QG.entry_call start[]_ E Empty _ _(some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(YknX start _ _ _(proj1 M)stable_origin(Ye1 _ _ _ _ Yltb))|].
apply List.Forall_cons;[exact(YknX start _ _ _(proj1 M) (proj2(proj2(proj2 YltV))) (YltY start M Counts _(Ye1 _ _ _ _ Yltf)))|].
apply List.Forall_cons;[exact(YknX start _ _ _(proj1 M)S3(Qdtn.YlsX start M Counts))|].
apply List.Forall_cons;[exact(YknX start _ _ _(proj1 M)S1(Ye1 _ _ _ _(YkYN _)))|].
apply List.Forall_cons;[exact(YknX start _ _ _(proj1 M)S6(YkYz start M _ B4))|].
apply List.Forall_cons;[exact(YknX start _ _ _(proj1 M)S4(proj1(Warm warm_row)B2))|].
apply List.Forall_cons;[exact(YknX start _ _ _(proj1 M)S5(proj2(Warm YknD)B3))|].
apply List.Forall_cons;[exact(YknX start _ _ _(proj1 M)S2 Log)|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(YknX start _ _ _(proj1 M)S7(YkZ1 start M Ykn9 _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End Qdu5.
Module Qdu6.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ Qck Qfk QL5 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qam QiT QaeN QAd QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY Qag QRL Qan QaJ QbS Qs4 Qn5 QWq Qab QmQ Qb8 QNq QNe Qaq Qae QxJ QdD Qcz QSr Q3z QeT Qb7 Qa7 Qbi QiA Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q7k Qd3U Qd3V.
Import QgF.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai QaN Qao Qcl QaT Qax QaC QAm Qa4 QbN Qkj Qdg Qdm Qbr Qdx Qc4 QED QcqG QaI QaM Qcb QuC QyI Q82 Qaf QdJ Qe6 Qcph Qdq QQn.
Import Basic HostMemory.
Import QhT Qek Qel Qke Qoa Qni QDR QCk QyV QCf Qe4 Qim IRBackCapBuilderShift.
Import QdKP QdKQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Qbg Q1A Qcpr Q9T QcqU QWk Qek Qel Qim Qe4 Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP QZ4 QbA Qao Qsq QaP Qbj Qde Qqo QaH Qfl QfE Qco QbL.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Qdx QaG Qac QaL Qax QAt QYb QNI QPt QRb QL6 QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QCm QaN Qkg Qc4 QZH QLv QQS QsU Qf7 QaC Qa0 QcmX QcG Q0y QYt Qcpu Qcpt QcqS.
Import QdL9 QdLA Qkj QlZ QdKe QdKQ.
Import QcqI QcqO QcqR QcqE QcqQ.
 
Import Qdu2 Q2S Q9T Q0d QPt QLv QaE Qat QcS QZH Qjb.
Local Opaque source_work.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Vectors.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(Yy3 bo rcs j).
Local Abbreviation Inv0:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhu:=(Yhu bo rcs j raw rd stb sd rc sc).
Hypothesis Free:YKP O item bs arr tx msg Yhu.
Hypothesis Facts:YjBZ O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\(outside Yhu a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\outside Yhu a.
Lemma raw_push_vector(s u:S)q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yan s bo 40 l ->YB4 s l P ->reached YsG s q u ->YP3 q=true ->FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yan u bo 40 l/\YB4 u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold YsG in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(Ya2 _ _ _ _ Next)as[(_& <-)|(q1&v1&E1&N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site YP3 outside_transaction q1=true).
{ unfold YvK in E1;inversion E1;subst;[eapply Yer;[exact Closed|exact(proj1 M:code(dec_clock s)=Yh)|eassumption|reflexivity]|reflexivity]. }
pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _(proj1 M:code(dec_clock s)=Yh)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+lazymatch goal with Run:evaluate(YvK,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;destruct(YfFI(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New&Kept);refine(IH(clock z)ltac:(lia)z(YQ _ _ _ _ Run M)_ _ New Next eq_refl);
[rewrite(Yar _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Yny YvK=true)_ _ Run);exact Bo0|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj in*;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+exfalso;lazymatch goal with H:evaluate(YvK,_)=(Some panSem.Continue,_) |- _=>exact(YEu YvK eq_refl _ _ H)end.
Qed.
Lemma Ylth z hp u:Inv0 z ->reached Yb4 caller receipt_rows z ->Yo z hp ->reached receipt_rows z YvK u ->exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YB4 u raw Q.
Proof.
intros Inv At H Inside.
pose proof(path_mapped _ _ _ _ Mc At)as Mz.
destruct raw_loop_receipt_path as(_&No).
destruct(Ya2 _ _ _ _ Inside)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
unfold receipt_rows in Edge;inversion Edge;subst;try rename v into z.
2:{ exfalso;pose proof(YaU _ _(proj1 raw_push_closed)_ _ _ _(Yfi _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off. }
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
pose proof Pz as((RM&_) &_);destruct RM as(hq&old&fresh&warm&Hq&Al&Lim&_).
pose proof(Yc3 z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached Yb4 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(Yj94 Yb4 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhu b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yc3 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhu raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhu rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhu stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhu sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YX8 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YV in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8u O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YNc O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
exists P1;split;[exact Slot40|].
exact(raw_push_vector z u _ raw P1 Mz Bz Slot40 Slot1 Live1 Next eq_refl).
Qed.
End Vectors.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhu bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(QdKP.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdKP.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Lemma row_at u:reached Yb4 caller YvK u ->exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YB4 u raw Q.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(Y3a YsV YP3 outside_transaction(proj1 raw_push_closed)_ _(proj1 raw_loop_receipt_path)caller u YvK(proj1 Mc)At eq_refl)as(z&Path&Inside).
pose proof Storage as St.
pose proof(YjC0 O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr&_&Early0&_).
assert(B:Before z).
{ refine(Ykms YXv before_leaf YsV YXu Yb4 caller Before(proj1 Mc)
(Yj98 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)
(Yj9A O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0)
(Yj9C O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)Yb4 receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(Yj9E O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }
destruct St as(_&Fre&_&Rows&_).
destruct(Yj8w O ws item bs pl rows n bo arr tx log buf msg fence first _ caller z(proj1 B))as(hp&H&_).
exact(Ylth O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Fre Rows z hp u B(cut_path_reaches _ _ _ _ _ Path)H Inside).
Qed.
End Exit.
End Qdu6.
Module Qdu7.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ Qck Qfk QL5 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qam QiT QaeN QAd QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY Qag QRL Qan QaJ QbS Qs4 Qn5 QWq Qab QmQ Qb8 QNq QNe Qaq Qae QxJ QdD Qcz QSr Q3z QeT Qb7 Qa7 Qbi QiA Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q7k Qd3U Qd3V.
Import QgF.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai QaN Qao Qcl QaT Qax QaC QAm Qa4 QbN Qkj Qdg Qdm Qbr Qdx Qc4 QED QcqG QaI QaM Qcb QuC QyI Q82 Qaf QdJ Qe6 Qcph Qdq QQn.
Import Basic HostMemory.
Import QhT Qek Qel Qke Qoa Qni QDR QCk QyV QCf Qe4 Qim IRBackCapBuilderShift.
Import QdKP QdKQ QdL8 QdKe QlZ Q8B QdL9 QdLA QdLB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdu6 Qdu2 QPt Q0d QdLD Qkj QaE Qat QcS QWk QRb Qbp QAm Qkg QNI Qax QaP QaH QLv.
Definition Ylti:=match enclosing_on_spine YsV YP3 Ykmr Yeu with Some p=>p|None=>panLang.Skip end.
Definition Yltj:=match Ylti with Seq _ q=>q|_=>panLang.Skip end.
Example YlSO:enclosing_on_spine YsV YP3 Ykmr Yeu=Some Ylti/\
spine_clear YJd YsV Yeu=true/\
Ylti=Seq YsG Yltj/\excludes_site YP3 Ykmr Yltj=true/\
forallb(YaG YP3 Ykmr)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example region_owned:forallb(fun item=>owned after_message YP3(fst(snd(snd item))))(functions guestAst)=true/\
owned after_message YP3 QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:YeY after_message QG.entry_call=[Yeu].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start YvK u ->exists caller,reached QG.entry_call start Yeu caller/\reached Yeu caller YvK u.
Proof.
intros M At;destruct(Ykmj after_message YP3(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At(eq_refl:YP3 YvK=true))as(o&x&O&Ro&Inside).
pose proof(Yc4 after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.
Lemma Yltk(caller u:S):mapped caller ->reached Yeu caller YvK u ->reached Yb4 caller YvK u.
Proof.
intros M A;destruct YlSO as(L&Clear&B&Off&Cl).
destruct(Y3a YsV YP3 Ykmr Cl _ _ L caller u YvK(proj1 M)A eq_refl)as(w&Path&Inside).
pose proof(Ykmy YJd YsV _ w _ caller Path Clear eq_refl)as P1.
apply(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ P1)).
rewrite B in Inside|-*. cbn[before_mark YJd].
destruct(Ya2 _ _ _ _ Inside)as[(X&_)|(p&x&Edge&Rest)];[discriminate X|].
inversion Edge;subst.
- eapply Yn;[eapply reached_child;[apply reached_root|constructor]|exact Rest].
- exfalso;pose proof(YaU _ _ Cl Yltj x YvK u(Yfi _ _ _ _(YP _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))Edge)Off Rest)as Bad;change(true=false)in Bad;discriminate.
Qed.
Theorem Yltl input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YkhY start lower ->forall u,reached QG.entry_call start YvK u ->exists bo raw(Q:footprint),Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YB4 u raw Q.
Proof.
intros D start Ends U P Packets u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller&At&Inside).
destruct(YkiF start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&
(O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&World&Layout&Storage&Pk&_&_) &_&_).
rewrite<-Eq in Storage,Pk.
exists bo,raw.
refine(row_at O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k(lower+1)caller
D M Base At U P World Layout Storage Pk _ u(Yltk caller u(path_mapped _ _ _ _ M At)Inside)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem Yltm:Yjx YsG YltQ.
Proof.
refine(YkhS 14 _ _ _).
- refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Yfy))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof(Yltl input ctxt s0 k 0 D(fun p s r t A E=>YkhT 14 s0 k p s r t Late A E)U1 P1(Ykha input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1))as V.
intros s r t j At Ms Run NT W.
pose proof W as J. unfold YsG in J;rewrite Ya7 in J;cbn[work_layer]in J;unfold Yam in J.
match type of J with context[eval s ?g]=>destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G end;try solve[injection J as<-;vm_compute;discriminate].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in J;[injection J as<-;vm_compute;discriminate|].
destruct(clock s=?0)eqn:C;[injection J as<-;vm_compute;discriminate|].
apply N.eqb_neq in C.
assert(NZ:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(V(dec_clock s)(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G NZ C)))as(bo&raw&Q&Slot&Bo&L&Vec).
exact(YltR s t bo raw Q r j Ms Bo Slot L Vec Run NT W).
Qed.
End Facts.
End Qdu7.
Module Qdu8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import finite_map.
Import QbEA Qci QdNP QWn QU QdNS QdNT QaK Qdj QtK Qd5z QcUF QdNU QdNi QdNr QdlA QdlH QdlJ QdlK QdlN QdlR QdlG QdUZ QdlO.
Local Abbreviation tx:=(Yi guestFn_process_transaction).
Theorem Yltn:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)tx).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yi guestFn_depth0_prepare))).
{ refine(YbT _ _ _(Yav _ _ YcZ YlAl)).
intros input ctxt s0 k((M&_) &A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Way)Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yi guestFn_process_message_call))).
{ refine(YbT _ _ _(Yav _ _(Yav _ _ YcZ Yleb)
(Yav _ _ Ylec(Yav _ _ covered_creation_finish(Yav _ _ Depth(Yav _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k(((M&_) &Driver) &V&F&D&N&C).
pose proof(route_process_message _ M Driver(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _ Call(Yav _ _ YleY(Yav _ _(YleW false)(Yav _ _ Ylea(YleW true))))))).
intros input ctxt s0 k((M&_) &P&C&N&E&B);exact(route_process_transaction _ M C P N E B).
Qed.
End Qdu8.
Module Qdu9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Import Ast.
Import QT QaY Qay QaO Qc5 Q6l QcV QdU Qaw Qyo.
Import list.
Import Qa6I Qak Qa6G Qa6J Qa6H Qa0 QfT QZ Qa6K QaL Qjy Qa1 Qbc Qa6L Qqo Qa6M QQ Qa6O Qa6N Qa6P Qaf Qlb Qd1 Qat QaE.
Import finite_map.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT Qa6K QaFm QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaK4 QaK5 QaK6 Qg5 Qnw QaDf QaG3 Qa6S QaK3 QaK7 QaG4 Qa7w Qa7x QG QbR Qv8 QDv QhI QbM QdJ8 QbJ QcS QaE.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import Qds QU Qcpx Qcpy QoP QtT Qcpw QdJ9 Qb8t Qby.
Local Abbreviation Yb0m:=(Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "n"))).
Definition prefix_round:=Eval vm_compute in match YdL(fun _=>None)Yj9r with Some n=>n|None=>0 end.
Lemma prefix_round_checked:YdL(fun _=>None)Yj9r=Some prefix_round.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_round_work {F}:@Yci F YI Yj9r prefix_round.
Proof. apply(Ye8(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact prefix_round_checked]. Qed.
Lemma prefix_no_continue {F}(s t:state 64 F):evaluate(Yj9r,s)<>(Some panSem.Continue,t).
Proof. intro E;pose proof(YfT Yj9r eq_refl s t _ E)as B;contradiction. Qed.
Lemma prefix_step {F} (s u:state 64 F)i:Ya s(strlit "i")i ->evaluate(Yj9r,s)=(None,u) ->Ya u(strlit "i")(i+n2w 1)%w.
Proof. intros H E;pose proof(Yarx(strlit "i")Yj9r 1 eq_refl s i H)as A;rewrite E in A;exact A. Qed.
Import Qjn.
Definition Ylto {F} bound(s:state 64 F) (m:N):=mapped s/\exists i n,Ya s(strlit "i")i/\Ya s(strlit "n")n/\w2n n<=bound/\w2n i<=w2n n/\m=w2n n-w2n i.
Lemma prefix_scan_work {F} bound(s:state 64 F)n:mapped s ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")n ->w2n n<=bound ->bound<=4294967296 ->QcT.YbM s(While Yb0m Yj9r) (4+(4+prefix_round)*bound).
Proof.
intros M I0 N0 B Sm r t k E NT W.
assert(S0:Ylto bound s(w2n n-w2n(n2w 0:word 64)))by(split;[exact M|exists(n2w 0),n;change(w2n(n2w 0:word 64))with 0;repeat split;auto;lia]).
refine(N.le_trans _ _ _(Ynt YI Yb0m Yj9r(Ylto bound)prefix_round _ _ _ _ _ S0 E NT k W)_).
- intros a m v res u(Ma&i&x&Ai&An&Bx&Ix& ->)G Nz Pos Run Ok.
pose proof(Yeko a(Var Local(strlit "i")) (Var Local(strlit "n"))i x Ai An)as D.
pose proof(Yekm(w2n i)(w2n x)ltac:(lia)ltac:(lia))as L.
rewrite !n2w_w2n in L;rewrite L in D;rewrite D in G.
destruct(N.ltb_spec(w2n i)(w2n x))as[Less|Bad];[|injection G as<-;contradiction Nz;reflexivity].
split;[intros j J;exact(prefix_round_work(dec_clock a)res u j(Ma:mapped(dec_clock a))Run Ok J)|].
destruct res as[o|];[destruct o;try lia;exfalso;exact(prefix_no_continue _ _ Run)|].
assert(Succ:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt x);unfold word_add;change(w2n(n2w 1:word 64))with 1;rewrite w2n_n2w;apply N.mod_small;lia. }
exists(w2n x-w2n(i+n2w 1)%w);split;[rewrite Succ;lia|split;[exact(YQ _ _ _ _ Run(Ma:mapped(dec_clock a)))|]].
exists(i+n2w 1)%w,x;split;[exact(prefix_step(dec_clock a)u i Ai Run)|split;[|repeat split;lia]].
unfold Ya;rewrite(Ybi(strlit "n")Yj9r eq_refl(dec_clock a)u _ Run I);exact An.
- change(YI(While Yb0m Yj9r))with 4;change(w2n(n2w 0:word 64))with 0;nia.
Qed.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->QcT.YbM(set_var k v s)q n) ->QcT.YbM s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Yq4 k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Definition Yltp:N:=200000000000.
Theorem YkSK {F}(s:state 64 F)logs:mapped s ->Ya s(strlit "logs")logs ->Ynl s logs<=4294967296 ->QcT.YbM s(Yi guestFn_logs_encoded_bound)Yltp.
Proof.
intros M L Small r t k E NT W.
eapply N.le_trans;[refine(dec_at _ _ _ _ s _ _ r t k E NT W)|].
- intros n Nread.
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe s _ _(n2w 8)L)(Qby.loaded_word _ _)Nread)as NE.
change(n=ValWord(Yaa(memory s)logs 8))in NE;subst n.
eapply dec_at;intros p P.
eapply dec_at;intros total T.
eapply dec_at;intros i I0;injection I0 as<-.
refine(Yzq _ _ _ _ 5 _ _).
+refine(prefix_scan_work 4294967296 _(Yaa(memory s)logs 8)_ _ _ Small(N.le_refl _)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+intros w _ a b j _ _ J;rewrite Ya7 in J;cbn[work_layer]in J;injection J as<-;vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
Lemma Yltq {F} key sh f args tail a b(s:state 64 F)vs:extra.OPT_MMAP(eval s)args=Some vs ->
(forall p ls rt,clock s<>0 ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->QcT.YbM(set_locals ls(dec_clock s))p a/\
forall v u,evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QcT.YbM(set_locals(locals s|+(key,v))u)tail b) ->QcT.YbM s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros A Call r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A in E,W;destruct(lookup_code(code s)f vs)as[[p[ls rt]]|];[|injection W as<-;lia].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|]. apply N.eqb_neq in C;destruct(Call p ls rt C eq_refl)as[Paid Cont].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res u]eqn:R.
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI p(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Paid res u j R ok J)as body_bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaL YI tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(Cont _ _ eq_refl o final z T good H)end.
injection W as<-;lia.
Qed.
End Qdu9.
Module QduA.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ Qck Qfk QL5 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qam QiT QaeN QAd QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY Qag QRL Qan QaJ QbS Qs4 Qn5 QWq Qab QmQ Qb8 QNq QNe Qaq Qae QxJ QdD Qcz QSr Q3z QeT Qb7 Qa7 Qbi QiA Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q7k Qd3U Qd3V.
Import QgF QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai QaN Qao Qcl QaT Qax QaC QAm Qa4 QbN Qkj Qdg Qdm Qbr Qdx Qc4 QED QcqG QaI QaM Qcb QuC QyI Q82 Qaf QdJ Qe6 Qcph Qdq QQn.
Import Basic HostMemory.
Import QhT Qek Qel Qke Qoa Qni QDR QCk QyV QCf Qe4 Qim IRBackCapBuilderShift.
Import QdKP QdKQ QdtZ Qdtb QdKm QdKN QkE QpX QDi QbM QjZ QCt Qam Qcl Qax Qbi QaT Qao Qaa Qkj Qa4 QAm Qbp QdFq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yi guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Import Qdtc Qdu9 Qat Qcpy Qcq4 QAt QcqG.
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match YmC(Yjh receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YI enc+(Yltp+rest_price).
Lemma receipt_computed:YmC(Yjh receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yi guestFn_logs_bloom)t ->QcT.YbM t(Yi guestFn_logs_bloom)56000000000000000000) ->Yb2 enc en rest rest_price.
Proof.
intro Bloom;refine(YW4 enc en _ 2(YIb enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yi guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yi guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Ye1,enc_work.
Qed.
Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YD4 en logs safe ->Yb2 enc en rest rest_price ->QcT.YbM en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(Yltq(strlit "bound")One(strlit "logs_encoded_bound")_ rest Yltp rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yh(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yi guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1L en entry logs _ Rows ltac:(intros;reflexivity))as(Re&_).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(YkSK entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(Yj9z entry u logs val Le Limits Run)as(-> &_).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YQ _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:Yjx enc receipt_price.
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(YkiW YcZ Yfy)));intros input ctxt s0 k(Facts&Callers).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
destruct(YdXD caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp&H&Low&Hi).
destruct(Inputs I en Way hp H Hi)as(logs&L&Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
Print receipt_price.
End QduA.
Module QduB.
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
Import Parameters SourceSemantics.
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QVg Qak QcX Qa0 QbJ Qir Qjy Qh0 QSm QbR Qat QcB QbM Qjb QaT QG QtT Q26 QdJF.
Definition Yltr:exp 64:=Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))].
Definition ns_row:prog 64:=(Dec(strlit "ns")One(panLang.Load One(Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))]))
(Seq(Assign Local(strlit "access_list_cost") (Op Add[(Var Local(strlit "access_list_cost")); (Op Sub[(panLang.Const(n2w 3000)); (panLang.Const(n2w 100))]); (Panop Mul[(Var Local(strlit "ns")); (Op Sub[(panLang.Const(n2w 2100)); (panLang.Const(n2w 100))])])]))
(Seq(Assign Local(strlit "tokens_in_access_list") (Op Add[(Var Local(strlit "tokens_in_access_list")); (panLang.Const(n2w 80)); (Panop Mul[(Var Local(strlit "ns")); (panLang.Const(n2w 128))])]))
(Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))))).
Definition Ylts:=While(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))ns_row.
Lemma Yltt {F}(s:state 64 F)a v:eval s(panLang.Load One a)=Some v ->exists q,eval s a=Some(ValWord q).
Proof. cbn[eval is_wf_shape];destruct(eval s a)as[[[w]| |]|];try discriminate;intro;exists w;reflexivity. Qed.
Lemma row_values {F} (s t:state 64 F):mapped s ->evaluate(ns_row,s)=(None,t) ->exists data i,Ya s(strlit "recs")data/\ Ya s(strlit "i")(n2w i) /\ ordinaryDomain(data+n2w(i*24+16))%w.
Proof.
intros M;unfold ns_row;rewrite evaluate_eqn;cbn[evaluate_body].
fold Yltr;destruct(eval s(panLang.Load One Yltr))as[v|]eqn:L;[|discriminate].
intro E;clear E.
assert(A:exists q,eval s Yltr=Some(ValWord q)).
{ exact(Yltt _ _ _ L). }
destruct A as(q&Q);pose proof(YkVY s _ _ _(proj2 M)Q L)as D.
unfold Yltr in Q;cbn[eval extra.OPT_MMAP]in Q.
destruct(FLOOKUP(locals s)(strlit "recs"))as[[[d]| |]|]eqn:R;destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);split;[exact R|split;[rewrite n2w_w2n;exact I|]].
rewrite<-word_add_n2w,<-word_mul_n2w,n2w_w2n.
change(Some(ValWord(d+((w*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord q))in Q.
rewrite(proj1 WORD_ADD_0)in Q;injection Q as<-;exact D.
Qed.
Lemma Yltu {F} (s:state 64 F)data i:Ya s(strlit "recs")data ->Ya s(strlit "i")(n2w i) ->eval s Yltr=Some(ValWord(data+n2w(i*24+16))%w).
Proof.
intros D I;unfold Yltr;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord(data+n2w(i*24+16))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Definition remaining {F}(s:state 64 F):N:=match eval s Yltr with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):mapped s ->evaluate(ns_row,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(row_values _ _ M Run)as(data&i&D&I&Dom).
apply YCp in Dom as(_&Limit);change heapEnd with 33806089704 in Limit.
pose proof(Yarx(strlit "i")ns_row 1 eq_refl s _ I)as Nxt.
rewrite Run in Nxt;cbn[YuN]in Nxt;rewrite word_add_n2w in Nxt.
assert(K:Ya t(strlit "recs")data).
{ unfold Ya;rewrite(Ybi(strlit "recs")ns_row eq_refl s t None Run ltac:(vm_compute;auto));exact D. }
unfold remaining;rewrite(Yltu s _ _ D I),(Yltu t _ _ K Nxt).
replace((i+1)*24+16)with(i*24+16+24)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC;cbn[ValWord].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia). lia.
Qed.
Definition row_fee:=Eval vm_compute in match YdL(fun _=>None)ns_row with Some n=>n|None=>0 end.
Lemma Yltv {F}:@Yci F YI ns_row row_fee.
Proof. apply(Ye8(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition Yltw:N:=YI Ylts+(YI Ylts+row_fee)*33806089705.
Lemma Yltx {F}:@Yci F YI Ylts Yltw.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s Yltr)as[[[a]| |]|];lia).
unfold Ylts in Run,W.
refine(N.le_trans _ _ _(Ynt YI _ ns_row(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(Yltv(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x Yltr)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YEu ns_row eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YQ _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition Ylty(p:prog 64):bool:=match p with While(Cmp asm.Lower _(Var Local n)) (Dec x _ _ _)=>bool_decide(n=strlit "n" /\ x=strlit "ns")|_=>false end.
Lemma Yltz:YeY Ylty QG.entry_call=[Ylts].
Proof. vm_compute;reflexivity. Qed.
Print Yltw.
End QduB.
Module QduC.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QjZ Qua.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Import QwV QdIs QMN QdJ0 QdJR.
Definition Ylu0:N:=1000+100*Yje.
Theorem Ylu1 F:@Yci F YI(Yi guestFn_count_tokens_in_data)Ylu0.
Proof.
refine(YkSd[]40 _[strlit "p";strlit "n"]_(specs_nil)_).
intros vs w kx Sh Hx;destruct vs as[|a[|b[|? ?]]];try discriminate Sh;clear Sh.
destruct a as[[p]|?|? ?],b as[[n]|?|? ?].
all:unfold guestFn_count_tokens_in_data;walk;unfold Ylu0,Yje in*;try solve[apply Hx;nums].
1:apply(Yfm(fun l _ a=>exists c z:word 64,l=[(strlit "i",ValWord c);(strlit "zeros",ValWord z);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=Ypd(w2n p)0(w2n c) /\a<=100+100*w2n c));
[eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;nums]|].
1:{ intros l w2 a(c&z& -> &Le&Co);pose proof(YkRO(w2n p)(w2n c)(Ymh p)(N.lt_le_incl _ _(Ymh c)));unfold Yje in*;reduce;split;[apply Hx;nums|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Ymh n);lia))).
all:walk;try solve[apply Hx;nums].
all:assert(New:w2n c+1<=Ypd(w2n p)0(w2n c+1))by(apply Yc5M;assumption).
all:eexists _,_;split;[reflexivity|rewrite E;nums]. }
all:stuck Hx.
Qed.
End QduC.
Module QduD.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QG Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S Qbb Qy2 Qaw QZ Qay Qap QaC Qdr Qak QaG QaL QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN QeP Qmf Qvo QcJ Qde Qac QbZ Qxp Qa0 QnJ Qje Qaa QbJ Qbc QzX Qnk QaE Qpn QcS QmB Qbk QCS Qil Qm9 QcW QaJ Qgd Qa1 QfN Quh QbR Qat QN QT QU QQ.
Import FrameIterationWork QJ Qx8 QtN QbH.
Import Qgt QjJ QK1 QnX QwW Qlq Qwl QwK Qva QEQ QpX QAG Qq4 Qek Qel Qke QdK0 QJN QxQ QdK1 QdKH QCt QcB QbM QDi QdJP QdIq QdJu QdKI QdJ1 QdJR QdKG QdKK Qoe QjZ QcL QGI QrK Qwp QeO QkE QdlW QdlX QdKN QTz.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdlY QSj QdUM QG Qaa Qdla QduB QduC QdLD QdKo.
Definition Ylu2:=(strlit "count_tokens_in_data",Ylu0)::Yler.
Definition Ylu3:=[(Ylty,Yltw)].
Definition Ylu4:=YMN Ylu3(Yjh Ylu2)(Yi guestFn_calculate_intrinsic_cost).
Definition Ylu5:N:=Eval vm_compute in match Ylu4 with Some v=>v|None=>0 end.
Lemma Ylu6:Ylu4=Some Ylu5.
Proof. vm_cast_no_check(eq_refl(Some Ylu5)). Qed.
Definition Ylu7:=Eval vm_compute in signing_step((strlit "calculate_intrinsic_cost",Ylu5)::Ylu2)(strlit "validate_transaction").
Lemma validated:signing_step((strlit "calculate_intrinsic_cost",Ylu5)::Ylu2)(strlit "validate_transaction")=Ylu7.
Proof. vm_cast_no_check(eq_refl Ylu7). Qed.
Theorem Ylu8 {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(YbU q x)Yler ->List.Forall(YbU q x)Ylu7.
Proof.
intros M R G.
assert(T:List.Forall(YbU q x)Ylu2).
{ constructor;[|exact G]. intros ps p sh D;vm_compute in D;injection D as _<- _.
exact(Ye1 _ _ _ _(Ylu1 F)). }
rewrite<-validated;apply signing_step_ok;constructor;[|exact T].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YWN _ _ _ _(YIb _ _ Ylu2 T)_ _ _ Ylu6).
unfold Ylu3;constructor;[|constructor].
intros p H;refine(YknS _ _ _ _ R _ _ _).
exact(YknX start _ _ _(proj1 M)Yltz(Ye1 _ _ _ _ Yltx)p H).
Qed.
Eval vm_compute in List.map snd(List.firstn 3 Ylu7).
End QduD.
Module QduE.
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
 
Import Q6p QdZ9 QdZB QdZC.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start Yno u ->0+1+1<=clock u ->Yo u array ->YlIS u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(YgD start M B(YgE _(proj1 M)Sites))as(U0&P0).
destruct(Ycp _ _ _ U0 P0)as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(Yy1 input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YlIT input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Definition slot_room:N:=4839567.
Definition address_limit:N:=7864300.
Definition row_counts(start:state 64 HostMemory.HostMemory):=
(forall m goal x,YkYP m goal YDl Yno ->spine_slot m(strlit "nal")YXp=true ->m Yno=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,YkYP m goal(Yfd "al_keys")YuZ ->spine_slot m(strlit "nkeys")YuZ=true ->goal<>YuZ ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _ YkOq covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yno u ->Yo u array ->YhoX u array).
{ intros u array Ru Hp;apply(YkOr 2 start u array);refine(Rows0(Yf0 2 u)array(YlO 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YkYQ start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybwp start u Yno M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:YlIS u)by exact(Decoded(Yf0 2 u)array(YlO 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yno in P0.
inversion P0;subst;[exfalso;unfold Yno in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YXp _|-_=>assert(Edge:child_run Yno u YXp(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold Yno;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybwm u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(YxA _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yz)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&Floor&Wide&Field).
exact(YlIU u tx array n Floor Wide Field H ltac:(lia)).
- intros m goal x Route Slot Off R;destruct(YkYQ start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeG _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybwp start u Yno M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=YkOs).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YemL u t array Cu H Fit Nal Way)|unfold YkOs;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
exact(YemP u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(YxA _ _ _ _ _ _ Path Slot);exact Kc.
+destruct(Ybwp start t YuZ M B eq_refl At)as(keys&Pk&Low&High).
assert(W:w2n(n2w c:word 64)=c)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold YkOs in Lc;change(dimword 64)with 18446744073709551616;lia]).
assert(Sm:52*w2n(n2w c:word 64)+8<dimword 64)by(rewrite W;unfold YkOs in Lc;change(dimword 64)with 18446744073709551616;lia).
unfold slot_room;rewrite<- W.
inversion Path;subst;try contradiction.
lazymatch goal with Run:evaluate _=(Some(panSem.Return ?v),?mid) |- _=>refine(YlIQ t(set_var(strlit "al_keys")v(set_locals(locals t)mid))keys _ Kc Sm(path_mapped _ _ _ _ M At)Pk Low High _)end.
eapply continuation_run;eauto.
Qed.
 
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYe(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYg(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YkYd s ->q<>YkYd ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m YkYX YkYd)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYf(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y7m warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYh as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y7m copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYi as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y7m YkYX YkYd)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct YkYj as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:Yb2 QG.entry_call start warm_body row ->Yb2 QG.entry_call start warm_loop(scan_cost(below(strlit "i")YkYZ)warm_body row(address_limit+1)).
Proof.
apply YkOv;[discriminate|exact(YkYl)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YkYZ in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Ycdr(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold YkYZ;cbn[eval OPT_MMAP];pose proof(YkYk x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:Yb2 QG.entry_call start YX1 row ->Yb2 QG.entry_call start copy_loop(scan_cost(below(strlit "i")YkYa)YX1 row address_limit).
Proof.
apply YkOv;[discriminate|exact(YkYm)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "nal")YX1 st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYk x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:Yb2 QG.entry_call start YkYc row ->Yb2 QG.entry_call start YkYd(scan_cost(below(strlit "i")YkYb)YkYc row slot_room).
Proof.
apply YkOv;[discriminate|exact(YkYn)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "nkeys")YkYc st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYk x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs,slot_room in*;lia].
Qed.
End Loops.
End QduE.
Module QduF.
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
Import QduE Q4K Q1c QdLD QdUS QdIs.
Import MarkAccessDescent.
Definition blob_row:prog 64:=(Seq(If(Cmp asm.NotEqual(LoadByte(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Local(strlit "tx")); (panLang.Const(n2w 256))])); (Panop Mul[(Var Local(strlit "j")); (panLang.Const(n2w 32))])])) (panLang.Const(n2w 1)))
(panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 88)))panLang.Skip)
(Assign Local(strlit "j") (Op asm.Add[(Var Local(strlit "j")); (panLang.Const(n2w 1))]))).
Definition nb_exp:exp 64:=Var Local(strlit "nb").
Definition Ylu9:=While(below(strlit "j")nb_exp)blob_row.
Definition YluA(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(If _(panLang.Raise _ _)_)_)=>bool_decide(n=strlit "nb")|_=>false end.
Definition YluB:=Eval vm_compute in List.hd panLang.Skip(YeY(heads YluA)QG.entry_call).
Definition YluC:=Dec(strlit "j")One(panLang.Const(n2w 0))YluB.
Definition YluD(p:prog 64):bool:=match p with Dec _ _ _ a=>heads YluA a|_=>false end.
Definition YluE:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 6))nb_exp) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 87)))panLang.Skip.
Definition YluF:=Seq YluE YluC.
Lemma YluG:
(forallb(YqQ YluA YlH)(functions guestAst)=true/\YeY(Yi4 YluA)QG.entry_call=[YluB;Ylu9]) /\
YpW(heads YluA)YluC/\YluA Ylu9=true/\YeY YluA QG.entry_call=[Ylu9] /\YpW YluD YluF.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma six {F} (x y:state 64 F):evaluate(YluE,x)=(None,y) ->exists n,Ya y(strlit "nb")n/\ w2n n<=6.
Proof.
intros E;destruct(guard_passed _ _ x y(fun m Z=>False_rect _(raise_ends _ _ _ _ Z))E)as(-> &w&G&H).
assert(Z:w=n2w 0)by(apply Classical_Prop.NNPP;intro N;exact(raise_ends _ _ _ _(H N))).
subst w;unfold nb_exp in G;cbn[eval]in G.
destruct(FLOOKUP(locals x)(strlit "nb"))as[[[n]| |]|]eqn:N;try discriminate.
exists n;split;[exact N|]. apply(YkRT(n2w 6)n). injection G;auto.
Qed.
Section Loops.
Context {F:Type}(start:state 64 F)(M:mapped start).
Lemma YluH q u s:reached QG.entry_call start q u ->child_run q u Ylu9 s ->q<>Ylu9 ->Ya s(strlit "j") (n2w 0) /\exists n,Ya s(strlit "nb")n/\w2n n<=6.
Proof.
intros Ru Edge No.
destruct YluG as((D&Only) &Par&Hit&_&Guard).
pose proof(YkYV YluA u s q _ D(YP _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc4 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold YluB in Edge;inversion Edge;subst;reflexivity).
destruct(Yko _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
destruct(Yko _ _ _ _ _ Guard(proj1 M)Rx eq_refl)as(y&Ry&Body).
assert(L:exists n,Ya x(strlit "nb")n/\ w2n n<=6).
{ unfold YluF in Body;inversion Body;subst;eapply six;eassumption. }
destruct L as(n&B&Bound).
unfold YluC in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;split;[apply YaS|].
exists n;split;[apply Yat;[discriminate|exact B]|exact Bound].
Qed.
Theorem YluI row:Yb2 QG.entry_call start blob_row row ->Yb2 QG.entry_call start Ylu9(scan_cost(below(strlit "j")nb_exp)blob_row row 6).
Proof.
change Ylu9 with(While(below(strlit "j")nb_exp)blob_row).
apply YkOv;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "nb")blob_row st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YluH q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists n;split;assumption.
Qed.
End Loops.
End QduF.
Module QduG.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QG Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S Qbb Qy2 Qaw QZ Qay Qap QaC Qdr Qak QaG QaL QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN QeP Qmf Qvo QcJ Qde Qac QbZ Qxp Qa0 QnJ Qje Qaa QbJ Qbc QzX Qnk QaE Qpn QcS QmB Qbk QCS Qil Qm9 QcW QaJ Qgd Qa1 QfN Quh QbR Qat QN QT QU QQ.
Import FrameIterationWork QJ Qx8 QtN QbH.
Import Qgt QjJ QK1 QnX QwW Qlq Qwl QwK Qva QEQ QpX QAG Qq4 Qek Qel Qke QdK0 QJN QxQ QdK1 QdKH QCt QcB QbM QDi QdJP QdIq QdJu QdKI QdJ1 QdJR QdKG QdKK Qoe QjZ QcL QGI QrK Qwp QeO QkE QdlW QdlX QdKN QTz.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdlY QSj QdUM QG Qaa Qdla QduB QduC QdLD QdKo QduF QduD QbR Qat QcB QbM QdIp Qqx.
Definition row_fee:=Eval vm_compute in match YdL(fun _=>None)blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@Yci F YI blob_row row_fee.
Proof. apply(Ye8(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition YjY:=[(YluA,scan_cost(below(strlit "j")nb_exp)blob_row row_fee 6)].
Definition YluJ:=YMN YjY(Yjh Ylu7)(Yi guestFn_check_transaction).
Definition YluK:N:=Eval vm_compute in match YluJ with Some v=>v|None=>0 end.
Lemma YluL:YluJ=Some YluK.
Proof. vm_cast_no_check(eq_refl(Some YluK)). Qed.
Definition YluM:=(strlit "check_transaction",YluK)::Ylu7.
Theorem check_ok {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(YbU q x)Ylu7 ->List.Forall(YbU q x)YluM.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YWN _ _ _ _(YIb _ _ Ylu7 G)_ _ _ YluL).
unfold YjY;constructor;[|constructor].
intros p H;refine(YknS _ _ _ _ R _ _ _).
destruct YluG as(_&_&_&Only&_).
exact(YknX start _ _ _(proj1 M)Only(YluI start M _(Ye1 _ _ _ _ row_work))p H).
Qed.
Print YluK.
End QduG.
Module QduH.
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
Import QIH QPF QP5 QVY QcW Qfg Qgt QOU Qlq QeO Qde QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QFe QSU QyP QTU.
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
Import QAi Qzo QBi QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam QY5 QC4 QkE Q3K QDF Q3t QDS QBj QCv QBR Q1D Q3L Q3U Q3u QU0 Q3v QJN QVp QFe QdcW QSU QIH QddN Q0p QddO QddP QVY Q1R QVe.
Import QTU QdcV QIH QVe Q2v QEc Qwp Qva QnX QwK Qwl QAQ Qyn.
Import Q4r.
Import Base.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL QWm QlK QwV Qzi QzD.
Import Lia List.
Import Qh0 QoQ Qgt QlK Qyn Qnx QbM QbR QjZ Qua Qsw Qfi Qd1 QaZ QJr Qji QNL QqL Qw9 QPJ Qzi QwV QzD QI6 Q13 QEc QTN Qrc QvG Q5p.
Import QddQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QYB QdJT.
Definition YluN:=Ylb lean_rate(op_rows[])op_loops[]200 tab_names[(strlit "htab_grow",([top],0))].
Local Opaque op_rows op_loops.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Local Opaque YluN.
End Price.
End QduH.
Module QduI.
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
 
Import Q6p QdZ9 QdZB QdZC.
Import Qdtl QduH QFe QeO.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
End Loops.
End QduI.
Module QduJ.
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
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw Qam QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QbW QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX QaT Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QdLC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa Qqx QdIo QdJT QdJU QdJS QdKO QdKn Q4P QtT QaO QeO QkE QdKN QdKo QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QbM QTz QdLD QY5 QdOw QdPu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Section Deep.
 
Variables(mark:prog 64->bool) (price:prog 64->N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop(p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote(p:prog 64):option N:=if mark p then Some(price p)else if has_loop p then match p with|Seq a b=>plus(Some 1) (plus(deep_quote a) (deep_quote b))
|If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YI p)) (deep_quote b)
|DecCall key sh f args b=>plus(Some(YI p)) (plus(match YkgU prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b))
|_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YP0:forall p n,plain p=Some n ->Yb2 root start p n.
Hypothesis YL7:YiD root start prices.
Hypothesis rate_ok:Yea C root start rate.
Hypothesis Yl24:forall p,mark p=true ->Yb3 C root start p(price p).
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->Yb3 C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price p=n)as<-by(destruct p;cbn[deep_quote]in Q;rewrite Mk in Q;injection Q as<-;reflexivity);exact(Yl24 p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start YP0 YL7 rate_ok fuel p n _);destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply YhD in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YkgS C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkgT C _ _ _ _ _ _ _ _ _(Y03 C prices rate root start YL7 rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QFS.YkiY C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(YL7 _ _ _ _ _ D Qa).
Qed.
End Deep.
End QduJ.
Module QduK.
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
Import QtJ QNy Qlo Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qck Qac QbN Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S Qd3T QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdLw QdJj Q1n QMV Qiv Qa3 Qae Qdi QaH Qdy Qs1 Qfh QdLx QyV Q3S QdLy Qfg QeM.
Import Basic Ast HostMemory.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q8f Q3S QMV QU0 QaG QaH Qad QdM5 QaS QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qd3T Qcnq QdKy QdL2 QdL1 QdL6 Qvv Qb90 Qo0 QCD QXo Q7I QlZ QdLw QdM2 QdLy Qea QdU5 QdM6 QeO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=2097152/\
room b+160+120*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(Yf0 c sys)(Yf0 c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yo sys h ->w2n h<=w2n tx) ->Yb1 b tx ->Y7 b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(Yzr _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yan b tx 16(Yx r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yx r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yx r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Rr Cc)as End.
unfold room,Ysq,Yo in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yz)eqn:Hi;lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yk0a start lower ->forall sys inc(b:S),reached QG.entry_call start Yai sys ->reached Yai sys Ybm inc ->reached Ybm inc YbB b ->Yl b=Yl inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YPN start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YjQP out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected(YjQO out sys inc b bs pl rows n bo arr Frame Work))as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&Name&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yai sys ->reached Yai sys Ybm inc ->reached Ybm inc YbB b ->Yl b=Yl inc ->accounts_taken sys b).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 1 _ YcZ)(Yov 1 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+1)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof(YkZQ input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(Yf0 1 sys)(Yf0 1 inc)(Yf0 1 b)
(YlO 1 _ _ _ _ Root) (YlO 1 _ _ _ _ Route) (YlO 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End QduK.
Module QduL.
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
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Import Qac Qek Qel Qe4 QCf Qam Qaf QdM4 QdM5 QdM6 QdM7 QdU6 QGg Qfg QdUf QdYY QdYf QdYg QdYr QdYq QU0 Qdtk QduK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition counted_price m tail:N:=YI YnQ+(YI Y9s+(YI YS9+(YI Ye8C+
(1+((YI account_loop+(YI account_loop+account_row_price)*m)+tail))))).
Local Opaque Ydk YbJ source_work.
Theorem builder_counted {F}(C:N)(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 16 acc ->Yan s acc 24 m ->
(forall z,reached YnQ s YbJ z ->mapped z ->has_heap z ->Yff C z YbJ tail) ->Yff C s YnQ(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root YnQ s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YI YnQ)with(YI(Dec(strlit "idx")One(Var Global(strlit "bal_index"))Y9s))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold Y9s in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(Yksi y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yan z acc 24 m)by exact Cell.
replace(YI YS9)with(YI(Dec(strlit "cap")One(Ye84(strlit "aw"))Ye8C))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YN8 z _ acc m c Az Cz Vc)as ->.
rewrite Yksh in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YXt C u _ _ _(count_rounds C YnQ s u(strlit "i")(strlit "cap")Ydk account_row_price m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(Yyu C _ _ _ _ Yksg(Ye1 _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbJ)u)(seq_right_run _ _ _ _ Eq))).
Qed.
Definition YluO:N:=Eval vm_compute in counted_price 0 scan_base.
Definition YluP:N:=Eval vm_compute in scan_byte+(YI account_loop+account_row_price)/120+1.
Eval vm_compute in(YluO,YluP,scan_byte).
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
 
End Facts.
End QduL.
Module QduM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ QaE QJ Qaa Qaf Qax Qao Qcl Qbi QG Qam QbN Qck Qi9 Qjw QlZ QgV QE2 Q7I QAm QU QcP QaT Qac QdJX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdM2 Qfg QeO.
Import Lia.
Import QdUl Qab QeM QkE QaS Qad.
Theorem YluQ {F} (s z t:state 64 F)r:mapped s ->reached Yai s YnQ z ->evaluate(Yai,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YnQ=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Ysq;change(w2n Yz)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Yai s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 YlAo)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YDu tail_mark Yxl(proj1 tail_scope)a x b y(YP _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlAp _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YgT _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End QduM.
Module QduN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ QaE QJ Qaa Qaf Qax Qao Qcl Qbi QG Qam QbN Qck Qi9 Qjw QlZ QgV QE2 Q7I QAm QU QcP QaT Qac QdJX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdM2 Qfg QeO.
Import Lia.
Import QdUl QyV QduM.
Lemma YluR {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok Yai=true ->
(forall d,(forall z,reached Yai(Yf0 1 s)YbJ z ->room s<=room z+d) ->
(forall z,reached Yai(Yf0 1 s)YnQ z ->room s<=room z+d) ->Yff rate s Yai(price+byte*d)) ->Yff(rate+byte)s Yai price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YgT _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached Yai(Yf0 1 s)YbJ z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YlAq(Yf0 1 s)z(Yf0 1 t)r M R(YkOG 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached Yai(Yf0 1 s)YnQ z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YluQ(Yf0 1 s)z(Yf0 1 t)r M R(YkOG 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QduN.
Module QduO.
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
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Import Qac Qek Qel Qe4 QCf Qam Qaf QdM4 QdM5 QdM6 QdM7 QdU6 QGg Qfg QdUf QdYY QdYf QdYg QdYr QdYq QU0 Qdtk QduK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QduL.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
 
End Facts.
End QduO.
Module QduP.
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
Import QcB QdYZ QdYa QdYh QdYn QdYm QdYo QdYp QdYi QdYf QdYY QdYq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Import QdYs QdYw.
Local Opaque YsM sharp_rows YgN paid_quote YaW YvY full_rate Y0G changed squote cquote Yit.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yai sys ->reached Yai sys YbJ z ->settled YbJ z witness_rate lean_extra Yit lean_price).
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
- assert(Body:forall q b,List.In q YCK ->floor_ok q=true ->(forall y,reached YbJ z q y ->calm y q b) ->settled YbJ z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlHk q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled YbJ z q n b In Qq(Ylh _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yi guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_idx_start_storage)YCK)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yi guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_add_storage_write)YCK)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yi guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YWg _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yi guestFn_remove_storage_write)YCK)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
 
Definition low_scan_byte:N:=Eval vm_compute in(YI outer_loop+(economical_price+row_cost lean_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YI outer_loop+(economical_price+row_cost lean_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YlGs(economical_price+row_cost lean_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YlGs 0 0).
rewrite N.mul_assoc;unfold YlGs;rewrite N.mul_0_r.
revert H;generalize((YI outer_loop+(economical_price+row_cost lean_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Yb3 C YbJ z Yit economical_price ->normal_paid C YbJ z Yit lean_price ->Yff C z YbJ(scan_base+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All)
(tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YXt C z _ _ _(YlGw C z(economical_price+row_cost lean_price 1747626)tx out m M H(YlGv C economical_price YbJ z lean_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QduP.
Module QduQ.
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
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Import Qac Qek Qel Qe4 QCf Qam Qaf QdM4 QdM5 QdM6 QdM7 QdU6 QGg Qfg QdUf QdYY QdYf QdYg QdYr QdYq QU0 Qdtk QduK QduL QdYw QduP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Local Opaque Ydk YbJ source_work.
Definition low_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition low_both:N:=Eval vm_compute in QduP.low_scan_byte+(YI account_loop+account_row_price)/120+1.
Eval vm_compute in(low_builder,low_both,QduP.low_scan_byte).
Lemma low_counted m d:120*m<=d ->counted_price m(scan_base+QduP.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YI account_loop+account_row_price<=(low_both-QduP.low_scan_byte)*120)by(vm_compute;discriminate).
assert(V:QduP.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(YI account_loop+account_row_price)low_both QduP.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->forall d,(forall z,reached Yai sys YnQ z ->room sys<=room z+d) ->
(forall z,reached Yai sys YbJ z ->room sys<=room z+d) ->Yb3 lean_builder_rate Yai sys(Yi guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _(transaction_taken YcZ Yfy)
(Yav _ _(Ykso YcZ Yfy)(Yav _ _(transaction_delta YcZ Yfy) (Yav _ _ economical_rate(covered_low_row YcZ Yfy))))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yai sys YnQ s)in At;change(Yff lean_builder_rate s YnQ(low_builder+low_both*d)).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Yksm sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yl b))in Took;rewrite<-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yan(Yl b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yan(Yl b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YXt lean_builder_rate s YnQ _ _(builder_counted lean_builder_rate s(scan_base+QduP.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low lean_builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YKr witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(Ylh _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
Theorem low_heap_at rate:lean_builder_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->forall d,(forall z,reached Yai sys YnQ z ->room sys<=room z+d) ->
(forall z,reached Yai sys YbJ z ->room sys<=room z+d) ->Yb3 rate Yai sys(Yi guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(YbT _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YKr lean_builder_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End QduQ.
Module QduR.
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
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QdLC QaT Qaa Qqx QdIo QdJT QdJU QdJS QdKO QdKn QTz Q4P QtT QaO QeO QkE QdKN QdKo QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QbM QdLD Qdtl Qdto.
Import ListNotations. Open Scope N_scope.
Import Qdu5.
Lemma YluS C(start:state 64 HostMemory.HostMemory):Ykie QG.entry_call start Qdu5.tx_loops ->Yb3 C QG.entry_call start QdJT.warm_loop Qdu5.warm_price.
Proof.
intros L. refine(Yyu C _ _ _ _ _ _);[vm_compute;reflexivity|].
unfold Ykie in L. rewrite List.Forall_forall in L.
apply(L(warm_mark,Qdu5.warm_price)).
- unfold Qdu5.tx_loops. do 5 right. left;reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma YluT C(start:state 64 HostMemory.HostMemory):Ykie QG.entry_call start Qdu5.tx_loops ->Yb3 C QG.entry_call start QdJT.YkYd Qdu5.slots_price.
Proof.
intros L. refine(Yyu C _ _ _ _ _ _);[vm_compute;reflexivity|].
unfold Ykie in L. rewrite List.Forall_forall in L.
apply(L(YkYX,Qdu5.slots_price)).
- unfold Qdu5.tx_loops. do 6 right. left;reflexivity.
- vm_compute;reflexivity.
Qed.
End QduR.
Module QduS.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import QdKV Qec QdKW QbR Qjn QaO QdP Qds Qat QaE.
Local Abbreviation row:=QagB.bloom_log_row.
Local Abbreviation rows:=QagB.bloom_rows.
Import QdKX QDv QcT QlK Qw9 QI6 QdIr QdJ6 Qgt QdRH QdKR QX6 Qlk.
 
Definition YluU {F}(s:state 64 F)m:=forall v u n,eval s Ykhy=Some v ->evaluate(Ykhz,set_var(strlit "log")v s)=(None,u) ->eval u Yki0=Some n ->exists nt,n=ValWord nt/\w2n nt<=m.
Theorem YluV {F}(s:state 64 F)hp out st pad front data i n:YRT s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->i<n ->Yj9o s data n ->Ysl front out(YvE s data i+n2w 16)%w ->YluU s(w2n(Qby.Yaa(memory s)(YvE s data i)16)).
Proof.
intros(M&O&H&S&Hi&Cap&Fit)P I Active(_&Rows) (High&Free)v u z Read Run Field.
pose proof(Yj9t s data i v P I Read)as ->.
set(row:=YvE s data i)in*;set(a:=(row+n2w 16)%w)in*.
set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:QagB.bloom_inv s hp out st pad front a u).
{ refine(QagB.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(Qag6.YdUQ 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:Qcq7.bloom_inv s hp out st pad front a u).
{ refine(Qcq7.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (Qag6.YdUQ 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(Qby.Yaa(memory s)row 16);split;[|exact(N.le_refl _)].
rewrite(Yj9u u row 16 z L Field);unfold Qby.Yaa;unfold a in Keep;rewrite Keep;reflexivity.
Qed.
Lemma YluW {F}(s:state 64 F)nt m:mapped s ->Ya s(strlit "nt")nt ->Ya s(strlit "j")(n2w 0) ->w2n nt<=m ->m<=1048576 ->QcT.YbM s Ykhw(4+1000004*m).
Proof.
intros M Nt J Le Small r t k E Good W.
pose proof(Yaaj s(strlit "j")(strlit "nt")Y8W nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F)M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*YGr nt)in B.
pose proof(Ykhk nt m Le ltac:(change(2^63)with 9223372036854775808;lia));lia.
Qed.
Lemma YluX p:forall a b,declaration_work p(a+b)=declaration_work p a+b.
Proof. induction p;intros;cbn[declaration_work];try lia;rewrite IHp;lia. Qed.
Definition YluY:=declaration_work QagB.bloom_log_row(1+(1000000+declaration_work Yki1(1+(4+4)))).
Theorem YluZ {F}(s:state 64 F)m:mapped s ->YluU s m ->m<=1048576 ->QcT.YbM s QagB.bloom_log_row(YluY+1000004*m).
Proof.
intros M Count Small.
assert(Eq:YluY+1000004*m=declaration_work QagB.bloom_log_row(1+(1000000+declaration_work Yki1(1+((4+1000004*m)+4))))).
{ unfold YluY;replace(1+(4+1000004*m+4))with((1+(4+4))+1000004*m)by lia;rewrite(YluX Yki1(1+(4+4)) (1000004*m)).
generalize(declaration_work Yki1(1+(4+4)))as a;intro a;replace(1+(1000000+(a+1000004*m)))with((1+(1000000+a))+1000004*m)by lia;rewrite(YluX QagB.bloom_log_row(1+(1000000+a)) (1000004*m));reflexivity. }
rewrite Eq;set(k:=declaration_work Yki1(1+((4+1000004*m)+4))).
rewrite whole_row;apply YWn;intros v V.
apply Yzq;[intros r t j;apply(Yki2 F);exact M|].
intros u Run;pose proof(YQ _ _ _ _ Run M)as Mu.
unfold k;apply YWn;intros n N0 z[= <-].
destruct(Count v u n V Run N0)as(nt& -> &Le).
apply Yzq.
- apply(YluW _ nt);[exact Mu| | |exact Le|exact Small];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YQ _ _ _ _ Step Mu).
Qed.
Lemma Ylua:YluY+4<=40000*64.
Proof. vm_compute;discriminate. Qed.
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=YRT s hp out st pad front/\ YD4 s logs(Ysl front out) /\
Ynl s logs=n/\ Ya s(strlit "p")(YoI s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Definition Ylub {F}(s:state 64 F)hp out st pad front logs n(total m:N):=YRT s hp out st pad front/\ YD4 s logs(Ysl front out) /\
Ynl s logs=n/\ Ya s(strlit "p")(YoI s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\
YOR s(YoI s logs)n=total/\m=40000*(total-YOR s(YoI s logs)i).
Lemma Yluc {F}(s:state 64 F)d i n:i<=n ->YOR s d i<=YOR s d n.
Proof.
intro L;replace n with(i+(n-i))by lia;generalize(n-i)as e;intro e;rewrite<-(N2Nat.id e);induction(N.to_nat e)as[|k IH];[rewrite N.add_0_r;lia|].
rewrite Nat2N.inj_succ,<-N.add_1_r,N.add_assoc,Yj9p;lia.
Qed.
Lemma Ylud {F}(s t:state 64 F)d n:memory t=memory s ->YOR t d n=YOR s d n.
Proof.
intro E;rewrite<-(N2Nat.id n);induction(N.to_nat n)as[|k IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r,!Yj9p,IH;unfold Yj9n,YvE;rewrite E;reflexivity.
Qed.
Lemma Ylue {F}(s:state 64 F)hp out st pad front logs n total m:Ylub s hp out st pad front logs n total m ->QcT.YbM s rows(4+m).
Proof.
intros Init r t k E Good W.
refine(N.le_trans _(4+0+m)_(Yl4U YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row(fun s fuel=>Ylub s hp out st pad front logs n total fuel)0 _ m s r t Init E Good k W)_);[|lia].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I&Tot& ->)G NZ Live B Ok h Work.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(Yeko x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite Yekm in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
pose proof(YluZ(dec_clock x)_(proj1 Setup)
(YluV(dec_clock x)hp out st pad front(YoI x logs)i n Setup P I L Bounds(proj1(proj2(Cells i L)))) (proj1(proj2 Bounds i L))res u h B Ok Work)as Row.
change(memory(dec_clock x))with(memory x)in Row;change(YvE(dec_clock x)(YoI x logs)i)with(YvE x(YoI x logs)i)in Row.
pose proof(Yj9p x(YoI x logs)i)as Next;unfold Yj9n in Next;cbv zeta in Next.
pose proof(Yluc x(YoI x logs)(i+1)n ltac:(lia))as Grow;rewrite Tot in Grow.
pose proof Ylua as Base;unfold Qby.Yaa in*.
destruct res as[v|];[pose proof(YfT row eq_refl _ _ _ B)as Fl;destruct v;try contradiction;lia|].
destruct(YkiD(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
destruct(Y1L x u logs _ Layout Keep)as(LayoutU&_).
assert(Cn:Ynl u logs=Ynl x logs)by(unfold Ynl,Qby.Yaa;rewrite Keep by exact C;reflexivity).
assert(Cp:YoI u logs=YoI x logs)by(unfold YoI,Qby.Yaa;rewrite Keep by exact D;reflexivity).
assert(Same:forall j,j<=n ->YOR u(YoI x logs)j=YOR x(YoI x logs)j).
{ intros j Lj;rewrite<-(N2Nat.id j)in*;induction(N.to_nat j)as[|q IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r in*;rewrite !Yj9p,IH by lia;f_equal.
destruct(Cells(N.of_nat q)ltac:(lia))as(C1&C2&C3);cbv zeta in C2,C3.
unfold Yj9n,YvE,Qby.Yaa in*;cbv zeta;rewrite(Keep _ C1);change(memory(dec_clock x))with(memory x);rewrite(Keep _ C2),(Keep _ C3);reflexivity. }
exists(40000*(total-YOR x(YoI x logs)(i+1)));split;[lia|split;[|change(YI(While _ _))with 4;lia]].
unfold Ylub;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybi(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybi(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|split;[rewrite Same by lia;exact Tot|rewrite Same by lia;reflexivity]]].
pose proof(YhO(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Nxt.
rewrite B in Nxt;rewrite<-word_add_n2w;exact Nxt.
Qed.
Definition clear_bloom:=YFt(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yi guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Yci F YI clear_bloom 1000000.
Proof.
refine(YsU F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YFt,loc;open_step;gwalk;try solve[settle|few_bytes].
all:YWH;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Yci F YI(panLang.Return(Const(n2w 0)))2.
Proof.
refine(YsU F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qcpy.
Lemma count_by_budget {F}(s:state 64 F)logs:64*Ynl s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,YOR.
generalize(YoI s logs)as d;intro d.
generalize(Ynl s logs)as n;intro n.
rewrite<-(N2Nat.id n)at 1.
induction(N.to_nat n)as[|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn[row_prefix];unfold Yj9n;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:YRT s hp out st pad front ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front out) ->receipt_budget s logs<=w2n Yz ->QcT.YbM s(Yi guestFn_logs_bloom)118120000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=118120000000000-2000000).
assert(Q:QcT.YbM s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzq;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPC s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Preserve:forall a,Ysl front out a ->memory u a=memory s a).
{ intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(Y1L s u _ _ Data Preserve)as(Layout&Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n Yz)with 2952790016 in Budget.
apply YWn;intros n Nv p Pv i[= <-].
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe u _ _(n2w 8)Lu)(Qby.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe d _ _(n2w 0)Ld)(Qby.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoI u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoI u logs))d)).
assert(Init:Ylub head hp out st pad front logs(Ynl u logs)(YOR head(YoI u logs)(Ynl u logs))(40000*(YOR head(YoI u logs)(Ynl u logs)-YOR head(YoI u logs)0))).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynl;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]]. }
apply(Yzq rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(Ylue _ _ _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
pose proof(Ylud u head(YoI u logs)(Ynl u logs)eq_refl)as Hb;change(YOR u(YoI u logs)(Ynl u logs))with(receipt_budget u logs)in Hb;rewrite Same in Hb;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QduS.
Module QduT.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import SiteTracker QJ Qaw Qagc Qagd.
Import QdKU QduS QdKV QcT.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->QcT.YbM(set_locals ls(dec_clock en))p 118120000000000.
Import Qcpy.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front buf) ->receipt_budget s logs<=w2n Yz ->lreach(YdWh g yes no)s YdWg en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(YkiA s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(YkiB _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb5 en st pad front)by(unfold Yb5 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yi guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- QcT.YbM ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _ _).
all:destruct(Y1L s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &Same).
2:rewrite Same;exact Budget.
assert(Shift:forall a,Ysl front buf a ->Ysl front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y3z in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QduT.
Module QduU.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb.
Import Qcq8 Qage Qcq4 Qcpy Qcq1.
Import Qcq9 QdKU QduT SiteTracker.
Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->lreach(receipt_fields guard g yes no)s YdWg t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qeq.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qeq.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjAM s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUP "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qeq.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qeq.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(YZk(loc "cumulative_gas"),v)=(None,y))by(exact(YdWm _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Status M).
destruct(YbEK v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybi(strlit "start")(YZk(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:Yb5 y st pad front)by(unfold Yb5;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybi(strlit "logs")(YZk(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,Ysl front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y3z in Free;rewrite Area by lia;apply W;lia. }
destruct(Y1L s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY ltac:(rewrite Eq;lia)Scope).
Qed.
End QduU.
Module QduV.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb Qage Qbe Qtl.
Import QUI Qcq9 Qcq4 Qcpy Qcq8 Qcq1.
Import QdKU QduT QduU SiteTracker QJ.
Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front hp) ->lreach(Yi guestFn_encode_receipt)s YdWg t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qeq.Yl0 _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yi guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1L s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(Yj9z entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdWo=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdWo;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(YkiA b t(strlit "buf")YdWo _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybe _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybe _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdWp "succeeded")(YdWp "tx_type")YdWq YdWr)head YdWg t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,Ysl front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y1L s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QduV.
Module QduW.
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
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QcqG QdKT QduV QduT.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:mapped s ->YjJ(Yky(w2n out+96))s ->YdWB s out ->reached Yb4 s(Yi guestFn_encode_receipt)en ->YjAq en ->forall t,reached(Yi guestFn_encode_receipt)en(Yi guestFn_logs_bloom)t ->QcT.YbM t(Yi guestFn_logs_bloom)118120000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdXD s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdXC s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yki9 en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QduW.
Module QduX.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ Qck Qfk QL5 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qam QiT QaeN QAd QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY Qag QRL Qan QaJ QbS Qs4 Qn5 QWq Qab QmQ Qb8 QNq QNe Qaq Qae QxJ QdD Qcz QSr Q3z QeT Qb7 Qa7 Qbi QiA Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q7k Qd3U Qd3V.
Import QgF QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai QaN Qao Qcl QaT Qax QaC QAm Qa4 QbN Qkj Qdg Qdm Qbr Qdx Qc4 QED QcqG QaI QaM Qcb QuC QyI Q82 Qaf QdJ Qe6 Qcph Qdq QQn.
Import Basic HostMemory.
Import QhT Qek Qel Qke Qoa Qni QDR QCk QyV QCf Qe4 Qim IRBackCapBuilderShift.
Import QdKP QdKQ QduW Qdtb QdKm QdKN QkE QpX QDi QbM QjZ QCt Qam Qcl Qax Qbi QaT Qao Qaa Qkj Qa4 QAm Qbp QdFq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yi guestFn_encode_receipt).
Import Qdtc Qdu9 Qat Qcpy Qcq4 QAt QcqG.
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",118120000000000);(strlit "encode_logs",enc_price)].
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match YmC(Yjh receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YI enc+(Yltp+rest_price).
Lemma receipt_computed:YmC(Yjh receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yi guestFn_logs_bloom)t ->QcT.YbM t(Yi guestFn_logs_bloom)118120000000000) ->Yb2 enc en rest rest_price.
Proof.
intro Bloom;refine(YW4 enc en _ 2(YIb enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yi guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yi guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Ye1,enc_work.
Qed.
Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YD4 en logs safe ->Yb2 enc en rest rest_price ->QcT.YbM en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(Yltq(strlit "bound")One(strlit "logs_encoded_bound")_ rest Yltp rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yh(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yi guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1L en entry logs _ Rows ltac:(intros;reflexivity))as(Re&_).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(YkSK entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(Yj9z entry u logs val Le Limits Run)as(-> &_).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YQ _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:Yjx enc receipt_price.
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(YkiW YcZ Yfy)));intros input ctxt s0 k(Facts&Callers).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
destruct(YdXD caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp&H&Low&Hi).
destruct(Inputs I en Way hp H Hi)as(logs&L&Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
Print receipt_price.
End QduX.
Module QduY.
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
Import QAo Qbg3 Qbrv QbiX Qp6 Qwc Q5v QbiZ Qar Qcv QZ Qap Qbg QaF QaD QaR Qa8 Qf9 Qae Qgf QbiV Qbin QCY QcQM QiI Qaa Qbo Qb3 Qbil QbiU Qqz Qjn Qsq Qcd Qwh QbMM QqS Qaq QHM Qad QaA QcQL QIx QbWW Qb6 Qbfe Qbff QFQ QFt QU Qac QbLo QaI Qm3 QY QT QQ QYS Qab QJ QaV Qah QcQO QcQN QN Qcu.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbiy QgK QT QSL Qb09 Qdz QaD QQ QJ QcQP QcQQ QcQR QcQS QcQN QYI QaI QN QG Qaz QCI Qcu QaQ.
Import words alignment.
Import QbiU Qbfe QaD QcQV QiI Qi5 QnQ Qae QwA QcQO Qb6 Qwy Qhe Qm5 Qaz QcQW Qdz Qab QaA Qb3 QY QT QU Qcv Qan QZ Qap QaF QQ QJ QaV Q19 QcQY QcQN QeN Qaa QaI QN Qaq QG Qbo Qcu Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjh QIx Qhe Qbuw QHV Qee QCu Qbfe Qvc Qm5 QgB QbS QcOi QRr QcQT QdC Qcu QdI Qbb QeQ QbL2 QgU QbL3 QDx Qi5 QbL4 Qaxa Qaxc QDL Qxm QTX QaV Qgs Qai QfD Qha Qg3 QN QT QJ QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 Qbv Qck Qax Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd Qd4 Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Import QVz QD0 QSl QcQ Qo0 Qcp Qap QhF Qacr Qby Ql9 Qb09 Qab QkA Qacv QaQ Qb9 QY QaR QwR QbQ QaH Qa9 Qaf QbL1.
Import panSem.
Import Qar Qeb QaB QT QU QQ Qn5 QML Qab QJ Qac QaI QN QaQ Qad QaW QaA QaZ QnS Q7R QkA QhF Qb5 QajH QwR Qgl Qap Qby QG Qai QbQp QNe QZ9 QNq Qbh QaR QZD Qcy Qb07 QeQ Qcp Qa3 Qan Qcz Qao QfR QbE QZ Qas QaqZ QbML QbZW QbZX QO4 QgT QaV Qaa Qaj Qav.
Import panProps.
Import QU2 QXJ Qaj7 QnQ Qb9N QbZZ QcQM QcQO QcQP QwA QcQS QcQR QcQQ QcQW Qwy QcQU QcJm Qm5 QgB QbL5 QbL3 QTX Qaxa QbL7 QbL2 Ql9 QbQp QbZa Qb22 QOQ QhF Qbq Qb00 QdI Qbil QgU Qa6 Qyk Qc5 QHV Qjh QRr QaA Qgf QcQL QkL Qbg1 QbWd Qbg2 Qbrw Qbg3 Q23 Qbrc QbiV Qbrk Qbrl Q5v Q7h Qb6 Qqz Q8O QU6 Qdb Qar Qb5 QY QT QU Q77 QN4 Qdz Q7U QBK QUS Qjr Qcv QxL QZ Qap Qui QbV QaF Qpj Qro QkZ QQ QkA Qbl QJ Qac Qah QcZk QcZx QcZi Q7j QcZP QcZh QMv QcKC QCY Qb8k Q5k QcQq QcQu QeN Qkk QaI Qm3 QN Qaq QG Qa8 Qf9 QmR Qaz Qae Qbo Qcu Qad Qaa Qab Qjq Qlp Qxc Qd3g Qd3e.
Import QcYN QcYM Qxm QCX Qkq Qhe Qbfe QaV SiteTracker QbQW QAo QcQN Qbv QbiX.
Import Qd3e QbA1 Qlk Qci QaO QaL Q9m Qab QaG Qah QaP Qaq Qap QgQ Qag Qcc Qae QPR Q3X QbA2 Qzg QG1 QLO QLT QDb Qeq QDC Qd0 Qpz QbR4 QAK QaF Qac Qb6 QmR QMv.
Import QNS Qjr Qpj QpU Qak Qay QcJ QdY QkW QxF Qs5 QiJ QaS Qqz Qad QZ Qiq QdKt Qf7 Qct QbO QfQ Qzt Qdb Qes Qba Qa1 QaK Qbx Qy0 QyU QyK QtU QDn QxZ Qja Qfa QlT Qns QcKA QcQa QkA Qbz QbV.
Import QjK QyV Q3l QpJ QAN QdKu QdKx Qek Qel Qe4 Qim Qke QdBl QuC Qxi QoN Qlp QOf QN QT QJ Qcl QU QQ QY QcM QkI QbR QX6 Qat QaE Qai Qd3i Qaf Qaa Qx8 QbB Qao Qc8 Qav QdKv Qch Qh6 Qk6 Qw8 Qcb QjO Q87 QmG QaT Qax Qam SiteTracker FrameIterationWork Qcg.
Import QBC QdQ9 QdSf QdSh QZz QbS QdeI QVd QdeJ QdeA.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdAh QdT4 QAN QcH.
Theorem Yluf:YtU Yjr(Yi guestFn_state_restore)QVd.YMj.
Proof.
refine(QdQ9.budget_inside_late 2 _ _ _ _).
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Yfy))).
intros input ctxt s0 k(D&Facts&Meter&_) (result&last&Top&_&Ztime)fin LF.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts,Meter;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgD(set_clock k s0)M Bs(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(evaluate(Yjr,fin))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ LF Top E)as End.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(YjmO input ctxt s0 k 0 fin D(YjZf _ 0 Meter)U1 P1 LF Late)as(Live&_).
intros x rx t w Path Mx.
exact(QdT4.live_entry_credit x x Mx(Live x Path)eq_refl rx t w).
Qed.
Eval vm_compute in QVd.YMj.
End QduY.
Module QduZ.
 
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
Import QKN Q9b.
Import Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU Qacu Qw4 Qayn Qnz QbD QbG Qayo QGF Qayp Qe7 Qayq.
Import extra.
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
Import QaM QNN QKB.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjp Qn7 QhH Qar QY QNT QK5 Qca Qbz Qax Qbg QaD QOh QHm Qb8 Qfm QcSe QeT QcSm QQC Qaq Qas Qne Qaz QOD QPv Qbo Qcj QCB QcF QcI Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QgN Qym QA4 Qdm.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QjR Qaz.
Import Qc2.
Import QbB QLW QiH QpV Qp3 QGu QxH Qym QA4 QaV QBY Qvb Qai QN QT QJ Qag QU QG QQ Qaa Qbw Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 Qcy QgN QsV Qbm Qof QFI QiQ QaM QNN QcSl QcSn Qb0b Q0x QZ6 Qb0Z QcSo QbP Qmm QwC QcTC Qc0 QA9 QYi Q6H Qaz2 QxN QcTD Qcu QcQL QcQJ QacU QcTE Qfn Qdm QaX Qa4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QaM QB1 QaA QaK Qai.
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
Import QG QbC QQ Qah Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmi Qe9 Qe2 Qky Qa6 Qg2 Qb4 Qeg.
Import extra.
Import option.
Import QcQ QaL QgE QaG.
Import asm.
Import list.
Import alist.
Import Qxy Qlx Q5C Q6c Q8M QgP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb4 QaK QG Qah.
Import asm.
Import QgE Qak QU QgP.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QjG Qeg Qxy Qch QgP Qb0Q Qak QaL QaG Qg2 Q8M QaK.
Import Qc5 QbC.
Import QaT Qao QbB.
Import Qb4 Qcl Qfn.
Import QdL.
Import Qky QgE.
Import QCb Qby Q52.
Import QlW Q85 Q5C QZ Qbo QaA Qaz QaV QN QT QJ Qaf Qag Qbr QU QG Qah QQ Qaa Qbz QaX Qa4 Qae Qad Qab Qaj Qbd QaQ QdQ Qav QY Qan Qc9 QaM Qau Qb2 Qdw Qdp Qac Qa9 Qas Qb7 QaW Qcm Qbs Qb1 QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH QgN Qym QK5 QOD QPv QA4 Qdm Qmi QJ6 Q70 Qo9 Q6W Qe9 Qe2 Qa2 Qar QiV QCB Qfe QmT QuT QrL Qb5 QaNb Qb0R Qsh QZG Qb0W.
Import ffi.
Import QBY.
Import QaV Qbr.
Import Qaa Qbz QaX Qae Qad Qaj Qbd QaQ QdQ Qav QY.
Import Qau Qb2 Qac Qaz Qa9 Qas Qb7 QaW Qcm QjR QGa.
Import Qc2 QIZ Qib Qbs Qb1 QKB QNN.
Import Qag Qa7 QQ Qab Qan Qc9 Qdw Qdp Qex QiH Qca Qar Qb0Y Qb0X.
Import Qax Qao Qcl Qb4 QaK QdM Qam QcP QgE Qak QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QN QT QJ Qaf QU Qvt QaO QdA QbL Qld QG Qll Qcs Qbt Qb0b Qb0c QcC7 Qw3 QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaK QG Qah.
Import asm.
Import QU Qfe Qc5 QbC Qaf.
Import Parameters.
Import QaT QaX Qa4 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbB Qdm Qe9 Qb4.
Import extra.
Import option.
Import list.
Import Qcl Qfn.
Import QdL Qai QY Qmi Qe2 Qky QgE.
Import QCb Qby Q52.
Import QlW Qdm Qb0R Q85 Q5C Qaa.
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
Import QaA Qc0 QtD Qr7 Qbr QeD Qdq QiV Qgo QbT QrH Qob QaT Qbi QG QQ Qav Qaj Qai QU Qau Qad Qac QY QiB Qlo Qf0 Qar Qa6 QaD Qa4 Qaz QeE QN QT Qca QgF Qib Qae Qb0b Qdm QaX QQs Qic QJ Qaf QcUl QcUR Qd4r QZ Q50.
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
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QYY QcTE Qb0b QWu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ylug {F}(start x:state 64 F):code start=Yh ->reached Yai start Yce x ->exists s z,clock x<=clock s/\
reached Yai start prepared s/\evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w/\reached prepared s Yce x.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf2 _ _ _ D P Yai start x Yce Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Edge)as T1;pose proof Edge as Ea.
apply YbN0 in Mark;subst p;unfold YbMr in Edge;inversion Edge;subst.
destruct(Yf2 _ _ _ D1 P1 Yai start z YbMr Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Step)as T2;pose proof Step as Eb.
apply YbN1 in Mark;subst p.
assert(Mem:Yy z=Yy v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMs in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(Yfh a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YP _ _ Code _ _ R)B)end. }
destruct(Yf2 _ _ _ D2 P2 Yai start v YbMs Code eq_refl eq_refl R eq_refl)as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Before)as T3;pose proof Before as Ec.
apply YbN2 in Mark;subst p;assert(Route:reached prepared s Yce x)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Ec]|exact Eb]|exact Ea]);rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|].
split;[assumption|split;[assumption|split;[exact(proj1 Mem)|]]].
destruct Mem as(_&w&W);exists w;exact(conj W Route).
Qed.
Theorem Yluh {F} mark fn body arg sites(start en:state 64 F):YbRq mark fn body arg sites ->code start=Yh ->reached Yai start body en ->rooted mark YlH=true ->
(forall x p,reached Yai start p x ->invokes_name fn p=true ->List.In p(YUj fn)) ->exists p s m ls,List.In p sites/\reached Yai start p s/\Ya s arg m/\Ya en(strlit "msg")m/\
QJ.entry_call s fn[Var Local arg]body ls One/\en=set_locals ls(dec_clock s) /\reached p s body en.
Proof.
intros((D&P) &Header&_&_&Fn&Only&Args)C R Rt Sel;unfold rooted in Rt;apply andb_true_iff in Rt as(Initial&Off);apply negb_true_iff in Off.
destruct(Yf2 _ _ _ D P Yai start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbRm in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Sel _ _ At Marked)as Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;pose proof Enter as Whole;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[pose proof L as L0;injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Yfh v(eq_sym Sh))as(m& ->).
eexists p,s,m,_;split;[exact Member|split;[exact At|split;[exact V|split;[|split;[exact Whole|exact(conj eq_refl Path)]]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Section Route.
Context {F:Type} (start sys:state 64 F) (C0:code start=Yh) (Top:reached QG.entry_call start Yai sys).
Lemma Ylui:code sys=Yh.
Proof. exact(YP _ _ C0 _ _ Top). Qed.
Theorem Yluj(x:state 64 F):reached Yai sys Yce x ->exists p s z,reached Yai sys Yay p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
reached Yai sys prepared s/\evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\
exists w,Ya z(strlit "snapshot")w/\reached prepared s Yce x.
Proof.
intros At;pose proof Ylui as C.
destruct(Ylug sys x C At)as(s&z&Tx&Rs&Store&Same&W).
destruct(Ykz4 start sys C0 Top s Rs)as(x0&u&en&zz&ret&_&_&_&_&_&_&_&_&Ru&Prep).
destruct(Ykyx start sys C0 Top YbN8 YP9 u after_open_site(proj1(proj2 preparation_origins))Ru eq_refl eq_refl)as(p&Rp&Edge).
assert(E:u=p).
{ inversion Edge as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst u.
assert(Ct:YP9=Yay)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite Ct in Rp.
exists p,s,z;exact(conj Rp(conj Prep(conj Tx(conj Rs(conj Store(conj Same W)))))).
Qed.
Theorem Yluk(x:state 64 F)msg:reached Yai sys root_open x ->Ya x(strlit "msg")msg ->exists en,reached Yai sys Ycj en/\Ya en(strlit "msg")msg/\Yy x=Yy en/\reached Ycj en root_open x.
Proof.
intros Site Msg;destruct root_parent_chain as(A&B&D&G).
destruct(Ykyx start sys C0 Top _ _ _ _ A Site eq_refl eq_refl)as(s1&At1&E1).
destruct(Ykyx start sys C0 Top _ _ _ _ B At1 eq_refl eq_refl)as(s2&At2&E2).
destruct(Ykyx start sys C0 Top _ _ _ _ D At2 eq_refl eq_refl)as(s3&At3&E3).
destruct(Ykyx start sys C0 Top _ _ _ _ G At3 eq_refl eq_refl)as(en&At&E).
assert(Path:reached Ycj en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbQP YbQN)en YbQN s3)in E.
inversion E;subst;match goal with R:evaluate(YbQP,_)=(None,_) |- _=>apply YbQT in R;subst end.
unfold YbQN in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQM in E2;inversion E2;subst;unfold YbQL in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem Ylul(x:state 64 F):reached Yai sys Yce x ->exists p s o ls rt child t msg,reached Yai sys Yay p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
(exists z,evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) /\
reached Yai sys root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\
exists en site w lw,reached Yai sys Ycj en/\Ya en(strlit "msg")msg/\Yy o=Yy en/\
List.In site[Ye5;Yrb(strlit "process_message")] /\reached Yai sys site w/\
Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ycj en/\reached Ycj en Yay p/\reached Yay p Yce x.
Proof.
intros At;pose proof Ylui as C.
destruct(Yluj x At)as(p&s&z&Rp&Prep&Tx&Rs&Store&Same& (snap&W0&Px0)).
pose proof(ex_intro(fun w=>Ya z(strlit "snapshot")w)snap W0)as W.
assert(PX:reached Yay p Yce x).
{ eapply Yn;[|exact Px0]. eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Prep]. }
assert(Ct:YP9=Yay)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite<-Ct in Rp.
destruct(Ykyx start sys C0 Top YbN9 root_open p YP9(proj2(proj2 preparation_origins))Rp eq_refl eq_refl)as(o&Ro&Edge).
assert(OP:reached root_open o Yay p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeel o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YP9=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(Yfh v Sh)as(child& ->)end.
match goal with Ev:evaluate(Yfv,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(Yluk o msg Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(Yluh _ _ _ _ _ sys en process_callers C Ren eq_refl(Ykyw start sys C0 Top _))as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists _,s,o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exists z;exact(conj Store(conj Same W))|]]]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(conj(Yn _ _ _ _ _ _ EO OP)PX))))))))).
Qed.
End Route.
Theorem Ylum(start sys x:state 64 HostMemory.HostMemory):code start=Yh ->reached QG.entry_call start Yai sys ->reached Yai sys Yce x ->exists p msg o ls rt child t en,
(Y9C start x p msg \/Yaou start x p msg) /\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\
reached Yai sys Ycj en/\Ya en(strlit "msg")msg/\Yy o=Yy en/\clock x<=clock p/\clock p<=clock en.
Proof.
intros C Top At.
pose proof(YP _ _ C _ _ Top)as Cs.
destruct(Ylul start sys C Top x At)as(p&s&o&ls&rt&child&t&msg&Rp&Prep&Tx&Snapshot&Ro&Ent&Run&Ep&Msg&en&site&w&lw&Ren&Men&Gen&In&Rw&Mw&Een&WPen&EP&PX).
assert(Up:forall q u,reached Yai sys q u ->reached QG.entry_call start q u)by(intros q u R;exact(Yn _ _ _ _ _ _ Top R)).
exists p,msg,o,ls,rt,child,t,en.
split.
2:{ exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Ren(conj Men(conj Gen(conj(YaE _ _ _ _ PX)(YaE _ _ _ _ EP)))))))))). }
destruct Snapshot as(z&Store&Same&Snap).
destruct In as[<-|[<-|[]]].
- left;exists s,z,o,ls,rt,child,t,w,lw;rewrite<-Een.
exact(conj(Up _ _ Rp)(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj PX(Up _ _ Rw)))))))))))))))))).
- right.
destruct(Ykyy start sys C Top _ _ _ _ w ordinary_route_checked Rw eq_refl)as(e&Re&Route).
destruct(Yluh _ _ _ _ _ sys e route_callers Cs Re eq_refl(Ykyw start sys C Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Ykz3 start sys C Top sc Rc)|].
exists s,z,o,ls,rt,child,t,w,lw,sc,els;rewrite<-Ee,<-Een.
exact(conj(Up _ _ Rp)(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj PX(conj(Up _ _ Rc)(conj(ex_intro _ m Mc)(conj Enter Route)))))))))))))))))))).
Qed.
End QduZ.
Module Qdua.
 
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
Import QKN Q9b.
Import Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU Qacu Qw4 Qayn Qnz QbD QbG Qayo QGF Qayp Qe7 Qayq.
Import extra.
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
Import QaM QNN QKB.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjp Qn7 QhH Qar QY QNT QK5 Qca Qbz Qax Qbg QaD QOh QHm Qb8 Qfm QcSe QeT QcSm QQC Qaq Qas Qne Qaz QOD QPv Qbo Qcj QCB QcF QcI Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QgN Qym QA4 Qdm.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QjR Qaz.
Import Qc2.
Import QbB QLW QiH QpV Qp3 QGu QxH Qym QA4 QaV QBY Qvb Qai QN QT QJ Qag QU QG QQ Qaa Qbw Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 Qcy QgN QsV Qbm Qof QFI QiQ QaM QNN QcSl QcSn Qb0b Q0x QZ6 Qb0Z QcSo QbP Qmm QwC QcTC Qc0 QA9 QYi Q6H Qaz2 QxN QcTD Qcu QcQL QcQJ QacU QcTE Qfn Qdm QaX Qa4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QaM QB1 QaA QaK Qai.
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
Import QG QbC QQ Qah Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmi Qe9 Qe2 Qky Qa6 Qg2 Qb4 Qeg.
Import extra.
Import option.
Import QcQ QaL QgE QaG.
Import asm.
Import list.
Import alist.
Import Qxy Qlx Q5C Q6c Q8M QgP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb4 QaK QG Qah.
Import asm.
Import QgE Qak QU QgP.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QjG Qeg Qxy Qch QgP Qb0Q Qak QaL QaG Qg2 Q8M QaK.
Import Qc5 QbC.
Import QaT Qao QbB.
Import Qb4 Qcl Qfn.
Import QdL.
Import Qky QgE.
Import QCb Qby Q52.
Import QlW Q85 Q5C QZ Qbo QaA Qaz QaV QN QT QJ Qaf Qag Qbr QU QG Qah QQ Qaa Qbz QaX Qa4 Qae Qad Qab Qaj Qbd QaQ QdQ Qav QY Qan Qc9 QaM Qau Qb2 Qdw Qdp Qac Qa9 Qas Qb7 QaW Qcm Qbs Qb1 QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH QgN Qym QK5 QOD QPv QA4 Qdm Qmi QJ6 Q70 Qo9 Q6W Qe9 Qe2 Qa2 Qar QiV QCB Qfe QmT QuT QrL Qb5 QaNb Qb0R Qsh QZG Qb0W.
Import ffi.
Import QBY.
Import QaV Qbr.
Import Qaa Qbz QaX Qae Qad Qaj Qbd QaQ QdQ Qav QY.
Import Qau Qb2 Qac Qaz Qa9 Qas Qb7 QaW Qcm QjR QGa.
Import Qc2 QIZ Qib Qbs Qb1 QKB QNN.
Import Qag Qa7 QQ Qab Qan Qc9 Qdw Qdp Qex QiH Qca Qar Qb0Y Qb0X.
Import Qax Qao Qcl Qb4 QaK QdM Qam QcP QgE Qak QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QN QT QJ Qaf QU Qvt QaO QdA QbL Qld QG Qll Qcs Qbt Qb0b Qb0c QcC7 Qw3 QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaK QG Qah.
Import asm.
Import QU Qfe Qc5 QbC Qaf.
Import Parameters.
Import QaT QaX Qa4 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbB Qdm Qe9 Qb4.
Import extra.
Import option.
Import list.
Import Qcl Qfn.
Import QdL Qai QY Qmi Qe2 Qky QgE.
Import QCb Qby Q52.
Import QlW Qdm Qb0R Q85 Q5C Qaa.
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
Import QaA Qc0 QtD Qr7 Qbr QeD Qdq QiV Qgo QbT QrH Qob QaT Qbi QG QQ Qav Qaj Qai QU Qau Qad Qac QY QiB Qlo Qf0 Qar Qa6 QaD Qa4 Qaz QeE QN QT Qca QgF Qib Qae Qb0b Qdm QaX QQs Qic QJ Qaf QcUl QcUR Qd4r QZ Q50.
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
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QYY QcTE Qb0b QWu.
Import QduZ SiteTracker QDb QDC Qeq QQX Qckx Qdj QbC Qcl Qax QN QJ.
Import QdBr.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition prep_mark(p:prog 64):bool:=match p with|If _(DecCall _ _ f[] (Dec _ _ _(Dec _ _ _(panLang.Call(Some(_,Some(_,_)))_ _))))_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Lemma Ylun:YpW prep_mark after_open_site.
Proof. unfold YpW;vm_compute;repeat split;reflexivity. Qed.
Fixpoint leaves(p:prog 64):bool:=match p with|Raise _ _=>true|panLang.Return _=>true|Seq a b=>leaves a||leaves b|If _ a b=>leaves a&&leaves b|_=>false end.
Lemma Yluo {F} p:leaves p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intro L;try discriminate L;intros s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:A;[discriminate E|].
apply orb_true_iff in L as[L|L];[exact(IHp1 L _ _ A)|exact(IHp2 L _ _ E)].
- apply andb_true_iff in L as(L1&L2).
destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(IHp1 L1 _ _ E)|exact(IHp2 L2 _ _ E)].
- repeat(let x:=lazymatch type of E with context[match ?x with _=>_ end]=>x end in destruct x);discriminate E.
- repeat(let x:=lazymatch type of E with context[match ?x with _=>_ end]=>x end in destruct x);discriminate E.
Qed.
Definition Ylup:=match Yj6 with Seq a _=>a|_=>panLang.Skip end.
Definition Yluq:=match Yj6 with Seq _ b=>b|_=>panLang.Skip end.
Definition Ylur:=match Ylup with If g _ _=>g|_=>Const(n2w 0)end.
Definition Ylus:=match Ylup with If _ a _=>a|_=>panLang.Skip end.
Example handler_shape:Yj6=Seq Ylup Yluq/\Ylup=If Ylur Ylus panLang.Skip/\leaves Ylus=true/\
excludes_site Yiu3 restore_free Ylup=true.
Proof. split;[reflexivity|split;[reflexivity|split;vm_compute;reflexivity]]. Qed.
Definition Ylut:=match Yluq with Seq a _=>a|_=>panLang.Skip end.
Definition Yluu:=match Yluq with Seq _ b=>b|_=>panLang.Skip end.
Example tail_shape:Yluq=Seq Ylut Yluu/\excludes_site Yiu3 restore_free Yluu=true/\
(exists a d,Ylut=panLang.Call d(strlit "state_restore")a/\match d with Some(_,Some _)=>False|_=>True end).
Proof. split;[reflexivity|split;[vm_compute;reflexivity|]]. do 2 eexists;split;[reflexivity|exact Logic.I]. Qed.
Lemma Yluv {F}(h w:state 64 F):evaluate(Ylup,h)=(None,w) ->w=h.
Proof.
intro E;destruct handler_shape as(_&S&Lv&_);rewrite S,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval h Ylur)as[[[v]| |]|];try discriminate E.
destruct(negb _)in E;[exfalso;exact(Yluo _ Lv _ _ E)|rewrite evaluate_eqn in E;injection E as<-;reflexivity].
Qed.
Lemma Yluw {F}(h u:state 64 F)q:code h=Yh ->lreach Yj6 h q u ->Yiu3 q=true ->u=h.
Proof.
intros C R Mk;destruct handler_shape as(S&_&_&Ex);destruct tail_shape as(T&Er& (a&d&Q&Pl)).
rewrite S in R.
destruct(tseq _ _ _ _ _ _ _(lr0 _ _)R)as[(-> &_)|[Rl|(w&Ev&_&Rr)]];[discriminate Mk| |].
{ exfalso;pose proof(YaU _ _ Yiu4 _ _ _ _ C Ex(Yac _ _ _ _ Rl));congruence. }
apply Yluv in Ev;subst w;rewrite T in Rr.
destruct(tseq _ _ _ _ _ _ _(lr0 _ _)Rr)as[(-> &_)|[Rl|(w&Ev&Rq&Rx)]];[discriminate Mk| |].
2:{ exfalso;pose proof(YaU _ _ Yiu4 _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Ev)C)Er(Yac _ _ _ _ Rx));congruence. }
rewrite Q in Rl;destruct(lreach_first _ _ _ _ Rl)as[(_& ->)|(p&x&Edge&_)];[reflexivity|].
exfalso;inversion Edge;subst;exact Pl.
Qed.
Example prep_scope:forallb(YaG(fun _=>false)restore_free)(functions guestAst)=true/\
excludes_site(fun _=>false)restore_free preparation=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example restore_origin:List.forallb(YqQ restore_body_mark restore_fn)(functions guestAst)=true/\
List.forallb(YaG(YhY restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY restore_body_mark(fun _=>false))(fun _=>true)preparation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylux {F}(p x:state 64 F):code p=Yh ->reached preparation p(Yi guestFn_state_restore)x ->exists depth finish h exn,reached preparation p YaY depth/\Yy depth=Yy p/\
evaluate(YaY,depth)=(Some(Exception(strlit "EvmErr")exn),finish) /\
reached preparation p Yj6 h/\Yl h=Yl finish/\Yl x=Yl h.
Proof.
intros C R;destruct restore_origin as(D&P0&P1);destruct prep_scope as(Cl&Cr).
destruct(Yf2 _ _ _ D P0 preparation p x _ C P1 eq_refl R eq_refl)as(q&u&At&_& [Bad|(f&args&ls&rt&Fn&Here&_& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mk:Yiu3 q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YM3 _ _ _ _ _ _ Yiu4 Cl Cr C At Mk)as Rl.
clear R At Here;rewrite(proj1 prep_shape)in Rl.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)Rl)as[(-> &_)|(w&G&_&Ra)];[discriminate Mk|].
pose proof(branch_run YbA1 Y8J panLang.Skip p w G)as Branch.
destruct(negb _)eqn:Sel;[|destruct(lreach_first _ _ _ _ Ra)as[(-> &_)|(? & ? &Bad&_)];[discriminate Mk|inversion Bad]].
assert(Arm:reached preparation p Y8J p)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
unfold Y8J in Ra.
destruct(tdec _ _ _ _ _ _ _ _ _ _(lr0 _ _)Ra)as[(-> &_)|(b&ls1&rt1&val&mid&En&Ev&Sh&L1&Rb)];[discriminate Mk|].
assert(Mem:Yy mid=Yy p).
{ destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals ls1(dec_clock p))mid _ C Ev). }
pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cm;change(code mid=code p)in Cm.
pose proof(Yn _ _ _ _ _ _ Arm(Yac _ _ _ _ L1))as At1.
unfold YbA4 in Rb.
destruct(tdecl _ _ _ _ _ _ _ _ _(lr0 _ _)Rb)as[(-> &_)|(v1&_&L2&Rc)];[discriminate Mk|].
pose proof(Yn _ _ _ _ _ _ At1(Yac _ _ _ _ L2))as At2.
unfold YbA3 in Rc.
destruct(tdecl _ _ _ _ _ _ _ _ _(lr0 _ _)Rc)as[(-> &_)|(v2&_&L3&Rd)];[discriminate Mk|].
pose proof(Yn _ _ _ _ _ _ At2(Yac _ _ _ _ L3))as At3.
clear At1 At2 L1 L2 L3 Rb Rc.
unfold YJs in Rd,At3.
destruct(lreach_first _ _ _ _ Rd)as[(-> &_)|(q1&h&Edge&Rh)];[discriminate Mk|].
pose proof(reached_child _ _ _ _ _ _ At3(Yvh _ _ _ _ Edge))as Ah.
inversion Edge;subst.
lazymatch goal with En:entry_call _ _ _ ?bd _ _,Ex:evaluate(?bd,_)=(Some(Exception _ ?e),?fin) |- _=>rename En into Enter;rename Ex into Raised;set(finish:=fin)in*;set(ex:=e)in*end.
pose proof Enter as(vs2&_&Look2&_).
assert(Fn2:FLOOKUP Yh(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
lazymatch type of Look2 with lookup_code(code ?st)_ _=_=>assert(C3:code st=Yh)by exact(eq_trans Cm C);pose proof(Yaj st _ _ _ _ _ _ _ _ C3 Fn2 Look2)as Eb end.
subst.
lazymatch type of Rh with lreach _ ?hh _ _=>assert(Ch:code hh=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Raised)C3)end.
pose proof(Yluw _ _ _ Ch Rh Mk)as ->.
pose proof(YbN _ _ _ _ _ _ _ _ _ At3 ltac:(split;reflexivity)Enter)as Ad.
do 3 eexists;exists ex;split;[exact Ad|split;[exact Mem|split;[exact Raised|split;[exact Ah|split;reflexivity]]]].
Qed.
Section Opening.
Context {F:Type} (start sys:state 64 F) (C0:code start=Yh) (Top:reached QG.entry_call start Yai sys).
Theorem Yluy(p:state 64 F):reached Yai sys preparation p ->exists o ls rt child t msg,reached Yai sys Yay p/\reached Yay p preparation p/\
reached Yai sys root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\
exists en site w lw,reached Yai sys Ycj en/\Ya en(strlit "msg")msg/\Yy o=Yy en/\
List.In site[Ye5;Yrb(strlit "process_message")] /\reached Yai sys site w/\
Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ycj en/\reached Ycj en Yay p.
Proof.
intros At;pose proof(Ylui start sys C0 Top)as C.
assert(Rp:reached Yai sys YP9 p).
{ destruct(Ykyx start sys C0 Top prep_mark after_open_site p preparation Ylun At eq_refl eq_refl)as(u&Ru&Edge).
assert(E1:u=p).
{ unfold after_open_site in Edge;inversion Edge;subst;try reflexivity.
all:exfalso;lazymatch goal with Eb:prepared=preparation|- _=>pose proof(f_equal prep_mark Eb)as Bad;vm_compute in Bad;discriminate Bad end. }
subst u.
destruct(Ykyx start sys C0 Top YbN8 YP9 p after_open_site(proj1(proj2 preparation_origins))Ru eq_refl eq_refl)as(v&Rv&Next).
assert(E2:p=v).
{ inversion Next as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst v;exact Rv. }
assert(PP:reached Yay p preparation p).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(Ct:YP9=Yay)by(rewrite(proj1 child_tail_shapes);reflexivity).
destruct(Ykyx start sys C0 Top YbN9 root_open p YP9(proj2(proj2 preparation_origins))Rp eq_refl eq_refl)as(o&Ro&Edge).
assert(OP:reached root_open o Yay p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeel o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YP9=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(Yfh v Sh)as(child& ->)end.
match goal with Ev:evaluate(Yfv,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(Yluk start sys C0 Top o msg Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(Yluh _ _ _ _ _ sys en process_callers C Ren eq_refl(Ykyw start sys C0 Top _))as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact PP|]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(Yn _ _ _ _ _ _ EO OP))))))))).
Qed.
End Opening.
Definition Yluz(start p:state 64 HostMemory.HostMemory)msg:=exists o ls rt child t w lw,reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Ya w(strlit "msg")msg/\
Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\Yy o=Yy(set_locals lw(dec_clock w)) /\
reached Ye5 w Ycj(set_locals lw(dec_clock w)) /\
reached Ycj(set_locals lw(dec_clock w))Yay p/\
reached QG.entry_call start Ye5 w.
Theorem Ylv0(start sys p:state 64 HostMemory.HostMemory):code start=Yh ->reached QG.entry_call start Yai sys ->reached Yai sys preparation p ->reached QG.entry_call start Yay p/\reached Yay p preparation p/\
exists msg,Yluz start p msg \/exists child,Yjx1 start p msg child.
Proof.
intros C Top At.
pose proof(YP _ _ C _ _ Top)as Cs.
destruct(Yluy start sys C Top p At)as(o&ls&rt&child&t&msg&Rp&PP&Ro&Ent&Run&Ep&Msg&en&site&w&lw&Ren&Men&Gen&In&Rw&Mw&Een&WPen&EP).
assert(Up:forall q u,reached Yai sys q u ->reached QG.entry_call start q u)by(intros q u R;exact(Yn _ _ _ _ _ _ Top R)).
split;[exact(Up _ _ Rp)|split;[exact PP|exists msg]].
destruct In as[<-|[<-|[]]].
- left;exists o,ls,rt,child,t,w,lw;rewrite<-Een.
exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(Up _ _ Rw))))))))))).
- right;exists child.
destruct(Ykyy start sys C Top _ _ _ _ w ordinary_route_checked Rw eq_refl)as(e&Re&Route).
destruct(Yluh _ _ _ _ _ sys e route_callers Cs Re eq_refl(Ykyw start sys C Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Ykz3 start sys C Top sc Rc)|].
exists o,ls,rt,t,w,lw,sc,els;rewrite<-Ee,<-Een.
exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj(Up _ _ Rc)(conj Enter Route)))))))))))).
Qed.
End Qdua.
Module Qdub.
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
Definition fee_rate:N:=90000000000000.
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
End Qdub.
Module Qduc.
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
Import Qdub QdWo QdXD QdW8 QjJ Qgt QdXC.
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
End Qduc.
Module Qdud.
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
 
Import QdWX QdWo QdX3 Qwl QwK QdJo QdX8 Ql4 QSV QaN Qa6A Qbp Qa6Z Qduc Qdub QdW8 QcS QaE.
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
End Qdud.
Module Qdue.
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
 
Import Qdud QdWo Qdub QdX8.
Definition lean_rate:N:=90000000000000.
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
End Qdue.
Module Qduf.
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
Import QPj QyP QdJo QnX QdJl Qa6h Qa6q QdWW QdTM Qdue QdW8 QdWB.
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
End Qduf.
Module Qdug.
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
Import QPj QyP QdJo QnX QdJl Qa6h Qa6q QdWW QdTM Qdue QdW8 QdWB.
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
End Qdug.
Module Qduh.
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
Import QPj QyP QdJo QnX QdJl Qa6h Qa6q QdWW QdTM Qdue QdW8 QdWB.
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
Import Qau QcT QbM QyA QJ QoK Qa6h Qa6j Qa6A Qbp QSV Qa6i Qa6C Qa2u QaN QcB QjZ Qa6g Qa6p Qa6q QU QUZ Qgt QjJ QK1 QdJt Qw9 Qdau Qdb0 Qduf Qdug.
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
End Qduh.
Module Qdui.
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
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
Import Lia.
Import Ast HostMemory.
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcvM QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QcvJ Qd6x QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QyI QdDP QdF Qh6 QdDQ QAq QRI QLK.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q81 QTK Q62 QND Qc2y Q4F QlA Qcdv Qzw QUW Qcdz Qcdy QeT QXW Q7C Qcu8 QUN Q6u.
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QG Qaf Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qaw QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq Qdx Qc4 Qbv Qf3 QbC QbE QfC Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QdLC QaT QdIo QdJT QdJU QdJS QdKO QdKn Q4P QtT QdKN QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QTz QdLD QY5 QdOw QdPu QaZ QU QT QbM QcT QQ QN QcL QcS QaE QJ Qaa QCt QjZ QeM Qad Qgu QaO QbH Qx8 Qag Qqx Qfg QeO QkE QdKo QaS QlY Qau Qdk Qco Qat.
Import Qdb6 QdPv Qqk QWu QdWZ QdWa QdW8 Qb4 QaK Qe9 QbC Qa6h Qdj QN Qdua.
Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u ->
(q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
 
Definition start_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f[]) (Seq(panLang.Call _ _ _)_)=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition Ylv1(p:prog 64):bool:=if prep_mark p then true else start_mark p.
Lemma Ylv2:YeY prep_mark QG.entry_call=[preparation] /\YeY start_mark QG.entry_call=[Yce] /\
prep_mark Yce=false/\prep_mark preparation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ylv3 c l p:=exit_price(YMN[]c)c(Ycn l)p.
Fixpoint way_rows c(l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yh f with Some(_,(p,_))=>match Ylv3 c l p with Some n=>way_rows c((f,n)::l)fs|None=>None end|None=>None end end.
Definition undo_row:mlstring*N:=(strlit "state_restore",QVd.YMj).
Definition pair_row:mlstring*N:=(strlit "pre_alt_bn128_pairing_check",Qduh.tight_wrapper_price).
Definition Ylv4:=List.map strlit["run_precompile";"frame_prologue";"frame_start"].
 
Definition Ylv5(l:list(mlstring*N)):=List.filter(fun a=>negb(bool_decide(fst a=strlit "state_restore")))l.
Definition prep_quote base seed:=Ylv3(Yjh(undo_row::base)) (Ylv5 seed)preparation.
Lemma Ylv6 g m l f:Ycn((g,m)::l)f=if bool_decide(g=f)then Some m else Ycn l f.
Proof. unfold Ycn;cbn[List.find fst];destruct(bool_decide(g=f));reflexivity. Qed.
Lemma Ylv7 g m l:Ylv5((g,m)::l)=if bool_decide(g=strlit "state_restore")then Ylv5 l else(g,m)::Ylv5 l.
Proof. unfold Ylv5;cbn[List.filter fst];destruct(bool_decide(g=strlit "state_restore"));reflexivity. Qed.
Lemma Ylv8 l f n:Ycn(Ylv5 l)f=Some n ->Ycn l f=Some n.
Proof.
induction l as[|[g m]l IH];[trivial|].
rewrite Ylv7,Ylv6;destruct(bool_decide(g=strlit "state_restore"))eqn:G.
- intro Q;destruct(bool_decide(g=f))eqn:H;[exfalso|exact(IH Q)].
apply bool_decide_spec in H,G;subst f g;clear IH;induction l as[|[g m0]l IH];[discriminate Q|].
rewrite Ylv7 in Q;destruct(bool_decide(g=strlit "state_restore"))eqn:G;[exact(IH Q)|].
rewrite Ylv6,G in Q;exact(IH Q).
- rewrite Ylv6;destruct(bool_decide(g=f));[trivial|exact IH].
Qed.
Definition Ylv9 base seed:=match way_rows(Yjh(pair_row::base))seed Ylv4 with Some l=>Ylv3(Yjh(pair_row::base))l start_call|None=>None end.
Definition YlvA base seed:=plus(Some 1) (plus(Ylv9 base seed) (Ylv3(Yjh base)seed YuM)).
Definition YlvB a b base seed:=QduJ.deep_quote Ylv1(fun p=>if prep_mark p then a else b) (YMN[] (Yjh base)) (Yjh base) (Ycn seed)400%nat Ycj.
Section Row.
Context {F:Type} (C:N).
Local Opaque exit_price YMN Ycn Yjh.
Theorem YlvC root(start:state 64 F)c names:YiD root start c ->forall l m,Yea C root start(Ycn l) ->way_rows c l names=Some m ->Yea C root start(Ycn m).
Proof.
intros E;induction names as[|f fs IH];intros l m R Q;cbn[way_rows]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(Ylv3 c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YHG C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlN5 _ c(Ycn l)C root start(YWN root start[]c E(List.Forall_nil _))E R p n W).
Qed.
Lemma YlvD root(start:state 64 F)c l p n:YiD root start c ->Yea C root start(Ycn l) ->Ylv3 c l p=Some n ->Yb3 C root start p n.
Proof. intros E R W;exact(YlN5 _ c(Ycn l)C root start(YWN root start[]c E(List.Forall_nil _))E R p n W). Qed.
Lemma YlvE root(start:state 64 F)q z r:reached root start q z ->Yea C root start r ->Yea C q z r.
Proof. intros At R f ps p sh n D Q;exact(Ylh _ _ _ _ _ _ _ At(R f ps p sh n D Q)). Qed.
Lemma YlvF root(start:state 64 F)q z base:reached root start q z ->List.Forall(YbU root start)base ->List.Forall(YbU q z)base.
Proof. intros At G;refine(List.Forall_impl _ _ G);intros a;exact(YknT _ _ _ _ At a). Qed.
Lemma YlvG(s:state 64 F)p q a b:mapped s ->has_heap s ->Yff C s p a ->
(forall u,evaluate(p,s)=(None,u) ->mapped u ->has_heap u ->Yff C u q b) ->Yff C s(Seq p q) (1+(a+b)).
Proof.
intros M H P Q.
intros r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:El;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ El Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaL YI q u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ El ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(YQ _ _ _ _ El M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma launch_pairs(s:state 64 F):panSem.code s=Yh ->
(forall en,reached Yce s(Yi guestFn_frame_start)en ->Yl en=Yl s ->pairs_ok(Yi guestFn_frame_start)en) ->forall u,reached start_call s Yn3 u ->frame_values u.
Proof.
intros C0 All u R.
destruct(reached_first_step _ _ _ _ R)as[(Bad&_)|(p1&s1&Edge&Rest)];[discriminate Bad|].
assert(Path:reached Yce s p1 s1)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge]).
unfold start_call in Edge;inversion Edge;subst.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&_&Look&_)end.
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C0 Fn Look)as ->.
exact(All _ Path eq_refl u Rest).
Qed.
Theorem YlvH base seed a b n root(x:state 64 F):panSem.code x=Yh ->
(forall p u q,reached root x q u ->List.In q(YeY p QG.entry_call) \/p q=false) ->List.Forall(YbU root x)base ->Yea C root x(Ycn seed) ->
(forall p,reached root x preparation p ->Yb2 preparation p(Yi guestFn_state_restore)QVd.YMj) ->
(forall s en,reached root x Yce s ->reached Yce s(Yi guestFn_frame_start)en ->Yl en=Yl s ->pairs_ok(Yi guestFn_frame_start)en) ->prep_quote base seed=Some a ->YlvA base seed=Some b ->YlvB a b base seed=Some n ->Yb3 C root x Ycj n.
Proof.
intros C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(YIb root x base G)as E.
refine(QduJ.deep_quote_ok Ylv1 _ _ _(Ycn seed)400%nat C root x(YWN root x[] (Yjh base)E(List.Forall_nil _))E R _ Ycj n Q).
intros p Mk s Rs Ms Hs;destruct Ylv2 as(S1&S2&N1&Y1);unfold Ylv1 in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(YbU preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(YlvF _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(Yi guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(YlvD preparation s _(Ylv5 seed)preparation a(YIb _ _ _ Gs) (fun f ps p sh n D Q=>YlvE _ _ _ _ _ Rs R f ps p sh n D(Ylv8 seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
unfold YlvA in Qb;apply YhD in Qb as(one&rest& [= <-] &Qb& ->);apply YhD in Qb as(f&d&Qf&Qd& ->).
change Yce with(Seq start_call YuM).
refine(YlvG s start_call YuM f d Ms Hs _ _).
+assert(Cs:panSem.code s=Yh)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(Gs:List.Forall(YbU start_call s) (pair_row::base)).
{ apply List.Forall_cons;[|exact(YlvF _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst pair_row]in D.
assert(Fn:FLOOKUP Yh(strlit "pre_alt_bn128_pairing_check")=Some([],(Yi guestFn_pre_alt_bn128_pairing_check,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros u r t k Hu Mu;exact(Qduh.tight_pairs_work start_call s u Hu Mu(launch_pairs s Cs(fun en=>Pairs s en Rs)u Hu)r t k). }
pose proof(YIb _ _ _ Gs)as Es.
unfold Ylv9 in Qf;destruct(way_rows _ seed Ylv4)as[l|]eqn:Ql;[|discriminate Qf].
pose proof(YlvC start_call s _ Ylv4 Es seed l(YlvE _ _ _ _ _ As R)Ql)as Rl.
exact(YlvD start_call s _ l start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x YuM u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(YlvD root x _ seed YuM d E R Qd u Au Mu Hu).
Qed.
End Row.
End Qdui.
Module Qduj.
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
Import Qat QJ QeO QkE QdKo QFS.
Open Scope N_scope.
Section Prefix.
Variable fuel:nat.
Variables(charge:N) (plain:prog 64->option N) (prices rate:mlstring->option N).
Fixpoint stop_at(d:nat) (p:prog 64):prog 64:=match d with|O=>p|S i=>match p with Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>stop_at i q|_=>p end end.
Fixpoint prefix_quote(d:nat) (p:prog 64):option N:=match d with|O=>Some charge|S i=>match p with|Seq a b=>plus(Some 1) (plus(row_quote plain prices rate fuel a) (prefix_quote i b))
|Dec _ _ _ b=>plus(Some(YI p)) (prefix_quote i b)
|DecCall key sh f args b=>plus(Some(YI p)) (plus(match YkgU prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (prefix_quote i b))
|_=>None end end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YP0:forall p n,plain p=Some n ->Yb2 root start p n.
Hypothesis YL7:YiD root start prices.
Hypothesis rate_ok:Yea C root start rate.
Theorem prefix_ok d:forall p n,prefix_quote d p=Some n ->Yb3 C root start(stop_at d p)charge ->Yb3 C root start p n.
Proof.
induction d as[|i IH];intros p n Q Tail.
{ injection Q as<-;exact Tail. }
destruct p;cbn[prefix_quote]in Q;try discriminate Q.
- apply YhD in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q Tail)).
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
exact(paid_seq C _ _ _ _ _ _(row_quote_ok plain prices rate C root start YP0 YL7 rate_ok fuel _ _ Qa) (IH _ _ Qb Tail)).
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkgT C _ _ _ _ _ _ _ _ _(Y03 C prices rate root start YL7 rate_ok _ _ Ca) (IH _ _ Qb Tail)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QFS.YkiY C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb Tail));intros ps body rt D;exact(YL7 _ _ _ _ _ D Qa).
Qed.
End Prefix.
End Qduj.
Module Qduk.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QEU QaE Qat Qah Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h Qcf Qao Qbj QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qax Qmw QGR QTk QGG QP8 Qb1 Qar Qez Qbm Qaw QZA Qc5 QHT Qdg QbE Qmn Qkr QVy QgO QjL Qc8 QL5 QgM QdR QV3 Qjw Qgg Qc6 Qdn Qjm QZ QWd Qda QiT QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qn7 QT QU Qca Qan QuR Qmr Qq2 Qai Qc2 QvP QeT QdQ QjR Qae Qay QtJ QNy Qlo QaH Qa3 Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qck Qac QbN Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S QJM QgV QE2 Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qd3T Qcnq QdKy QdL2 QdL1 QdL6 Qvv Qb90 Qo0 QCD QXo Q7I QlZ QdLw QdM2 QdLy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Import QdU4 Qdll.
Theorem delta_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yk0a start lower ->forall sys(z:S),reached QG.entry_call start Yai sys ->reached Yai sys YbJ z ->lower+1<=clock z ->outer_delta sys z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(Yks7 sys z(YP _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3;pose proof(YaE _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YDr input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdW start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YPN start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Yj6A start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YjQP out start sys o inc inc bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(builder_directory_floor out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&Dir& (owns&Tabs&Cover) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YjQP out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected(YjQO out sys inc b bs pl rows n bo arr Frame Work)). }
exact(delta_from_directory sys z1 bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir).
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem transaction_delta:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yai sys ->reached Yai sys YbJ z ->outer_delta sys z).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 1 _ YcZ)(Yov 1 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+1)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof(YkZQ input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(delta_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Yf0 1 sys) (Yf0 1 z)
(YlO 1 _ _ _ _ Root) (YlO 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
End Facts.
End Qduk.
Module Qdul.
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
Import QtJ QNy Qlo Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qck Qac QbN Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S Qd3T QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdLw QdJj Q1n QMV Qiv Qa3 Qae Qdi QaH Qdy Qs1 Qfh QdLx QyV Q3S QdLy Qfg QeM.
Import Basic Ast HostMemory.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q8f Q3S QMV QU0 QaG QaH Qad QdM5 QaS QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qd3T Qcnq QdKy QdL2 QdL1 QdL6 Qvv Qb90 Qo0 QCD QXo Q7I QlZ QdLw QdM2 QdLy Qea Qdll QdM6 QeO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=2097152/\
room b+160+128*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(Yf0 c sys)(Yf0 c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yo sys h ->w2n h<=w2n tx) ->Yb1 b tx ->Y7 b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(Yzr _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yan b tx 16(Yx r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yx r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yx r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Width Rr Cc)as End.
unfold room,Ysq,Yo in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yz)eqn:Hi;lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yk0a start lower ->forall sys inc(b:S),reached QG.entry_call start Yai sys ->reached Yai sys Ybm inc ->reached Ybm inc YbB b ->Yl b=Yl inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YPN start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YjQP out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected(YjQO out sys inc b bs pl rows n bo arr Frame Work))as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&Name&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yai sys ->reached Yai sys Ybm inc ->reached Ybm inc YbB b ->Yl b=Yl inc ->accounts_taken sys b).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 1 _ YcZ)(Yov 1 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+1)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof(YkZQ input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(Yf0 1 sys)(Yf0 1 inc)(Yf0 1 b)
(YlO 1 _ _ _ _ Root) (YlO 1 _ _ _ _ Route) (YlO 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End Qdul.
Module Qdum.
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
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qdp QbW Qq9 Qmr Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 Qb1 Qar Qez QeD QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 Q7k Q1V QCb QXd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S Qd3T QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdLw QdJj Q1n.
Open Scope N_scope.
Import QMV Qiv Qa3 Qae Qdi QaH Qdy Qs1 Qfh QdLx QyV Q3S.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
 
Import QdLy Qfg QeM QIk Qbh QdmG QdmE QdmF Qdll.
 
Definition pair_at {F}(low:N)(sys z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yan z tx 32 out/\Yan z out 24 c/\
w2n c<=1966078/\room z+160+128*w2n c<=room sys/\
forall st,reached YbJ z Ygm st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\128*w2n c+144*w2n d<=251658240/\room z+128*w2n c+144*w2n d<=room sys.
Lemma YlvI {F}(s u:state 64 F)hp h0 r q(lo:N):table_stride r=24 ->Ybd s hp r ->Ybd u h0 q ->Yau q=32 ->Yaw(YZ q)r ->lo<=w2n hp ->
(forall b n,YZ r b n ->lo<=w2n b/\w2n b+n<=w2n hp) ->
(forall b n,YZ q b n ->lo<=w2n b/\w2n b+n<=w2n hp) ->exists c d,Yj s(Yx r)24=panSem.Word c/\Yj u(Yx q)24=panSem.Word d/\memaddrs u(Yx q+n2w 24)%w/\
lo+128*w2n c+144*w2n d<=w2n hp.
Proof.
intros Width R Q W Apart Order Br Bq.
destruct(Ykrq s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(Ykrq u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Cn|split;[exact Dd|]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q))by exact(Ykrr _ _ _ Pr Pq(Ylfn r q Apart)).
pose proof(Ykro _ _ lo(w2n hp) (le_n _)Order Pairs(fun x I=>match List.in_app_or _ _ _ I with
or_introl J=>match Ykrp r x J with ex_intro _ b(ex_intro _ n(conj Seg E))=>eq_ind_r(fun y=>0<snd y/\lo<=fst y/\fst y+snd y<=w2n hp) (conj(eq_ind x(fun y=>0<snd y)(proj1(Ir x J))_ E) (Br b n Seg))E end|or_intror J=>match Ykrp q x J with ex_intro _ b(ex_intro _ n(conj Seg E))=>eq_ind_r(fun y=>0<snd y/\lo<=fst y/\fst y+snd y<=w2n hp) (conj(eq_ind x(fun y=>0<snd y)(proj1(Iq x J))_ E) (Bq b n Seg))E end end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Width in Sum;rewrite W in Wd.
pose proof(N.mul_le_mono_l _ _(YcX(table_arrays_at q)+1)Wd)as Mq.
clear -Sum Mq Hc Hd Order;lia.
Qed.
Lemma YlvJ(initial sys z:S)bs tx msg fence first owns h0 outer sources low:mapped initial ->reached QG.entry_call initial YbJ z ->
(forall h,Yo sys h ->w2n h<=w2n tx) ->w2n tx+72<=w2n(Yx outer) ->Y7 z bs tx msg fence first owns ->(forall p k,Ydp sources p k ->owns p k) ->
(forall p k,Ydp sources p k ->w2n tx+96<=w2n p) ->Yia z tx h0 outer sources ->
(forall st,reached YbJ z Ygm st ->low<=clock st ->(exists X,YhN st h0 sources X) /\Ykd z st tx) ->pair_at low sys z.
Proof.
intros M Root Limit Floor Tabs Cover High Dir All.
destruct(delta_from_directory sys z bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir)as(tx1&out&c&Ts1&Slot1&Cell&Took).
pose proof Dir as(Ts&Slot&_);rewrite Ts in Ts1;injection Ts1 as<-.
pose proof Tabs as(hp&old&fresh&warm&Hp&_&Cap&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &ND&Fit).
destruct(Ylfr z tx old fresh warm Fresh ND)as(a&r&_&Ir&_&_&_&Sr&Width).
destruct(Rdy r ltac:(apply List.in_or_app;left;apply List.in_or_app;right;exact Ir))as(Rr&Away).
pose proof(proj2 Slot)as So;rewrite(proj2 Sr)in So;injection So as Eq.
pose proof(proj2 Slot1)as So;rewrite(proj2 Sr)in So;injection So as Eo.
rewrite<-Eq in Floor.
assert(Few:w2n c<=1966078).
{ destruct(QdmG.single_entries z hp r Width Rr)as(c0&Cc&_&Le).
pose proof(proj2 Cell)as C2;rewrite<-Eo,Cc in C2;injection C2 as<-;exact Le. }
exists tx,out,c;split;[exact Ts|split;[exact Slot1|split;[exact Cell|split;[exact Few|split;[exact Took|]]]]].
assert(Br:forall b n,YZ r b n ->w2n tx+72<=w2n b/\w2n b+n<=w2n hp).
{ intros b n Seg;pose proof(Ypx z hp r b n Rr Seg);split;[lia|].
destruct Rr as(Base&Key&Wide&Cont).
exact(proj2(proj2(Ycw z hp _ _ _ _ Cont Base Wide b n Seg))). }
assert(Order:w2n tx+72<=w2n hp).
{ destruct(Br(Yx r)88 ltac:(unfold YZ,YtA;left;split;reflexivity));lia. }
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeOz YbJ initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&key0&ptr0&_&_&Item&_&Ptr&_).
destruct(YkaI en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkZe initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Own:forall b n,YZ q b n ->Ydp sources b n)by(intros b n J;exact(ex_intro _ q(conj I(conj Wd J)))).
assert(Apart:Yaw(YZ q)r)by(intros b len e k J Seg;exact(Away b len e k(Cover b len(Own b len J))Seg)).
assert(Bq:forall b n,YZ q b n ->w2n tx+72<=w2n b/\w2n b+n<=w2n hp).
{ intros b n J;pose proof(High b n(Own b n J));pose proof(Fit b n(Cover b n(Own b n J)))as(_&_&End);split;lia. }
destruct(YlvI z st hp h0 r q(w2n tx+72)Width Rr Rq Wd Apart Order Br Bq)as(c1&d&C1&Cn&Dd&Sum).
pose proof(proj2 Cell)as C2;rewrite<-Eo,C1 in C2;injection C2 as ->.
destruct(QdmG.joint_entries z st hp h0 r q Width Rr Rq Wd Apart)as(c2&d2&E1&_&E2&_&Whole).
rewrite C1 in E1;injection E1 as<-;rewrite Cn in E2;injection E2 as<-.
exists ptr,d;rewrite<-Ad in*;split;[exact Ptr|split;[split;[exact Dd|exact Cn]|split;[exact Whole|]]].
unfold room,Ysq,Yo in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Cap).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yz)eqn:Hi;clear -Sum Limit Cap Order;lia.
Qed.
End Qdum.
Module Qdun.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QXV.
Import Qij Qag Qaf Qaa QIk QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QbA QnM Qdh Qfd Qhz QkS Qep QwC QrD QFR QOr Qsj QDu Qdo.
Import QDd.
Import QZ QbT QsD Qd6 Qcz Qb8 Qqw Qfm QQt QQl QuM QBH QsS Qck QbN QYx QPo Qpr Qxq QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN QXh QVU QzW Qr4 QBn QjH QE4 Qyc QbP QOS Qby Qxf QWr Qea QYm QYn QyD QzK Qa3 QEI Qcj QMo Qls QMJ QUC QVK QAM QfO QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT Qkm QBa QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QT QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QJ Qac QGx QAx QYc QHg QaR QN Qaq QG Qaz Qvx Qu4 QsT QwU QfJ QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QY QaQ QaI QU Qae QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QTm QdD.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
 
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYo QcuP QcuQ Qcuc Qcuf Qcud Qcug Qcuh Qcui Qcue Qcuj Qcuk Qcul Qcum Qcun Qcuo Qcup QcnU QcnT.
 
Import QlZ Qcuq QdJc QdJg.
Theorem scan_outer_origin input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in
let reserve:=fun p k=>YdF(Ydz arr)item p k \/Q p k in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Yba start ws ->Yby b msg ->Yl b=Yl en ->Ykw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q) ->YlM en dir ->YaC en ws item ->Yl9 tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yo5 en dir tx ->96<=w2n stop-w2n packet ->YqS tailfin en tx packet ->YEr item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,mid) ->reached YbB b YbJ mid ->let High:=YdF(Ydz arr)item in
Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgR pl bo a ->YfA owns lo bs arr buf a) ->
(forall c len,Q c len ->24<=len/\YPi arr buf tx packet msg c len) ->Yaw Q item ->
(forall p k,seed p k ->forall c len,Q c len ->YV c len p k) ->
(forall c len,Q c len ->Ykc b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->Yj mid tx 32=Yj b tx 32/\
exists h0 outer sources,Yia mid tx h0 outer sources/\
Y7 mid bs tx msg fence first(fun b n=>owns b n \/Ydp sources b n) /\
(forall p k,Ydp sources p k ->w2n packet+96<=w2n p) /\
forall inner,reached YbJ mid Ygm inner ->lower<=clock inner ->
(exists X,YhN inner h0 sources X) /\Ykd mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(Yka7 input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&SnapOuter&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Ydp sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ypx tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)YbB b _ _(YP _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yeg mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Ykc b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjIT bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydp sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ypx tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(Ycw tailfin h0(Yx r) (Yau r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YM6 mid bs tx msg fence first owns Q Src _ _).
- exact(YixS mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yej mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdK mid dir(Ypp Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(YBt mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YixR b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(Yixr b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
split;[exact(proj1(proj2(proj2 SnapOuter)))|].
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|split;[intros p k J;exact(proj1(SrcSpan p k J))|]]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaH=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Yk5 input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YCk pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YCk pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->YfA owns lo bs arr buf a).
{ intros a J;refine(Yixt bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J));
[unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)YbC=Some(ValWord buf)).
{ rewrite(proj2(Yal _ _(proj1 builder_key_checks)YbB b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Yba start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both
D Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya8 mid top' top actual item(YaQ mid top' actual Rd')
(YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjJE mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YV in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjIQ;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End Qdun.
Module Qduo.
Import Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz QYo QcnS QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaW QaH.
Import QXV.
Import Qij Qag QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QbA Qdh Qfd Qhz QkS Qep QwC QrD QFR.
Import QbT QsD Qd6 Qcz Qb8 Qqw Qfm QQt QQl QuM QBH QsS QYx QPo Qpr Qxq QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN QXh QVU QzW Qr4 QBn QjH QE4 Qyc QbP QOS Qby QWr Qea QYm QYn QyD QzK Qa3 QEI Qcj.
Import QMJ QUC QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QGx QAx QYc QHg QaR QG Qaz Qvx Qu4 QsT QwU QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QaQ QaI QU Qae QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QdD QN QT Qaf QJ Qbt QbX QaP QaT QqF Qck QbN Qay Qap Qaa Qac QdR Qda QyY QeT Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QN5 QrD QVJ QW7 Qd8 Qep QcF.
Import QEE QbA QwC Qfd QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QdD QXz Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa Qac Qb32 QiG Qys Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QyY QeT QR5 QNU QcpL Q7k Qd3S Qcar QLZ QZn QMP QJM QaR Qd3T.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import Qu4 QsT QwU QlZ QgV QdJh.
 
Import Qdun Qea.
Theorem builder_directory_floor packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai sys ->reached Yai sys Ybm en ->reached Ybm en YbB b ->Yl b=Yl en ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,z) ->lower<=clock z ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbR sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yas out ->reached Yas out Ybm en ->YjQJ packet sys out en b bs pl rows n bo arr) ->YdW start en bs arr ->reached YbB b YbJ z ->exists tx msg fence first h0 outer sources,
(forall h,Yo sys h ->w2n h<=w2n tx) /\
w2n tx+72<=w2n(Yx outer) /\Yia z tx h0 outer sources/\
(exists owns,Y7 z bs tx msg fence first owns/\forall p k,Ydp sources p k ->owns p k) /\
(forall p k,Ydp sources p k ->w2n tx+96<=w2n p) /\
forall inner,reached YbJ z Ygm inner ->lower<=clock inner ->
(exists X,YhN inner h0 sources X) /\Ykd z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YPN start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(YivY start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbX b hp ws item)by(change(YbX(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaE _ _ _ _ ToEn);pose proof(YaE _ _ _ _ Build);pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Yivo start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Yivp ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YUn _ _ _ Code Route key J).
exact(YUn _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(YixE sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Yivq start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)YbC=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)YbC=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YixA sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YV c l p k)by(intros c l[]).
pose proof(YixF sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yak bs tx)by(unfold Yak;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:YqS tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Yiet tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YV bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YV;lia. }
unfold YV in Gap;lia. }
pose proof(Yeg b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Yivx sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite<-Frame;exact Htop. }
destruct(YixB sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Yf1J sys b(YCa sys en b AcOrigin(YFq en b Frame))Origin Pair0)as Pair.
destruct(YixG sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdK b dir(YiP c l))by(intros c l[]).
assert(Limit0:YdK b dir(Ypp Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YBt b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->forall c k,YZ ix c k ->(forall p0 k0,Q p0 k0 ->YV p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yze en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YGN b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ypx b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaC en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Yqc en b w0 i0 Live(f_equal(@Yy _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:YaC b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(Y7C item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Yixp sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgR pl bo a ->YfA region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfA;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YYD sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(scan_outer_origin input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(OuterKept&h0&outer&sources&Dir0&Rt&High&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Limit|split].
{ apply(Name(Build_record_table 32 20 24 8));[unfold tx_rows;cbn[List.In];tauto|].
change(Yj b tx 32=panSem.Word(Yx outer));rewrite<-OuterKept;exact(proj2(proj1(proj2 Dir0))). }
split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|split;[intros p k J;pose proof(High p k J);lia|exact All]]].
Qed.
End Qduo.
Module Qdup.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QEU QaE Qat Qah Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h Qcf Qao Qbj QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qax Qmw QGR QTk QGG QP8 Qb1 Qar Qez Qbm Qaw QZA Qc5 QHT Qdg QbE Qmn Qkr QVy QgO QjL Qc8 QL5 QgM QdR QV3 Qjw Qgg Qc6 Qdn Qjm QZ QWd Qda QiT QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qn7 QT QU Qca Qan QuR Qmr Qq2 Qai Qc2 QvP QeT QdQ QjR Qae Qay QtJ QNy Qlo QaH Qa3 Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qck Qac QbN Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S QJM QgV QE2 Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qd3T Qcnq QdKy QdL2 QdL1 QdL6 Qvv Qb90 Qo0 QCD QXo Q7I QlZ QdLw QdM2 QdLy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Import Qduo Qdll Qdum.
Lemma YlvK {F}(c:N)(sys z:state 64 F):pair_at c(Yf0 c sys)(Yf0 c z) ->pair_at 0 sys z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Few&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Few|split;[exact Le|]]]]].
intros st At _;exact(All(Yf0 c st)(YlO c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Theorem YlvL input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yk0a start lower ->forall sys(z:S),reached QG.entry_call start Yai sys ->reached Yai sys YbJ z ->lower+1<=clock z ->pair_at(lower+1)sys z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(Yks7 sys z(YP _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3;pose proof(YaE _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YDr input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdW start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YPN start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Yj6A start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YjQP out start sys o inc inc bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(builder_directory_floor out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&Dir& (owns&Tabs&Cover) &High&All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YjQP out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected(YjQO out sys inc b bs pl rows n bo arr Frame Work)). }
refine(YlvJ start sys z1 bs tx msg fence first owns h0 outer sources(lower+1)M(Yn _ _ _ _ _ _ Root At)Limit Floor Tabs Cover High Dir All).
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem Yb5N:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yai sys ->reached Yai sys YbJ z ->pair_at 0 sys z).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 1 _ YcZ)(Yov 1 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+1)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof(YkZQ input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
refine(YlvK 1 sys z(YlvL input ctxt s0(k+1)0 D U1 P1 Scans(Yf0 1 sys) (Yf0 1 z)
(YlO 1 _ _ _ _ Root) (YlO 1 _ _ _ _ At) (N.le_add_l _ _))).
Qed.
End Facts.
End Qdup.
Module Qduq.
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
Import Qdlu Qdlv Qdum Qdls.
 
Local Opaque YsM sharp_rows YgN paid_quote YaW YvY full_rate Y0G changed squote cquote Yit.
Definition scan_step:N:=Eval vm_compute in YI Y6B+scan_limit.
Definition row_flat:N:=Eval vm_compute in row_cost scan_limit 0.
Lemma YlvM c:row_cost scan_limit c<=row_flat+scan_step*c.
Proof.
assert(E:row_cost scan_limit 0=row_flat)by(vm_compute;reflexivity).
rewrite<-E;unfold row_cost,Ykrg.
change(YI Y6B+scan_limit)with scan_step.
rewrite N.mul_0_r;generalize(scan_step*c);intro;lia.
Qed.
Definition pair_flat:N:=Eval vm_compute in tail_once(economical_price+row_flat)0 0.
Definition YlvN:N:=Eval vm_compute in(YI outer_loop+scan_limit+row_flat)/128+1.
Definition YlvO:N:=Eval vm_compute in YlvN+scan_step/144+1+scan_step*251658240/73728+1.
Lemma YlvP m c d:128*m+144*c<=d ->128*m+144*c<=251658240 ->73728*(m*c)<=251658240*d.
Proof.
intros A B.
assert(Sq:forall x y,4*(x*y)<=(x+y)*(x+y)).
{ intros x y;destruct(N.le_ge_cases x y)as[L|L];[replace y with(x+(y-x))by lia;generalize(y-x)|replace x with(y+(x-y))by lia;generalize(x-y)];intro e;ring_simplify;nia. }
pose proof(Sq(128*m)(144*c))as P.
pose proof(N.mul_le_mono _ _ _ _ B A)as Q.
replace(4*(128*m*(144*c)))with(73728*(m*c))in P by ring.
exact(N.le_trans _ _ _ P Q).
Qed.
Lemma YlvQ m c d:128*m+144*c<=d ->128*m+144*c<=251658240 ->tail_once(economical_price+row_cost scan_limit c)(scan_limit+row_cost scan_limit c)m<=pair_flat+YlvO*d.
Proof.
intros A B;pose proof(YlvP m c d A B)as P;pose proof(YlvM c)as R.
assert(F:forall Z,tail_once(economical_price+row_flat+Z)0 0<=pair_flat+Z).
{ intro Z;change pair_flat with(tail_once(economical_price+row_flat)0 0);unfold tail_once;lia. }
assert(U1:YI outer_loop+scan_limit+row_flat<=YlvN*128)by(vm_compute;discriminate).
assert(U2:scan_step<=(scan_step/144+1)*144)by(vm_compute;discriminate).
assert(U3:scan_step*251658240<=(scan_step*251658240/73728+1)*73728)by(vm_compute;discriminate).
assert(E:YlvO=YlvN+(scan_step/144+1)+(scan_step*251658240/73728+1))by(vm_compute;reflexivity).
pose proof(F(scan_step*c))as G;rewrite E.
eapply N.le_trans with(tail_once(economical_price+row_flat+scan_step*c)0 0+(YI outer_loop+scan_limit+row_flat+scan_step*c)*m).
{ unfold tail_once;rewrite !N.mul_0_r,!N.add_0_r.
pose proof(N.mul_le_mono_r(YI outer_loop+(scan_limit+row_cost scan_limit c))(YI outer_loop+scan_limit+row_flat+scan_step*c)m ltac:(lia)).
lia. }
revert G U1 U2 U3 P;clear -A.
generalize(scan_step/144+1) (scan_step*251658240/73728+1);intros q3 q2.
generalize(tail_once(economical_price+row_flat+scan_step*c)0 0) (YI outer_loop+scan_limit+row_flat)YlvN pair_flat.
intros X K q1 b0;generalize scan_step;intros e G U1 U2 U3 P.
pose proof(N.mul_le_mono_r _ _ m U1)as V1.
pose proof(N.mul_le_mono_r _ _ c U2)as V2.
assert(V3:e*c*m<=q2*d).
{ apply(N.mul_le_mono_pos_l _ _ 73728 ltac:(lia)).
pose proof(N.mul_le_mono_l _ _ e P)as W1;pose proof(N.mul_le_mono_r _ _ d U3)as W2.
replace(73728*(e*c*m))with(e*(73728*(m*c)))by ring.
replace(73728*(q2*d))with(q2*73728*d)by ring.
eapply N.le_trans;[exact W1|];replace(e*(251658240*d))with(e*251658240*d)by ring;exact W2. }
assert(V4:q1*(128*m)+q3*(144*c)<=(q1+q3)*d).
{ rewrite N.mul_add_distr_r;apply N.add_le_mono;apply N.mul_le_mono_l;lia. }
replace(q1*128*m)with(q1*(128*m))in V1 by ring;replace(q3*144*c)with(q3*(144*c))in V2 by ring.
rewrite(N.mul_add_distr_r K(e*c)m),(N.mul_add_distr_r(q1+q3)q2 d);lia.
Qed.
Theorem YlvR {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->pair_at 0 sys z ->room sys<=room z+d ->Yb3 C YbJ z Yit economical_price ->normal_paid C YbJ z Yit scan_limit ->Yff C z YbJ(pair_flat+YlvO*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Few&Le&All)D Pay Back.
set(c:=N.min((251658240-128*w2n m)/144)((d-128*w2n m)/144)).
assert(Counts:forall st,reached YbJ z Ygm st ->exists ptr a,Ya st(strlit "inner")ptr/\Yan st ptr 24 a/\w2n a<=c).
{ intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Whole&Sum);exists ptr,a;split;[exact P|split;[exact Sd|]].
apply N.min_glb;apply N.div_le_lower_bound;lia. }
refine(YXt C z _ _ _(Ylf1 C z(economical_price+row_cost scan_limit c)(scan_limit+row_cost scan_limit c)tx out m M H(YlGv C economical_price YbJ z scan_limit c Pay Back Counts)(Ylf0 C economical_price YbJ z scan_limit c Pay Back Counts)Ts Slot Cell)_).
pose proof(N.Div0.mul_div_le(251658240-128*w2n m)144);pose proof(N.Div0.mul_div_le(d-128*w2n m)144).
apply YlvQ;unfold c;lia.
Qed.
End Qduq.
Module Qdur.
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
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Import Qac Qek Qel Qe4 QCf Qam Qaf QdM4 QdM5 QdM6 QdM7 Qduk QGg Qfg QdUf QdYY QdYf QdYg QdYr QdYq QU0 Qdtk Qdul QduL Qdlv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Local Opaque Ydk YbJ source_work.
Import Qdlh Qdlk Qdlw Qdls QdaA Qdum Qdup Qduq.
 
Definition low_builder:N:=Eval vm_compute in counted_price 0 pair_flat.
Definition low_both:N:=Eval vm_compute in YlvO+(YI account_loop+scan_fee)/128+1.
Lemma low_counted m d:128*m<=d ->counted_price m(pair_flat+YlvO*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YI account_loop+scan_fee<=(low_both-YlvO)*128)by(vm_compute;discriminate).
assert(V:YlvO<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 pair_flat);unfold counted_price.
revert U V;generalize(YI account_loop+scan_fee)low_both YlvO;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*128*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis NormalTx:Ylf2.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->forall d,(forall z,reached Yai sys YnQ z ->room sys<=room z+d) ->
(forall z,reached Yai sys YbJ z ->room sys<=room z+d) ->Yb3 account_rate Yai sys(Yi guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _(transaction_taken YcZ Yfy)
(Yav _ _(Yb5N YcZ Yfy)(Yav _ _ economical_rate NormalTx))))).
intros input ctxt s0 k(Facts&Accounts&Pair&Rate&Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yai sys YnQ s)in At;change(Yff account_rate s YnQ(low_builder+low_both*d)).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Yksm sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yl b))in Took;rewrite<-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yan(Yl b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yan(Yl b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YXt account_rate s YnQ _ _(Qdlw.builder_counted s(pair_flat+YlvO*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(YlvR account_rate sys z d);[exact Mz|exact Hz|exact(Pair sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YKr QdaA.witness_rate account_rate x _ _ _ _ Mx Hx _);[vm_compute;first[discriminate|reflexivity]|exact scan_floor|].
exact(Ylh _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(Ylev _ _ _ _ 8000000000000 1250000000000 account_rate scan_floor ltac:(vm_compute;discriminate) (Normal sys z Root Z)x r y w Rx Mx Hx E Nm W).
Qed.
 
Theorem low_heap_at rate:account_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->forall d,(forall z,reached Yai sys YnQ z ->room sys<=room z+d) ->
(forall z,reached Yai sys YbJ z ->room sys<=room z+d) ->Yb3 rate Yai sys(Yi guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(YbT _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YKr account_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End Qdur.
Module Qdus.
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
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yh root_lookup.
Import QeO QFS.
Section Bind.
Context {F:Type} (C:N).
Lemma YlvS root(start:state 64 F)key sh f args q a b d:
(forall s body ls rt v z,reached root start(DecCall key sh f args q)s ->mapped s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s) ->
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->Yb2 root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->Yb3 C root start q b ->Yb3 C root start(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Grow P Ok Q s Re M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YgT _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb2 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yh f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
pose proof(Grow _ _ _ _ _ _ Re M En Bd)as G.
pose proof(N.mul_le_mono_l _ _ C G)as Space;rewrite N.mul_add_distr_l in Space.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Bind.
End Qdus.
Module Qdut.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Qhm QaN QcG Qdx Qc4 Qmd QdKL.
Definition warm_site(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")
|_=>false end.
Definition warm_tail:=Eval vm_compute in match prefix_target warm_site[] (Ydg false)with Some p=>p|_=>panLang.Skip end.
Definition warm_rest:=match warm_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma YlvT {F} mark p target:prefix_target mark[]p=Some target ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\evaluate(target,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
induction p;intros Q root start st t ret Reach E;cbn[prefix_target]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;exists st,t;auto];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(YMo(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
+exact(IHp2 Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:QJ.entry_call st m0 l b ls rt)by(exists vs;auto).
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))Tail).
Qed.
End Qdut.
Module Qduu.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Qhm QaN QcG Qdx Qc4 Qmd QdKL Qdut Qix Qfl.
Definition hot(p:prog 64):=match p with|DecCall k _ f _ _=>(bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new")
|_=>false end.
Lemma hot_tables:forallb(YaG hot Yl4)(functions guestAst)=true/\
forallb(YaG hot Yjn)(functions guestAst)=true/\
excludes_site hot Yjn Yf3=true/\
forallb(YaG hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start 0.
Hypothesis P:YC QG.entry_call start 0.
Lemma next_hot p(s t:state 64 F)h ret q:YjY[]p=true ->Yhm p=true ->excludes_site Yl1 Ymb p=true ->prefix_target hot[]p=Some q ->hot q=true ->reached QG.entry_call start p s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached QG.entry_call start q u/\ heap_at u ptr/\ w2n h<=w2n ptr/\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H&Al&Low&High)E.
destruct(YlvT _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u&last&Visit&Run&G).
assert(C:code s=Yh)by exact(YP _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaJ low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdO p s low 0).
{ apply(YbdR p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdK p s lower(Yky low)C(Y0d p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1&A2&A3&A4).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
pose proof(YbdK p s 0(Yky low)C(Y0d p s low C NoInit 0 Saved)hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaJ low(globals u))in Floor.
destruct Floor as(ptr&Ptr&Bound&Top).
assert(Ar:Y8 u).
{ refine(YkO hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp&fp&sp& (Hh&_&_) & (_&_&_&_&_&Ah&_&_)).
change(Yo u ptr)in Ptr.
assert(hp=ptr)by(unfold Yo in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.
End Qduu.
Module Qduv.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Qhm QaN QcG Qdx Qc4 Qmd QdKL.
Definition binding k n half q:=DecCall k One(strlit "htab_new")(YGU n half)q.
Lemma YlvU {F} root(start s t:state 64 F)k n stride half q ret h:YbnL n stride half=true ->mapped s ->heap_at s h ->reached root start(binding k n half q)s ->evaluate(binding k n half q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+Yau stride half<=w2n ptr/\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ok Ms H At E;unfold binding in*.
destruct(Yyx _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
cbn[YGU extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkgY in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkgX en z h _ _ _ val Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
do 3 eexists;split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
End Qduv.
Module Qduw.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Qhm QaN QcG Qdx Qc4 Qmd QdKL Qdut Qix Qfl Qduu Qduv Qfg QeO.
Definition YlvV {F} root(start:state 64 F):=forall p s,hot p=true ->reached root start p s ->Y8 s.
Lemma YlvW {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->YlvV QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct hot_tables as(A1&A2&A3&A4).
refine(YkO hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma YlvX {F} root(start:state 64 F)k sh n stride half q:YlvV root start ->hot(DecCall k sh(strlit "htab_new")(YGU n half)q)=true ->YbnL n stride half=true ->forall s body ls rt v z,reached root start(DecCall k sh(strlit "htab_new")(YGU n half)q)s ->mapped s ->QJ.entry_call s(strlit "htab_new")(YGU n half)body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+Yau stride half<=room s.
Proof.
intros Sites Target Ok s body ls rt v z R Ms(vs&A&L&_)New.
destruct(Sites _ _ Target R)as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
cbn[YGU extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkgY in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkgX en z h _ _ _ v Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
rewrite(YAd z h1(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(YAd s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia.
Qed.
End Qduw.
Module Qdux.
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
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw Qam QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QbW QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX QaT Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QdLC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa Qqx QdIo QdJT QdJU QdJS QdKO QdKn Q4P QtT QaO QeO QkE QdKN QdKo QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QbM QTz QdLD QY5 QdOw QdPu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QdPv QdUb.
Import QdUc QdUj QdUi QFS QdUk Qdus Qduw Qduu QdKL QbQ.
Definition YW9(args:list(exp 64)) (n h:N):bool:=match args with|panLang.Const x::panLang.Const y::nil=>N.eqb(w2n x)n&&N.eqb(w2n y) (2*h)
|_=>false end.
Lemma YlvY args n h:YW9 args n h=true ->args=YGU n h.
Proof.
destruct args as[|a l];[discriminate|];destruct a;try discriminate.
destruct l as[|b l];[discriminate|];destruct b;try discriminate.
destruct l;[|discriminate].
cbn[YW9];rewrite Bool.andb_true_iff,!N.eqb_eq;intros[A B].
unfold YGU;rewrite<-A,<-B,!n2w_w2n;reflexivity.
Qed.
Definition YlvZ k sh f args(q:prog 64):option N:=if hot(DecCall k sh f args q)then
if YW9 args 20 32 then Some 4248 else
if YW9 args 52 8 then Some 1720 else None
else None.
Lemma Ylva {F} C root(start:state 64 F)k sh f args q a b d:YlvV root start ->YlvZ k sh f args q=Some d ->
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->Yb2 root start body a) ->floor_ok(DecCall k sh f args panLang.Skip)=true ->Yb3 C root start q b ->Yb3 C root start(DecCall k sh f args q) (YI(DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G;apply YlvS;unfold YlvZ in G.
destruct(hot _)eqn:H;[|discriminate].
assert(Fn:f=strlit "htab_new")by(unfold hot in H;apply Bool.andb_true_iff in H;destruct H as[_ H];apply bool_decide_spec in H;exact H).
subst f.
destruct(YW9 _ _ _)eqn:A in G.
- injection G as<-;apply YlvY in A;subst args.
exact(YlvX _ _ k sh 20 24 32 q S H ltac:(vm_compute;reflexivity)).
- destruct(YW9 _ _ _)eqn:D in G;[|discriminate].
injection G as<-;apply YlvY in D;subst args.
exact(YlvX _ _ k sh 52 56 8 q S H ltac:(vm_compute;reflexivity)).
Qed.
End Qdux.
Module Qduy.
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
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw Qam QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QbW QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX QaT Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QdLC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa Qqx QdIo QdJT QdJU QdJS QdKO QdKn Q4P QtT QaO QeO QkE QdKN QdKo QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QbM QTz QdLD QY5 QdOw QdPu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QdPv QdUb.
Import QdUc QdUj QdUi QFS QdUk Qdux Qduw.
Section Surcharge.
Variable C:N.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=match p with|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a)
(if has_loop pivot a then plain b else surcharge b))
|Dec _ _ _ b=>plus(Some(YI p))(surcharge b)
|DecCall key sh f args b=>match YlvZ key sh f args b with|Some d=>plus(Some(YI p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b)))
|None=>plus(Some(YI p))(plus(match YkgU prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))end|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YI p+flat)else None|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:YlvV root start.
Hypothesis YP0:forall p n,plain p=Some n ->Yb3 C root start p n.
Hypothesis YL7:YiD root start prices.
Hypothesis rate_ok:Yea C root start rate.
Hypothesis body_ok:Yb3 C root start(Yi guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Yb3 C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply YhD in Q as(x&y& [= <-] &Q& ->).
eapply Y1W;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
destruct(has_loop pivot p1).
+eapply Y1W;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(YP0 _ _ Qb))|lia].
+eapply Y1W;[exact(paid_seq C _ _ _ _ _ _(YP0 _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as<-;apply bool_decide_spec in D;subst.
eapply Y1W;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+intros ps body rt H;rewrite incorporated_lookup in H;injection H as<- <- <-;exact body_ok.
+vm_compute;reflexivity.
+intros;discriminate.
- lazymatch type of Q with context[YlvZ ?key ?sh ?f ?args ?tail]=>destruct(YlvZ key sh f args tail)as[d|]eqn:Size end.
{ apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb]end.
injection Qb as<-;unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
eapply Y1W;[refine(Ylva C root start _ _ _ _ _ a(c+extra)d Sites Size _ Fl(IH _ _ Qc))|lia].
intros ps body rt D;exact(YL7 _ _ _ _ _ D Qa). }
apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
rewrite<-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkgT C _ _ _ _ _ _ _ _ _(Y03 C prices rate root start YL7 rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QFS.YkiY C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(YL7 _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End Qduy.
Module Qduz.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yh root_lookup.
Import QeO QdKL.
Local Opaque evaluate Yh.
Lemma fresh_room {F}(s mid:state 64 F):mapped s ->Y8 s ->evaluate(Qc2.fresh_tx_call,s)=(None,mid) ->room mid+row_bytes<=room s.
Proof.
intros M(h&fp&sp&Ptr&O)New.
destruct(Yc5 s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),Ykgg in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ykgh en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkgW fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
rewrite(YAd mid h1(proj1 Hm) (proj2(proj2(proj2 Hm)))).
rewrite(YAd s h(proj1 Ptr)ltac:(pose proof(proj2(proj2(proj2 Hm)));lia)).
pose proof(proj2(proj2(proj2 Hm)));lia.
Qed.
Lemma Ylvb {F} C root(start:state 64 F)p q a b flat:Yb3 C root start p a ->Yb3 0 root start p flat ->Yb3 C root start q b ->forall s,reached root start(Seq p q)s ->mapped s ->has_heap s ->
(forall mid,evaluate(p,s)=(None,mid)->room mid+row_bytes<=room s) ->Yff C s(Seq p q) (1+N.max a(flat+b-C*row_bytes)).
Proof.
intros P Flat Q s Re M H Grow r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y].
- destruct(YaL YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
pose proof(proj1(Flat s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H None u j L ltac:(discriminate)J))as Cost.
pose proof(N.mul_le_mono_l _ _ C(Grow u eq_refl))as Space;rewrite N.mul_add_distr_l in Space.
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y2].
Qed.
End Qduz.
Module Qdv0.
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
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw Qam QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QbW QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX QaT Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QdLC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa Qqx QdIo QdJT QdJU QdJS QdKO Qdtc Q4P QtT QaO QeO QkE QdKN QdKo QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QbM QTz QdLD QY5 QdOw QdPu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QdPv QdUa.
Import QdUc QdUh QdUg QFS QdUk QdUl Qfg QdM7 QU0 Qqk.
Import QdUm Qdtd QdUx QyV QdlY QdV0 QVp Qdpl Q1D QdV3 QdV4 QAN QBC QJN QdV5 Qdl8 Qdte QdZ0 QdZ2.
Import Qdb6 Qdtf Qdtj QdYq Qdtk.
Theorem tx_frame_seed:Yjx YGd YEY ->YLF ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall sys,reached QG.entry_call start Yai sys ->Yb3 Ywx Yai sys(Yi guestFn_run_frames)joint_frames_total) /\
Yb3 Ywx QG.entry_call start(Yi guestFn_set_delegation)QdZW.capped_flat).
Proof.
intros A C;refine(YbT _ _ _(Yav _ _(joint_frames_hold QdcT.YlQE A C)(QdZW.capped_delegation(YklS(Ykkq(Yi guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R&D);split.
- intros sys Root;exact(R sys Root).
- intros y At My Hy;refine(YKr QdZ2.auth_byte Ywx y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.
Import Qdtl Qdu5 Qdu7 Qdu8 QdlZ QdUM Qdla QduX QduD QduG.
 
Definition way_price loops c l p:=exit_price(YMN loops c)c(Ycn l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yh f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YMN Ycn.
Theorem way_table_ok loops c names:YiD root start c ->Ykie root start loops ->forall l m,Yea C root start(Ycn l) ->way_table loops c l names=Some m ->Yea C root start(Ycn m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YHG C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlN5 _ c(Ycn l)C root start(YWN root start loops c E L)E R p n W).
Qed.
End Table.
Definition sign_tx:list(mlstring*N):=((strlit "state_restore",QdVy.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",YkmO)::YluM).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",QdZW.capped_flat)]).
Import QcH QduJ QduY.
Definition tail_tx:=(strlit "state_restore",QVd.YMj)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yjh tail_tx) []Yjr with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yjh tail_tx) []Yjr=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Import Qdua Qdui QdWZ QdW8 Qdj Qb4 Qe9.
Definition early_rows:=Eval vm_compute in match way_table[] (Yjh sign_tx)pre_seed[strlit "depth0_prepare"]with Some l=>l|None=>[]end.
Lemma early_checked:way_table[] (Yjh sign_tx)pre_seed[strlit "depth0_prepare"]=Some early_rows.
Proof. vm_cast_no_check(eq_refl(Some early_rows)). Qed.
Definition prep_fee:=Eval vm_compute in match prep_quote sign_tx early_rows with Some n=>n|None=>0 end.
Lemma prep_checked:prep_quote sign_tx early_rows=Some prep_fee.
Proof. vm_cast_no_check(eq_refl(Some prep_fee)). Qed.
Definition launch_fee:=Eval vm_compute in match YlvA sign_tx early_rows with Some n=>n|None=>0 end.
Lemma launch_checked:YlvA sign_tx early_rows=Some launch_fee.
Proof. vm_cast_no_check(eq_refl(Some launch_fee)). Qed.
Definition message_fee:=Eval vm_compute in match YlvB prep_fee launch_fee sign_tx early_rows with Some n=>n|None=>0 end.
Lemma message_checked:YlvB prep_fee launch_fee sign_tx early_rows=Some message_fee.
Proof. vm_cast_no_check(eq_refl(Some message_fee)). Qed.
Definition depth_rows:list(mlstring*N):=(strlit "process_message",message_fee)::early_rows.
Print prep_fee. Print launch_fee. Print message_fee.
Lemma tail_position:Qduj.stop_at 6%nat creation_body=Yjr.
Proof. reflexivity. Qed.
Definition creation_quote:=Qduj.prefix_quote 10%nat tail_fee(YMN[] (Yjh sign_tx)) (Yjh sign_tx) (Ycn depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yjh sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yjh sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import QduI QduJ.
Definition live_mark(p:prog 64):=if warm_mark p then true else if YkYX p then true else YkYq p.
Definition live_fee(p:prog 64):=if warm_mark p then Qdu5.warm_price
else if YkYX p then Qdu5.slots_price
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YMN tx_loops(Yjh sign_tx)) (Yjh sign_tx) (Ycn pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yjh sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YVc(row_price[] (Yjh sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI YbfJ+(merge_base+0)+exit_fee).
Import QduL QduN QduO Qdur.
Definition small_entry:=Eval vm_compute in 1+(YI YbB+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_byte.
Import Qduy Qduw.
Definition small_quote:=Qduy.surcharge Ywx small_entry pre_plain(Yjh sign_tx) (Ycn pre_rows).
Import Qduz QdKL QdJV Qau.
Definition first_op:=Qc2.fresh_tx_call.
Definition later_op:=Ydg false.
Definition first_quote:=row_price[] (Yjh sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YVc first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YVc(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 10821445062771-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Print first_cost. Print later_cost. Print credit_rate. Print both_bytes.
Eval vm_compute in((first_cost+later_cost+21999)/22000).
Eval vm_compute in(N.leb Ywx credit_rate).
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Qduy.surcharge Yjh Yq7 message_rows row_table way_table exit_price row_price row_quote YMN YeY tx_loops copy_price warm_price slots_price YknF YknG del_paid_price deep_quote.
Theorem both_local:YlvV QG.entry_call start ->(forall x,reached QG.entry_call start Yai x ->Y8 x) ->List.Forall(YbU QG.entry_call start)Yq7 ->Yb3 Ywx QG.entry_call start(Yi guestFn_set_delegation)QdZW.capped_flat ->row_counts start ->Ykie QG.entry_call start tx_loops ->Yb2 QG.entry_call start(Yi guestFn_encode_receipt)receipt_price ->Yb2 QG.entry_call start(Yi guestFn_state_restore)QdVy.capped_restore_price ->
(forall u,reached QG.entry_call start Yjr u ->Yb2 Yjr u(Yi guestFn_state_restore)QVd.YMj) ->
(forall sys s,reached QG.entry_call start Yai sys ->reached Yai sys merge_program s ->QcT.YbM s merge_program YkmO) ->
(forall sys,reached QG.entry_call start Yai sys ->Yb3 Ywx Yai sys(Yi guestFn_run_frames)joint_frames_total) ->Yb3 Ywx QG.entry_call start YkYt del_paid_price ->forall x,reached QG.entry_call start Yai x ->mapped x ->has_heap x ->cheap_destroys Yai x ->
(forall p,reached Yai x QaK.preparation p ->Yb2 QaK.preparation p(Yi guestFn_state_restore)QVd.YMj) ->
(forall s en,reached Yai x Yce s ->reached Yce s(Yi guestFn_frame_start)en ->Yl en=Yl s ->QdWZ.pairs_ok(Yi guestFn_frame_start)en) ->forall d,Yb3 Ywx Yai x YcSq(low_builder+low_both*d) ->Yb2 Yai x merge_program(merge_base+merge_byte*d) ->Yff credit_rate x Yai(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx Destroy PrepUndo Pairs d Builder Cheap.
assert(Gl:List.Forall(YbU Yai x)sign_tx).
{ apply List.Forall_cons;[refine(QdLD.put_given _ _ _ _ _ _(YknS _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ YknO(YknS _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YknP _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(Ylu8 _ _ _ M Rx);apply Ylet;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YknT _ _ _ _ Rx a). }
pose proof(YIb Yai x sign_tx Gl)as E.
assert(Seed:Yea Ywx Yai x(Ycn pre_seed))by exact(YknY _ _ _ _ _ _ _ YkzH(Frames x Rx) (YknY _ _ _[]_ _ _ Yfvx(Ylh _ _ _ _ _ _ _ Rx Rows) (YknZ _ _ _))).
pose proof(way_table_ok Ywx Yai x[] (Yjh sign_tx)_ E(List.Forall_nil _)pre_seed early_rows Seed early_checked)as Early.
assert(Depth:Yea Ywx Yai x(Ycn depth_rows)).
{ refine(YHG Ywx Yai x early_rows(strlit "process_message")message_fee Early _).
intros ps p rt Q;assert(Fn:FLOOKUP Yh(strlit "process_message")=Some([(strlit "msg",One)],(Yi guestFn_process_message,One)))by(vm_compute;reflexivity).
rewrite Fn in Q;injection Q as<- <- <-.
refine(YlvH Ywx sign_tx early_rows prep_fee launch_fee message_fee Yai x(YP _ _(proj1 M)_ _ Rx)_ Gl Early PrepUndo Pairs prep_checked launch_checked message_checked).
intros mk u q Rq;destruct(mk q)eqn:Mk;[left|right;reflexivity].
exact(Yc4 _ _ _ _ _(proj1 M) (Yn _ _ _ _ _ _ Rx Rq)Mk). }
assert(Tail:Yb3 Ywx Yai x Yjr tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(YbU Yjr u)tail_tx).
{ apply List.Forall_cons.
- refine(QdLD.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YknT _ _ _ _ Hit a). }
pose proof(YIb _ _ _ Special)as ET.
exact(YlN5 _ _ _ Ywx Yjr u(YWN _ _[]_ ET(List.Forall_nil _))ET(YknZ _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yea Ywx Yai x(Ycn create_rows)).
{ refine(YHG _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yh(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as<- <- <-.
refine(Qduj.prefix_ok 10%nat tail_fee _ _ _ Ywx Yai x(YWN _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok Ywx Yai x[] (Yjh sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Yb3 Ywx Yai x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct YknM as(_&R2&R3&_);destruct YknN as(_&_&_&S4&S5&_).
pose proof(YIb QG.entry_call start Yq7 G)as Orig.
assert(Empty:Ykie QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc4 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(QduR.YluS Ywx start Loops s Rs). }
destruct(YkYX p)eqn:Sl.
{ pose proof(Yc4 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(QduR.YluT Ywx start Loops s Rs). }
pose proof(Yc4 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl2D in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Yb3 Ywx Yai x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ycn pre_rows)400%nat Ywx Yai x(YWN Yai x tx_loops(Yjh sign_tx)E(YknW _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Yb3 Ywx Yai x(Yi guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Yb3 Ywx Yai x short_exit exit_fee).
{ exact(Ykif Ywx Yai x[] (Yjh sign_tx) []short_exit exit_fee E(List.Forall_nil _) (YknZ _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Yb3 Ywx Yai x YlAr(small_exit+merge_byte*d)).
{ eapply Y1W;[refine(paid_seq _ _ _ YbfJ short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge_base+merge_byte*d)0).
+intros ps body rt H;pose proof YknP as D;rewrite H in D;injection D as ->.
exact(Yyu Ywx Yai x merge_program(merge_base+merge_byte*d)ltac:(vm_compute;reflexivity)Cheap).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold small_exit,YbfJ;lia. }
eapply Y1W;[refine(paid_seq _ _ _ YbB YlAr _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+intros ps body rt H;pose proof YknQ as D;rewrite H in D;injection D as ->;exact Builder.
+vm_compute;reflexivity.
+intros;discriminate.
- change small_entry with(1+(YI YbB+(low_builder+0)+small_exit)).
unfold YbB,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Yb3 c Yai x first_op first_cost).
{ intro c;exact(Ykif c Yai x[] (Yjh sign_tx) []first_op first_cost E(List.Forall_nil _) (YknZ _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:YlvV Yai x).
{ intros pp uu h rr;exact(Hot pp uu h(Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(Qduy.surcharge_ok Ywx small_entry pre_plain(Yjh sign_tx) (Ycn pre_rows)Yai x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Yb3 credit_rate Yai x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YKr Ywx credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(Ylvb credit_rate Yai x first_op later_op first_cost(later_cost+both_bytes*d)first_cost(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.
Import QdV5.
Definition both_rate:=credit_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yjh Yq7)both_iteration_rows YdB with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YVc(row_price[] (Yjh Yq7)both_iteration_rows YdB)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(YbU QG.entry_call start)Yq7 ->Yb3 both_rate QG.entry_call start Yai small_flat ->Yb3 both_rate QG.entry_call start YdB both_iteration_flat.
Proof.
intros G P;refine(Ykif both_rate QG.entry_call start[] (Yjh Yq7)both_iteration_rows YdB both_iteration_flat(YIb _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(YknY _ _ _ _ _ _ _ YknR P(YknY _ _ _[]_(Yi guestFn_decode_transaction)_ _ _(YknZ _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YKr decode_rate both_rate _ _ _ _ _ Ms Hs(Qdpl.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.
Print both_iteration_flat.
Print both_iteration_flat.
End Qdv0.
Module Qdv1.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import Qhm QaN QcG Qdx Qc4 Qmd QdKL Qdut Qix Qfl Qduu Qduv.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]warm_rest with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start(Ydg false)s ->heap_at s h ->evaluate(Ydg false,s)=(Some(panSem.Return ret),t) ->exists ptr,Yo t ptr/\ w2n h+5968<=w2n ptr<=w2n Yz.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Ydg false)s t h ret warm_tail
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl At H E)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YlvU _ _ a ta(strlit "aa")20 24 32 warm_rest ret ha
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P warm_rest b tb hb ret key_tail
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YlvU _ _ c tc(strlit "ak")52 56 8 key_rest ret hc
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(Yhw key_rest d td(w2n hd)ret(YP _ _(proj1 M)_ _ Rd)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yo;rewrite Ga,Gb,Gc,Gd;exact Ptr|].
change(Yau 24 32)with 4248 in Lb;change(Yau 56 8)with 1720 in Ld;lia.
Qed.
End Qdv1.
Module Qdv2.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QdKL Qdv1.
Definition row_bytes:=27968.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yai s ->mapped s ->YaK s h fp sp ->Ybz h fp sp ->evaluate(Yai,s)=(Some(panSem.Return ret),t) ->exists h',Yo t h' /\w2n h+row_bytes<=w2n h'<=w2n Yz.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc2.fresh_tx_call(Ydg false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD Qc2.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Yc5 s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),Ykgg in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ykgh en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkgW fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2&H2&G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold row_bytes;lia].
Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YdB st ->evaluate(YdB,st)=(None,u) ->sourceBase<=YQW st/\YQW st+row_bytes<=YQW u<=w2n Yz.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ykgf start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp& (Ph&_) & (Low&High&_)).
change(Yo st h)in Ph.
destruct(YaL YI YdB st)as(k&W).
destruct(Yahd st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yy snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
destruct(Yhw(Yi guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1&H1&Grow1).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YkZ2 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ykgi _ _ Ph),(Ykgi _ _ Hu);split;[exact Low|lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yz-N.max sourceBase(YQW s))/row_bytes.
Definition heap_rows:=8998.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YQW s ->YQW s+row_bytes<=YQW u<=w2n Yz ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YQW u)1 27968)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End Qdv2.
Module Qdv3.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4 Qa1 QcS QdKL QdKM Qfg QeO QaS QqO Qau.
Open Scope N_scope.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QkE Qad Qdv2.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Yb3 C QG.entry_call start YdB b ->Yb2 QG.entry_call start Yek(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start YdB u ->has_heap u).
{ intros u Ru;destruct(Ykgf start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yam tx_guard s)eqn:En.
2:{ change Yek with(While tx_guard YdB)in Work;rewrite Ya7 in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Entry:has_heap s/\ room s<=251658241).
{ unfold Yam in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start YdB(dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(Ykgf start(dec_clock s)0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
rewrite(YAd s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n Yz)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard YdB(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdB(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEu YdB eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard YdB))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:YF9 C YdB b ->phase_ok Transactions(arena_price C b).
Proof.
intros Price;refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
exact(arena_priced_loop(set_clock k s0)C b M B U P Row).
Qed.
End Qdv3.
Module Qdv4.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4 Qa1 QcS QdKL QdKM Qfg QeO QaS QqO Qau.
Open Scope N_scope.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QkE Qad Qdv2 Qb2 QaB.
Theorem Ylvc {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YaV u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y8 u).
{ eapply(YkO(YkG "process_unchecked_system_transaction")start u YaV 0);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|lia]. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
rewrite(YAd u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yz)with 2952790016;lia.
Qed.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Yb3 C QG.entry_call start YdB b ->Yb3 C QG.entry_call start Yek(4+heap_loop_price b).
Proof.
intros Ms Base U P Price s At M Hs r t k E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard YdB(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdB(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEu YdB eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard YdB))with 4 in X.
pose proof(heap_rank_cap s);idtac.
split;[unfold heap_loop_price;nia|exact Heap].
Qed.
End Qdv4.
Module Qdv5.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU QsU QMh QQ Qae Qad QgA Qbb Qpm QZ Qay Qf7 Qaw QaC QOg QaP.
Import alignment.
Import list.
Import QagW QaBg.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QcX QbJ QPt QLv.
Import QZH.
Import QQi QagW QaBg QaB Qd7o QdPT QaBL QdEQ Qjn Qak QaG QaL Qde Qaw QaC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition good_rows {F}(Good:word 64->Prop)(s:state 64 F)(d:word 64)(n:N):=forall i,i<n ->exists w,Yj s d(8*i)=Word w/\Good w.
Definition list_state {F}(Good:word 64->Prop)(s:state 64 F)(l:word 64):=exists hp d n c,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\Yfg s l d n c/\0<c/\n<=c/\
w2n l+24<=w2n d/\w2n d+8*c<=w2n hp/\((n=0 \/aligned 3 d) /\w2n l+8*c<=w2n d+128/\ (exists exponent:N,c=2^exponent)) /\good_rows Good s d n.
Lemma slot_base_aligned(base:word 64)n:w2n base+n*8<dimword 64 ->aligned 3(base+n2w n*n2w 8)%w ->aligned 3 base.
Proof.
intros Fit A;apply aligned_w2n in A;apply aligned_w2n.
rewrite word_mul_n2w,Yq in A by exact Fit.
change(2^3)with 8 in*;rewrite N.Div0.mod_add in A;exact A.
Qed.
Theorem pushed_list_state {F}(s z t:state 64 F)(Good:word 64->Prop)l key e rv value:mapped s ->list_state Good s l ->evaluate(Yi guestFn_lst_push,YLX s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->Good value ->evaluate(Store(Var Local key)e,writer)=(None,t) ->list_state Good t l.
Proof.
intros M(hp&data&n&cap&Heap&AlH&Limit&Words&Pos&Size&Header&End& (AlD&Space&Pow) &Rows)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
destruct(YeB3(YLX s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
assert(Old:forall i,i<n ->Yj z(if n<?cap then data else hp)(8*i)=Yj s data(8*i)).
{ intros i I;destruct(n<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w n:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcMo(YLX s l)z l data(n2w n) (n2w cap) (n2w 8)rv eq_refl eq_refl B Len K Lt Run)as(_&_&Keep).
unfold Yj;rewrite Keep;[reflexivity|].
intro Clash;apply(f_equal w2n)in Clash;pose proof(w2n_lt hp);rewrite !Yq in Clash by lia;lia.
- apply N.ltb_ge in Room;assert(Eq:cap=n)by lia;subst cap.
destruct AlD as[Z|AlD];[lia|].
rewrite(N.mul_comm 8 i).
refine(Yl0U(YLX s l)z l hp n rv M Heap Limit Fit eq_refl eq_refl Len K data B AlD AlH(or_introl End)_ _ Pos Run i I);pose proof(w2n_lt hp);lia. }
destruct(YdWL s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
intros writer Val Gv Write.
destruct(YbK writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(Dom&At&Keep).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
set(stop:=if n<?cap then hp else Yab hp(n2w(8*cap*2)))in*.
assert(AlSlot:aligned 3(base+n2w n*n2w 8)%w).
{ apply YbYY;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dz.
change(memaddrs writer)with(memaddrs z)in Dom;rewrite Dz in Dom.
change(memaddrs(YLX s l))with(memaddrs s)in Dom;rewrite(proj2 M)in Dom;exact Dom. }
assert(AlStop:aligned 3 stop)by(unfold stop;destruct(n<?cap);[exact AlH|exact(Ylx _ _)]).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n stop/\w2n stop<=w2n Yz).
{ unfold base,capacity,stop in*;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End' &Lim').
pose proof(w2n_lt stop).
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by lia;reflexivity).
exists stop,base,(n+1),capacity;split.
{ unfold Yo;rewrite(proj2(Ybl _ _ _ _ Write));exact Frontier. }
split;[exact AlStop|split;[exact Lim'|split]].
{ destruct New as(B' &N' &K');unfold Yfg,Yj in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia. }
split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[exact End'|split]]]].
{ split;[right;apply(slot_base_aligned base n);[lia|exact AlSlot]|].
split;[unfold base,capacity;destruct(n<?cap);lia|].
unfold capacity;destruct(n<?cap);[exact Pow|].
destruct Pow as(expo& ->);exists(N.succ expo);rewrite N.pow_succ_r' by lia;reflexivity. }
intros i I;destruct(N.eq_dec i n)as[->|Ne].
- exists value;split;[|exact Gv].
unfold Yj;rewrite<-At;f_equal;rewrite word_mul_n2w,N.mul_comm;reflexivity.
- destruct(Rows i ltac:(lia))as(w&Cell&G);exists w;split;[|exact G].
rewrite<-Cell,<-(Old i ltac:(lia));unfold Yj;apply Keep.
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia.
Qed.
Lemma loaded_cell {F}(s:state 64 F)e p w:eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some(ValWord w) ->memory s p=Word w.
Proof.
intros E R;cbn[eval]in R;rewrite E in R;cbn[ValWord mem_load mem_load_f is_wf_shape]in R.
destruct(classical_dec _)in R;[|discriminate R];injection R as R;destruct(memory s p);congruence.
Qed.
 
Section Loop.
Context {F:Type}(Good:word 64->Prop)(P:footprint)(s0:state 64 F)(bo l lp:word 64)(c0:N).
Let Kept_word:=fun a:word 64=>P a \/Qcpu.YpM a.
Hypothesis Source:forall i,i<c0 ->Kept_word(lp+n2w(i*8))%w/\exists w,Yj s0 lp(i*8)=Word w/\Good w.
Hypothesis Small:c0<4611686018427387904.
Hypothesis Cell:P(bo+n2w 40)%w.
Definition loop_inv(u:state 64 F):=mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yan u bo 40 l/\YB4 u l P/\(forall a,Kept_word a ->memory u a=memory s0 a) /\list_state Good u l/\
Ya u(strlit "lp")lp/\Ya u(strlit "nl")(n2w c0) /\exists j,j<=c0/\Ya u(strlit "i")(n2w j).
Lemma loop_row u t w:loop_inv u ->eval u(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))=Some(ValWord w) ->w<>n2w 0 ->evaluate(YvK,u)=(None,t) ->loop_inv t.
Proof.
intros(M&Bo&Slot&Live&Old&State&Lp&Nl&j&Jc&Ij)Test Nz Run.
assert(Lt:j<c0).
{ pose proof(Yk5F u _ _ _ _ _ Ij Nl Test Nz)as L.
rewrite small_less,!w2n_n2w,!N.mod_small in L by(rewrite ?w2n_n2w,?N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply N.ltb_lt in L;exact L. }
destruct(YfFI u t bo l P M Bo Slot Live Run)as(LiveT&Kept0).
assert(Kept:forall a,Kept_word a ->memory t a=memory u a).
{ intros a[A|A];[exact(Kept0 a A)|exact(Qcpu.Yj9f u t bo l P a M Bo Slot Live Run A)]. }
assert(Locals:forall k,QcA.keeps_local k YvK=true ->FLOOKUP(locals t)k=FLOOKUP(locals u)k)by(intros k K;exact(QcA.YeJ k(YvK,u)K _ _ Run(or_introl eq_refl))).
pose proof(YQ _ _ _ _ Run M)as Mt.
assert(BoT:FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yar _ _(proj1 block_output_name_checked) (_,u) (proj1 M) (eq_refl:keeps_key(strlit "bo")Yny YvK=true)_ _ Run);exact Bo. }
assert(SlotT:Yan t bo 40 l).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj;rewrite Kept by(left;exact Cell);exact(proj2 Slot)]. }
assert(LpT:Ya t(strlit "lp")lp)by(unfold Ya;rewrite Locals by(vm_compute;reflexivity);exact Lp).
assert(NlT:Ya t(strlit "nl")(n2w c0))by(unfold Ya;rewrite Locals by(vm_compute;reflexivity);exact Nl).
enough(list_state Good t l/\Ya t(strlit "i")(n2w(j+1)))as(StateT&It).
{ split;[exact Mt|split;[exact BoT|split;[exact SlotT|split;[exact LiveT|split;[intros a A;rewrite Kept by exact A;exact(Old a A)|split;[exact StateT|split;[exact LpT|split;[exact NlT|exists(j+1);split;[lia|exact It]]]]]]]]]. }
clear Locals LpT NlT SlotT BoT Mt LiveT Kept Kept0.
destruct Slot as(Dom&Ptr).
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&x&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call u(strlit "lst_push")(Y0h false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIk _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtR _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[r ->].
destruct(YdVj false u pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YLf u _ _ _(YdC u _ _ _ Bo)Dom Ptr)as Read.
change(eval u(Ya9(strlit "bo")(YQ8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
set(writer:=set_var(YIh false)rv(set_locals(locals u)z))in*.
assert(Lw:Ya writer(strlit "lp")lp)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lp).
assert(Iw:Ya writer(strlit "i")(n2w j))by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ij).
assert(Addr:eval writer(YdLI(strlit "lp"))=Some(ValWord(lp+n2w(j*8))%w)).
{ exact(YdLO writer _ _ _ Lw Iw). }
pose proof(loaded_cell writer _ _ r Addr Val)as Here.
destruct(Source j Lt)as(Pj&g&Cg&Gg).
assert(Gr:Good r).
{ enough(E:Word r=(Word g:word_lab 64))by(injection E as ->;exact Gg).
rewrite<-Here,<-Cg;change(memory writer)with(memory z);unfold Yj;rewrite<-(Old _ Pj).
destruct Live as(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcMq u l Kept_word).
{ apply(YdWK u l data hp n cap Kept_word M Heap Limit Fit Size B Len K).
- intros Spare a[A|A][E|E];[destruct(Sep a A)as(_&Head&Buffer)|destruct(Sep a A)as(_&Head&Buffer)|unfold Qcpu.YpM in A..];apply(f_equal w2n)in E.
+rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in E by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a[A|A][(off&In&E)|(Over&Up)].
+destruct(Sep a A)as(Low&Head&_).
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+destruct(Sep a A)as(Low&Head&_);lia.
+unfold Qcpu.YpM in A;destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+unfold Qcpu.YpM in A;lia. }
destruct(Protected z rv Call)as(slot&_&Other);exact(proj2(Other _ Pj)). }
pose proof(pushed_list_state u z mid Good l(YIh false)(Y6b false)rv r M State Call Val Gr Store)as After.
destruct(YcY _ _ _ _ Step)as(value&Inc& ->).
split;[exact After|].
assert(Im:Ya mid(strlit "i")(n2w j))by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Store));exact Iw).
pose proof(Ybe mid(strlit "i")_(n2w 1)Im)as V.
rewrite V in Inc;injection Inc as<-.
rewrite word_add_n2w;unfold Ya,YcQ;cbn[set_locals set_var locals res_var].
destruct(FLOOKUP(locals u)(YIh false));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM].
all:reflexivity.
Qed.
Theorem raw_loop_rows s t:loop_inv s ->evaluate(YsG,s)=(None,t) ->loop_inv t.
Proof.
intros I Run.
refine(proj1(Yk56 loop_inv _ YvK eq_refl _ _ _ s t I Run)).
- intros u A;exact A.
- reflexivity.
- intros u z w A;exact(loop_row u z w A).
Qed.
End Loop.
End Qdv5.
Module Qdv6.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qao Qsq QaP Qbj Qde Qqo QaH Qfl QfE Qco QbL.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Qdx QaG Qac QaL Qax QAt QYb QNI QPt QRb QL6 QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QCm QaN Qkg Qc4 QZH QLv QQS QsU Qf7 QaC Qa0 QcmX QcG Q0y QYt.
Import Qcpu Qcpt QcqS.
Import Q9T QcuL.
Import Qbg Q1A QcuM Qdv5.
Local Opaque evaluate guestAst Yh.
 
Definition rows_state {F}(Good:word 64->Prop)(s:state 64 F)(raw stb:word 64):=list_state Good s raw/\
forall d n c d2 n2 c2,Yfg s raw d n c ->Yfg s stb d2 n2 c2 ->8*c<=w2n Yz ->8*c2<=w2n Yz ->YV d(8*c)d2(8*c2).
Lemma cap_same(c c1:N):(n2w c:word 64)=n2w c1 ->8*c<=w2n Yz ->8*c1<=w2n Yz ->c=c1.
Proof.
intros E A B;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E;[exact E|..];change(w2n Yz)with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma words_same {F}(s:state 64 F)l d n c d1 n1 c1:Yfg s l d n c ->Yfg s l d1 n1 c1 ->8*c<=w2n Yz ->8*c1<=w2n Yz ->d=d1/\c=c1.
Proof.
intros(A&_&B)(A1&_&B1)Lc Lc1;rewrite A in A1;rewrite B in B1.
split;[congruence|exact(cap_same c c1 ltac:(congruence)Lc Lc1)].
Qed.
Lemma moved_weaken {F}(f g l d0:word 64)c0(s:state 64 F):w2n g<=w2n f ->YJ3 f l d0 c0 s ->YJ3 g l d0 c0 s.
Proof.
intros L(hp&d&n&c&H&Sp&W&A&B&C&E&G&P);exists hp,d,n,c.
split;[exact H|split;[lia|split;[exact W|split;[exact A|split;[exact B|split;[exact C|split;[exact E|split;[exact G|]]]]]]]].
destruct P as[P|P];[left;exact P|right;lia].
Qed.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(Yy3 bo rcs j).
Local Abbreviation Inv0:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhu:=(Q9T.Yhu bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log Yhu).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yhu caller).
Hypothesis Free:YKP O item bs arr tx msg Yhu.
Hypothesis Facts:Q9T.YjBZ O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Hypothesis Headers:YV raw 24 sd(8*sc).
Hypothesis Apart:YV rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:good_rows Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->Steady0(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\w2n raw+8*rc<=w2n rd+128/\ (exists exponent:N,rc=2^exponent).
Definition source_at(z:S):=exists hz lp c0,Yo z hz/\Ya z(strlit "lp")lp/\Ya z(strlit "nl")(n2w c0) /\Ya z(strlit "i")(n2w 0) /\
c0<=4294967296/\forall i,i<c0 ->let a:=(lp+n2w(i*8))%w in(w2n a+8<=w2n hz/\outside Yhu a \/YpM a) /\
exists w,Yj z lp(i*8)=Word w/\Good w.
 
Definition vectors_after(z w:S):=exists hz,Yo z hz/\
(YJ3 hz raw rd rc w/\YJ3 hz stb sd sc w) /\YjJ(YNp(w2n hz))w/\
(forall k,List.In k(strlit "bs"::strlit "ts"::YTW) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hz ->outside Yhu a ->memory w a=memory z a.
Theorem rows_exit_rows z t:source_at z ->Inv0 z ->reached Yb4 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->exists w u,rows_state Good w raw stb/\vectors_after z w/\reached Yb4 caller Yym w/\Carry w/\
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(Yym,w)=(None,u) /\
Yy t=Yy u/\memaddrs t=memaddrs u/\be t=be u/\
(forall q y,reached receipt_rows z q y ->YPj q=true ->reached Yym w q y) /\
forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Source Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(Yj8w O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached Yb4 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(Yj94 Yb4 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
assert(Oct:forall o,List.In o[0;8;16] ->o<=16)by(intros o Io;cbn in Io;clear -Io;intuition lia).
 
destruct(Yj8x[strlit "out"]store_leaf YqB(fun f _=>YjBT f)receipt_rows z(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybl _ _ _ _ Ev));exact E|rewrite(proj2(Ybl _ _ _ _ Ev));exact G])ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(YjBU u0 t0 f args b ls rt v(YP _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])receipt_rows stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path& (Out&Ptr) &Push&D1&D2&D3).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(YsG,z)=(None,?m),B:caller_path _ _ _ YAm ?m|- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YQ _ _ _ _ Loop Mz)as M1.
 
set(P1:=fun a=>w2n a+8<=w2n hp/\(outside Yhu a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp/\(outside Yhu a \/exists o,List.In o[0;8;16] /\a=(raw+n2w o)%w)).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);pose proof(Oct o Io);lia. }
assert(HeadRaw:forall o,List.In o[0;8;16] ->w2n(raw+n2w o)%w=w2n raw+o).
{ intros o Io;destruct Raw as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt rd);pose proof(Oct o Io);lia. }
assert(Below:forall b len,Yhu b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yc3 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhu raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhu rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhu stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhu sd(8*sc))by(right;right;right;split;reflexivity).
destruct(Q9T.YX8 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YV in Hdr,Data;pose proof(Oct o Io);lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8u O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(Q9T.YNc O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
destruct(YfFJ z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
assert(Start:forall l d count cap off,Yfg z l d count cap ->0<cap ->count<=cap ->w2n l+24<=w2n d ->Yhu d(8*cap) ->off=0 ->YJ3 hp l d cap z).
{ intros l d count cap off V Pos0 Size0 Hd0 Rd _;pose proof(Below _ _ Rd).
exists hp,d,count,cap;split;[exact H|split;[lia|split;[exact V|split;[exact Pos0|split;[exact Size0|split;[lia|split;[exact Hd0|split;[lia|left;auto]]]]]]]]. }
assert(Wz:forall l d count cap,Yfg caller l d count cap ->(forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w) ->Yfg z l d count cap).
{ intros l d count cap(V1&V2&V3)Hw;unfold Yfg,Yj in*;rewrite !Sz by(apply Hw;cbn;auto);auto. }
pose proof Raw as(_&_&VRaw&PosRaw&SizeRaw&HdRaw&WRaw).
pose proof Stb as(_&_&VStb&PosStb&SizeStb&HdStb&WStb).
pose proof(YjIM z u1 bo hp raw rd rc P1 Mz Bz Slot40 Slot1 Live1(Start raw rd rn rc 0(Wz _ _ _ _ VRaw WRaw)PosRaw SizeRaw HdRaw Rrd eq_refl)Loop)as MovedRaw1.
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(Yj8q YsG z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
 
destruct Source as(hs&lp&c0&Hs&Lp&Nl&Iz&C0&Src).
pose proof(Yc3 z hp hs H Hs)as Ehs;subst hs.
assert(Capped:w2n hp<=w2n Yz)by exact Lim.
assert(QState:list_state Good z raw).
{ exists hp,rd,rn,rc;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact(Wz _ _ _ _ VRaw WRaw)|split;[exact PosRaw|split;[exact SizeRaw|split;[exact HdRaw|split;[exact(Below _ _ Rrd)|split;[exact AlRd|]]]]]]]]].
intros i I;destruct(RowsC i I)as(w&Cw&Gw);exists w;split;[|exact Gw].
unfold Yj in*;rewrite(Sz _(RdIn i ltac:(lia)));exact Cw. }
assert(QInv:loop_inv Good P1 z bo raw lp c0 z).
{ split;[exact Mz|split;[exact Bz|split;[exact Slot1|split;[exact Live1|split;[reflexivity|split;[exact QState|split;[exact Lp|split;[exact Nl|exists 0;split;[lia|exact Iz]]]]]]]]]. }
assert(QSrc:forall i,i<c0 ->(P1(lp+n2w(i*8))%w \/YpM(lp+n2w(i*8))%w) /\exists w,Yj z lp(i*8)=Word w/\Good w).
{ intros i I;destruct(Src i I)as([(A&B)|A] &R);(split;[|exact R]);[left;split;[exact A|left;exact B]|right;exact A]. }
destruct(raw_loop_rows Good P1 z bo raw lp c0 QSrc ltac:(lia)Slot40 z u1 QInv Loop)as(_&_&_&_&_& (qh&qd&qn&qc&Qh&_&_&Qw&Qpos&Qsize&Qhd&Qend&Qal&Qrows) &_).
pose proof(Yc3 u1 hp1 qh H1 Qh)as Eqh;subst qh.
assert(QPlace:(qd=rd/\qc=rc) \/w2n hp<=w2n qd).
{ destruct MovedRaw1 as(h2&d2&n2&c2&Hh2& (_&Lh2) &Vq&_&_&_&_&Eq2&Pl).
destruct(words_same u1 raw qd qn qc d2 n2 c2 Qw Vq ltac:(lia)ltac:(lia))as(-> & ->);exact Pl. }
clear Src QSrc QInv QState.
destruct(YfFb u1 x stable_site hp1 M1 H1 Lim1(cut_path_reaches _ _ _ _ _(Yhrm YqB stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YAm u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qao.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(Yj8o YAm u1(w2n hp)(proj1 M1)NoInit YqB rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
 
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(Q9T.YX8 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia.
- pose proof(HeadRaw o Io)as E;unfold YV in Hdr,Headers;pose proof(Oct o Io);lia. }
pose proof(Yc3 z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yan x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yj in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8u O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(Q9T.YNc O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
 
set(P3:=fun a=>P2 a \/(w2n qd<=w2n a/\w2n a+8<=w2n qd+8*qc)).
assert(Growx1:w2n hp1<=w2n hx).
{ pose proof(Yj8o YAm u1(w2n hp1)(proj1 M1)NoInit YqB rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as(h3&Hh3& (G3&_) &_).
pose proof(Yc3 x hx h3 Hx Hh3)as Eh3;(rewrite Eh3 in G3||rewrite<-Eh3 in G3);exact G3. }
assert(Edz:dz=sd/\cz=sc).
{ pose proof(Below _ _ Rsd);exact(words_same z stb dz nz cz sd sn sc Vz(Wz _ _ _ _ VStb WStb)ltac:(lia)ltac:(lia)). }
destruct Edz as(-> & ->).
assert(Live2:YB4 x stb P3).
{ exists hx,sd,nz,sc;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
unfold Yfg,Yj in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a[I|(I1&I2)];[destruct(Sep a I);split;[lia|assumption]|].
pose proof(Below _ _ Rstb);pose proof(Below _ _ Rsd);split;[lia|].
destruct QPlace as[(-> & ->)|Far];[|lia].
unfold YV in Hdr,Data,Apart;lia. }
assert(StbX:YJ3 hx stb sd sc x).
{ exists hx,sd,sn,sc;split;[exact Hx|split;[lia|split;[|split;[exact PosStb|split;[exact SizeStb|split;[lia|split;[exact HdStb|split;[pose proof(Below _ _ Rsd);lia|left;auto]]]]]]]].
assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
pose proof(Wz _ _ _ _ VStb WStb)as Vq;unfold Yfg,Yj in*;rewrite !Hw by(cbn;auto);exact Vq. }
assert(MovedStb:YJ3 hp stb sd sc x).
{ refine(YjIJ hp stb sd sc z x hx(Start stb sd sn sc 0(Wz _ _ _ _ VStb WStb)PosStb SizeStb HdStb Rsd eq_refl)Hx ltac:(lia)_ _).
- intros h Hh;rewrite<-(Yc3 z h hp Hh H);lia.
- intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
destruct(push_step_moved caller x t1 bo stb P3 hx sd sc Mc Atx Mx Bx Slot72x Live2 StbX Push)as(w&u&MovedWX&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3& (Pw&Sw) &Edge&Sites).
pose proof(Yn _ _ _ _ _ _ Atx Edge)as Atw.
pose proof(moved_weaken hx hp stb sd sc w Growx MovedWX)as MovedW.
assert(MovedRaw:YJ3 hp raw rd rc w).
{ pose proof(Yj8o YAm u1(w2n hp1)(proj1 M1)NoInit YqB rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw& (Groww&Limw) &_).
refine(YjIJ hp raw rd rc u1 w hw MovedRaw1 Hw Limw _ _).
- intros h Hh;rewrite<-(Yc3 u1 h hp1 Hh H1);exact Groww.
- intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Step:(forall k,List.In k(strlit "bs"::strlit "ts"::YTW) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside Yhu a ->memory w a=memory z a).
{ split;[|split;[|split]].
+intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+intros a _ Hi Free1;rewrite Kw by(left;exact(conj Hi(or_introl Free1)));apply Kept;exact(conj Hi(or_introl Free1)). }
 
assert(Extra:rows_state Good w raw stb).
{ pose proof(Yj8o YAm u1(w2n hp1)(proj1 M1)NoInit YqB rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw& (Groww&Limw) &Alw).
assert(Same:forall o,List.In o[0;8;16] ->memory w(raw+n2w o)%w=memory u1(raw+n2w o)%w).
{ intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Vw:Yfg w raw qd qn qc)by(unfold Yfg,Yj in*;rewrite !Same by(cbn;auto);exact Qw).
split.
- exists hw,qd,qn,qc;split;[exact Hw|split;[exact Alw|split;[exact Limw|split;[exact Vw|split;[exact Qpos|split;[exact Qsize|split;[exact Qhd|split;[lia|split;[exact Qal|]]]]]]]]].
intros i I;destruct(Qrows i I)as(v&Cv&Gv);exists v;split;[|exact Gv].
assert(Ei:w2n(qd+n2w(8*i))%w=w2n qd+8*i)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hp1);lia]).
unfold Yj in*;rewrite Kw by(right;rewrite Ei;lia);rewrite Keep2 by(rewrite Ei;lia);exact Cv.
- intros dA nA cA dB nB cB V V2 Lc Lc2.
destruct(words_same w raw dA nA cA qd qn qc V Vw Lc ltac:(lia))as(-> & ->).
destruct MovedWX as(h3&d3&n3&c3&Hh3& (_&Lh3) &V3&_&_&_&_&Eq3&Pl).
destruct(words_same w stb dB nB cB d3 n3 c3 V2 V3 Lc2 ltac:(lia))as(-> & ->).
pose proof(Below _ _ Rsd).
destruct Pl as[(-> & ->)|Far];[|left;lia].
destruct QPlace as[(-> & ->)|Far];[exact Apart|right;lia]. }
exists w,u;split;[exact Extra|];split;[exists hp;exact(conj H(conj(conj MovedRaw MovedW)(conj(Topw _ Top2)Step)))|];split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(Q9T.YNc O bs bo log rcs j raw rd stb sd rc sc a A))]]. }
destruct Step as(St1&St2&St3&St4).
exact(Yj8v O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yhu Free caller z w hp Cz H(Topw _ Top2)St1 St2 St3 St4).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y3a YqB YPj late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(YjBW _ _ _ _ _ _ _ Path Pv)as(_& <-).
exact(Sites q y Inside Mark).
-  
intros c Nl0 Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(QcA.YeJ(strlit "nl")(YsG,z)YjBV _ _ Loop(or_introl eq_refl));exact Nl0).
rewrite(Sw a Hi).
rewrite(YjBS u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit(cut_path_reaches _ _ _ _ _(Yhrm YqB stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(Yj9g z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End Qdv6.
Module Qdv7.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QaR QLv Qf7 Qdx Qac QcuL QcuM QcuN.
Import QcuO QZH Qdv5 Qdv6.
Local Opaque evaluate guestAst Yh.
 
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk0:=(fun O=>You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhu bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Storage:YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Hypothesis Headers:YV raw 24 sd(8*sc).
Hypothesis Caps:3<=rc/\3<=sc.
Hypothesis Apart:YV rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:good_rows Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->steady O bs log(Yy3 bo rcs j)(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\w2n raw+8*rc<=w2n rd+128/\ (exists exponent:N,rc=2^exponent).
Hypothesis Source:forall z,YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->reached Yb4 caller receipt_rows z ->source_at bo rcs j raw rd stb sd rc sc Good z.
Theorem prefix_rows:rows_state Good u raw stb.
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
destruct(early_exit O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
pose proof(proj2(YjC1 O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run))as Small.
pose proof(YjC2 O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as Whole.
pose proof Storage as(_&Free&Before&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(rows_exit_rows O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Before)rcs j raw rd stb sd rn rc sn sc Free Rows Headers Apart Good RowsC RdIn AlRd z t(Source z Inv Hz At)Inv At Tail)as(w&v&RowsW& (hz&H& (Mraw&Mstb) &Ptr&Nm&Dm&Bt&Wr) &Atw&C&Out&Last&E1&E2&E3&_&Keep).
assert(Cw:YjBs O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(Yj9K caller z w(Hz Nz)_)].
destruct(YjBy z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
pose proof(proj1(proj1 Inv):Pk z)as Pz.
destruct(fresh_packet O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early W Free z w hz Pz H Ptr Nm Dm Bt Wr)as(stop&Stop&Grow&Pw).
set(Y:=with_fresh O hz stop)in*.
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(layout_more O ws item bs pl rows n bo arr tx log buf fence first Layout Y Inc)as LayY.
pose proof(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World LayY Run Time)as QueryY.
set(J:=carry Y ws item bs pl rows n bo arr tx log buf msg fence first(fun _ _=>False)w).
assert(JData:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->J s ->J t)by(intros s q A1 A2 A3 A4;exact(Yj8s Y ws item bs pl rows n bo arr tx log buf msg fence first _ w s q A1 A2 A3 A4)).
assert(Jv:J v).
{ refine(YjIN O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Held Scan J JData _ w v Atw Cw(Yj8r Y ws item bs pl rows n bo arr tx log buf msg fence first _ w Pw)Out Last).
intros p x f args b ls rt key r y Writer Here Ax Enter _ Kx Addr Jx Ex.
destruct(Yj8X Y ws item bs pl rows n bo arr tx log buf msg fence first LayY start caller M0 Base Root QueryY p x f args b ls rt Writer Here Ax Enter(proj1 Jx)key Kx Addr r y Ex)as(_&Pt&Kt).
exact(Yj8t Y ws item bs pl rows n bo arr tx log buf msg fence first _ w x y Jx Pt(Yj87 bs tx log msg fence first x y ls Kt)). }
assert(F1:Yy u=Yy cut)by exact(f_equal(@Yy HostMemory.HostMemory) (eq_sym Frame)).
assert(F2:memaddrs u=memaddrs cut)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(F3:be u=be cut)by exact(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(Ju:J u)by exact(JData v u(eq_trans F1(eq_trans D1 E1))(eq_trans F2(eq_trans D2 E2))(eq_trans F3(eq_trans D3 E3))Jv).
 
destruct Rows as(Raw&Stb&_).
assert(Hw:Yo w stop)by exact Stop.
assert(HSame:forall off l d count cap,YjBY O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->forall o,List.In o[0;8;16] ->memory u(l+n2w o)%w=memory w(l+n2w o)%w).
{ intros off l d count cap(_&_&_&_&_&_&Head)o Io;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(Head o Io))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
pose proof(HSame 40 raw rd rn rc Raw)as SameR;pose proof(HSame 72 stb sd sn sc Stb)as SameS.
destruct(proj1(proj2 Pz))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc3 z hz h H Hh)as E;subst h.
destruct(proj1(proj2(proj1 Ju)))as(top&_&_&_&Htop&Altop&Max&_&_&_&_&_&_&_&_&_&_&_&_&BoundY).
destruct RowsW as((hw&d&n1&c&Hhw&Alw&Lw&Vw&Pos&Size&Hd&End&AlD&RowsD) &ApartW).
pose proof(Yc3 w stop hw Hw Hhw)as E;subst hw.
assert(Place:((d=rd/\c=rc) \/w2n hz<=w2n d) /\rc<=c).
{ destruct Mraw as(h2&d2&n2&c2&Hh2& (_&Lh2) &V2&_&_&C2&_&Eq2&Pl).
destruct(words_same w raw d n1 c d2 n2 c2 Vw V2 ltac:(lia)ltac:(lia))as(-> & ->);split;[exact Pl|exact C2]. }
destruct Place as(Place&Three).
assert(Low:w2n log+YJ<=w2n hz/\w2n(YE bs)+64<=w2n hz).
{ destruct Raw as(_&_&_&_&_&_&Head).
destruct(proj1(Head 0 ltac:(cbn;auto)))as(b&len&Ob&L1&L2&_);pose proof(Bounds b len Ob);lia. }
assert(EndU:w2n d+8*c<=w2n top).
{ destruct Place as[(-> & ->)|Far].
- destruct(Free rd(8*rc)(or_intror(or_introl(or_intror(conj eq_refl eq_refl)))))as((B&L&I&Fit) &_);pose proof(BoundY B L(Inc _ _ I));lia.
- assert(I:Y d(8*c))by(right;lia);pose proof(BoundY d(8*c)I);lia. }
assert(DSame:forall i,i<n1 ->memory u(d+n2w(8*i))%w=memory w(d+n2w(8*i))%w).
{ intros i I;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct Place as[(-> & ->)|Far].
- destruct(proj1(RdIn i ltac:(lia)))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest).
- exists d,(8*c);split;[right;lia|split;[lia|split;[lia|]]].
unfold YB;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
split.
- exists top,d,n1,c;split;[exact Htop|split;[exact Altop|split;[exact Max|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[exact EndU|split;[exact AlD|]]]]]]]]].
+unfold Yfg,Yj in*;rewrite !SameR by(cbn;auto);exact Vw.
+intros i I;destruct(RowsD i I)as(g&Cg&Gg);exists g;split;[|exact Gg];unfold Yj in*;rewrite(DSame i I);exact Cg.
- intros d1 m c1 d2 m2 c2 V1 V2 L1 L2;refine(ApartW d1 m c1 d2 m2 c2 _ _ L1 L2);unfold Yfg,Yj in*.
+rewrite<-!SameR by(cbn;auto);exact V1.
+rewrite<-!SameS by(cbn;auto);exact V2.
Qed.
End Exit.
End Qdv7.
Module Qdv8.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QaR QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qfo Qn0 Qcrb QlS QfM Qv1 Qzs QzA Qu3 QUD QLH QJM QcN QaA QmA Qby QIk Qa9 QN Qae.
Import QcuV QED QcqG QdKe QdPR Qdv5 Qdv6 Qdv7 QdPY.
Import Logic.FunctionalExtensionality.
Local Opaque evaluate guestAst Yh.
 
Definition row_below(hc w:word 64):=w2n YG<=w2n w/\w2n w+40<=w2n hc.
Lemma before_writes_index(bo rcs:word 64)j j1:(n2w j:word 64)=n2w j1 ->Yy3 bo rcs j=Yy3 bo rcs j1.
Proof.
intro E.
assert(X:forall h:bool,(rcs+n2w(16*j+(if h then 8 else 0)))%w=(rcs+n2w(16*j1+(if h then 8 else 0)))%w).
{ intro h;rewrite<-!word_add_n2w,<-!word_mul_n2w,E;reflexivity. }
apply functional_extensionality;intro b;apply functional_extensionality;intro len;unfold Yy3.
assert(Y:(fun h:bool=>b=(rcs+n2w(16*j+(if h then 8 else 0)))%w)=(fun h:bool=>b=(rcs+n2w(16*j1+(if h then 8 else 0)))%w))by(apply functional_extensionality;intro h;rewrite X;reflexivity).
exact(f_equal(fun Q=>len=8/\((exists c,List.In c[0;8;16;48] /\b=(bo+n2w c)%w) \/ex Q))Y).
Qed.
Lemma prefix_writes_index(bo rcs:word 64)j j1 raw rd stb sd rc sc:(n2w j:word 64)=n2w j1 ->Yhu bo rcs j raw rd stb sd rc sc=Yhu bo rcs j1 raw rd stb sd rc sc.
Proof.
intro E;pose proof(before_writes_index bo rcs j j1 E)as W.
apply functional_extensionality;intro b;apply functional_extensionality;intro len;unfold Yhu.
exact(f_equal(fun Q=>Q b len \/((b=raw/\len=24) \/(b=rd/\len=8*rc)) \/(b=stb/\len=24) \/(b=sd/\len=8*sc))W).
Qed.
Lemma storage_index O item bs bo arr tx log msg fence first be0 rcs skey fee j j1 raw rd stb sd rn rc sn sc out del(caller:S):
(n2w j:word 64)=n2w j1 ->w2n rcs+16*j1+24<dimword 64 ->YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller ->YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j1 raw rd stb sd rn rc sn sc out del caller.
Proof.
intros E Low(Scr&Free&Early&Rows&Scan&Pub).
pose proof(before_writes_index bo rcs j j1 E)as W0.
pose proof(prefix_writes_index bo rcs j j1 raw rd stb sd rc sc E)as W1.
split;[exact Scr|split;[rewrite<-W1;exact Free|split;[|split;[|split;[rewrite<-W1;exact Scan|]]]]].
- unfold Yj95 in*;rewrite<-E,<-W0;exact Early.
- unfold YjBZ,YjBY in*;rewrite<-W1,<-W0;exact Rows.
- intro Nz;destruct(Pub Nz)as(logs&hp&A1&A2&A3&A4&A5&A6&A7&A8&A9&_).
assert(Same:j=j1).
{ pose proof(w2n_lt out);apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;exact E. }
subst j1;exact(Pub Nz).
Qed.
Lemma rows_from_storage O ws item(bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee:word 64)jn(raw rdata stable sdata:word 64)rn rcap sn0 scap(packet del:word 64)input ctxt s0 k lower(caller cut u:S)(hc:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeu caller ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yo caller hc ->Yba start ws ->Yrm O ws item bs pl rows n bo arr tx log buf fence first ->YRl O item bs bo arr tx log msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del caller ->You O ws item bs pl rows n bo arr tx log buf msg fence first caller ->
(forall b len,Yhu bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx) ->w2n tx<=w2n packet ->Y7 caller bs tx msg fence first(fun p l=>p=packet/\l=96) ->YdWB caller packet ->w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n raw+24<=w2n rdata ->w2n rdata+8*rcap<=w2n tx ->w2n raw+24<=w2n stable ->w2n stable+24<=w2n sdata ->3<=rcap ->3<=scap ->YV rdata(8*rcap)sdata(8*scap) ->(rn=0 \/aligned 3 rdata) /\w2n raw+8*rcap<=w2n rdata+128/\ (exists exponent:N,rcap=2^exponent) ->good_rows(row_below hc)caller rdata rn ->O rdata(8*rcap) ->w2n log+YJ<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
(forall en,reached Yb4 caller(Yi guestFn_encode_receipt)en ->YjAq en) ->
(del=n2w 0 ->Yj caller packet 16=Word(n2w 0)) ->(del<>n2w 0 ->Yl0P caller packet) ->rows_state(row_below hc)u raw stable.
Proof.
intros D start M0 Base Root U P Run Time Frame Ends Hc0 World Lay Stor Pk Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC RdO LogRd KeyRd Logs NoTable Table.
refine(prefix_rows O ws item bs pl rows n bo arr tx log buf msg fence first Lay(proj1 World)be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut D M0 Base Root U P World Stor Pk Run Time u Frame ltac:(left;lia)(conj RCap SCap)Apart(row_below hc)RowsC _ AlRd _).
- intros i I;pose proof(w2n_lt tx)as SmallT.
assert(Ei:w2n(rdata+n2w(8*i))%w=w2n rdata+8*i)by(apply Yq;lia).
split.
+exists rdata,(8*rcap);split;[exact RdO|split;[exact LogRd|split;[exact KeyRd|unfold YB;lia]]].
+intros b len(-> & [(c1&C1& ->)|(h1& ->)]);right.
*assert(c1<=48)by(cbn in C1;intuition lia).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
*assert((if h1 then 8 else 0)<=8)by(destruct h1;lia).
rewrite Yq by lia;lia.
- intros z Inv Hz Az.
destruct(Yl0d O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller D M0 Base Root U P World Lay Stor Pk Ends Older2 After OwnO Sponge Front BoRcs ltac:(lia)Logs NoTable Table hc z Hc0 Inv Hz Az)as(lp&c0&Lp&Nl&Iz&Small0&Cells).
pose proof(proj1(proj2(proj1(proj1 Inv))))as(hz&_&_&_&Hhz&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BoundZ).
exists hz,lp,c0;split;[exact Hhz|split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact Small0|]]]]].
intros i I a;destruct(Cells i I)as(Place&w&Hw&Good);split;[|exists w;exact(conj Hw Good)].
destruct Place as[(((b&len&Ob&_&_&Fit) &_) &Up)|Sc];[left|right;exact Sc].
split.
+pose proof(BoundZ b len Ob);fold a in Fit;destruct Fit;lia.
+intros b1 len1 I1;right;pose proof(Older2 b1 len1 I1);fold a in Up;lia.
Qed.
Theorem rows_after_message input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner
c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held(X:word 64->N->Prop) (packet stop:word 64)jn(hc:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeu caller ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yo caller hc ->Ya caller(strlit "out")packet ->YjGk start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->Yby caller msg ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held caller ->3<=rcap ->3<=scap ->w2n raw+24<=w2n stable ->
(forall b len,YiH raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->Y7 caller bs tx msg fence first X ->X packet(w2n stop-w2n packet) ->96<=w2n stop-w2n packet ->w2n tx<=w2n packet ->Ya caller(strlit "index")(n2w jn) ->Yj caller bo 32=Word rcs ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n YG<=w2n bo ->w2n log+YJ<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->YV rdata(8*rcap)sdata(8*scap) ->(rn=0 \/aligned 3 rdata) /\w2n raw+8*rcap<=w2n rdata+128/\ (exists exponent:N,rcap=2^exponent) ->good_rows(row_below hc)caller rdata rn ->YkiG caller(fun _=>True) ->
(Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)) ->
(Yj caller packet 24<>Word(n2w 0) ->Yl0P caller packet) ->rows_state(row_below hc)u raw stable.
Proof.
intros D start Root U P Run Time Frame Ends Hc0 OutC(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)WarmC((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx RtX Res Size After Index Rcs BoRcs RowRaw Front LogRd KeyRd Apart AlRd RowsC Inputs NoTable Table.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
set(V:=YiH raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc3 caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,Yhu bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
set(VL:=fun b len=>V b len \/(b=bo/\len=Yc6 bo arr)).
assert(OwnV:Y7 caller bs tx msg1 fence1 first1 VL).
{ refine(YdY caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(-> & ->)];[exact(Vtx b len I)|unfold Yc6;lia]. }
pose proof(YM6 caller bs tx msg fence first O VL X(runtime_low caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in*.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YjD4 O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
pose proof(layout_more O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)as Lay1.
pose proof(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))):You O1 ws item bs pl rows n bo arr tx log buf msg fence first caller)as Pk1.
 
pose proof Stor1 as(_&_& (_&_&_&Index0& (Rcs1&_) &_) &_& (Out0&DelC&_) &_).
assert(rcs0=rcs)by(unfold Yj in Rcs,Rcs1;rewrite Rcs in Rcs1;now injection Rcs1);subst rcs0.
assert(out=packet)by(unfold Ya in Out0,OutC;rewrite OutC in Out0;now injection Out0);subst out.
assert(Ej:(n2w j:word 64)=n2w jn).
{ unfold Ya in Index,Index0;rewrite Index in Index0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>n2w 0 end))in Index0;exact(eq_sym Index0). }
pose proof(w2n_lt raw)as SmallRaw.
assert(TxP:w2n rdata+8*rcap<=w2n tx)by(apply Vtx;right;left;auto).
pose proof(storage_index O1 item bs bo arr tx log msg fence first be0 rcs skey fee j jn raw rdata stable sdata rn0 rcap sn0 scap packet del caller Ej ltac:(lia)Stor1)as Stor2.
assert(Older2:forall b len,Yhu bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx)by(intros b len I;apply Older;rewrite(prefix_writes_index bo rcs j jn raw rdata stable sdata rcap scap Ej);exact I).
assert(OwnO:Y7 caller bs tx msg fence first(fun p l=>p=packet/\l=96)).
{ refine(runtime_within caller bs tx msg fence first X _ RtX _);intros b len(-> & ->);split;[lia|].
exists packet,(w2n stop-w2n packet);split;[exact Res|split;[exact(N.le_refl _)|lia]]. }
assert(rn0=rn).
{ rewrite Vr2 in Wr2;assert(E:(n2w rn:word 64)=n2w rn0)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rn0.
destruct Inputs as(o&Oo&_&Sponge&Logs).
assert(o=packet)by(unfold Ya in Oo,OutC;rewrite OutC in Oo;now injection Oo);subst o.
exact(rows_from_storage O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut u hc D M0 Base Root U P Run Time Frame Ends Hc0 World Lay1 Stor2 Pk1 Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC
ltac:(right;left;left;right;left;auto)LogRd KeyRd(fun en Re=>Logs Logic.I en Re)
(fun Z=>NoTable(eq_trans DelC(f_equal Word Z)))(fun Nz=>Table(fun Eq=>Nz ltac:(rewrite DelC in Eq;now injection Eq)))).
Qed.
End Qdv8.
Module Qdv9.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QXV.
Import QWB QYZ.
Import QN5 QVJ QW7 QtL QeJ.
Import QOr.
Import QYx.
Import Qxq QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn QMo QVK QHB QWZ QXL QWi QSQ QS2 QWz QUp QVT.
Import QTT QHn QXU QYc QSi QNc QaI QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM QDu Q8p.
Import QMV Qdo.
Import Q9y QBa Q9x QSh QDd.
Import Qu6 QIk QaR QaA Qxf QA8 QrI QbF QsD QIM Qx2 QCs Qyz Qd6 Qa6 QmA Qpr Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH Qvx Qyc QzK QyD Qu4 QsT QwU QsS QEI QdX QE4 Q9z Q5l Q3E Qij Q9G QSb Q2G Q2t Qvm QUt QX2 Qcge Qcgg QWP QO2 Qsj QMH Q99 QK0 Qkm QcnX Qb8x QfM Qcni Qcnd Qcnf QUC Qtz Q3i QchK QchI QchH Q97 QTH QU8 QYo QPm Qc8y Qcan Q29 QfG QMJ Q4n QchT.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg QgT Qm0 Qcnj Q3c.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcoS Q7G QcuR QdAy QdB7 QdBB QdBC.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QXV.
Import QWB QYZ.
Import QN5 QVJ QW7 QtL QeJ.
Import QOr.
Import QYx.
Import Qxq QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn QMo QVK QHB QWZ QXL QWi QSQ QS2 QWz QUp QVT.
Import QTT QHn QXU QYc QSi QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM QDu Q8p.
Import QMV Qdo.
Import Q9y QBa Q9x QSh QDd.
Import Qu6 QIk QaR QaA Qxf QA8 QrI QbF QsD QIM Qx2 QCs Qyz Qd6 Qa6 QmA Qpr Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH Qvx Qyc QzK QyD Qu4 QsT QwU QsS QEI QdX QE4 Q9z Q5l Q3E Qij Q9G QSb Q2G Q2t QX2 Qcge Qcgg QWP QO2 Qsj QMH Q99 QK0 Qkm QcnX Qb8x QfM Qcni Qcnd Q3i QchI QchH Q97 QTH QYo QPm Qc8y Qcan Q29 QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QJi Qax Qa7 QbA Qcm Qbs Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C QrD Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe QcoZ Q3c QchM Qcof Qcnj QchK QUt QU8 Qvv Qvm QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qtz QS3 QBE Qq2 Qb2 QqW Qjg QdD Qcz QuA Qcoo.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import Qtt QJM Q7G QcuR QcuT QdAy QdB7 QdBB QdBC.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Qa0 QPt QcmS QaN Qkg Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import Parameters.
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX Q7G QcuT QcuH Qcuz Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QcvJ QdAy QdB7 QdBB QdBC.
Import QdBD QdFu QdG2 QdFx QcuI Qd76 Qcv0 QcuV QcvM Qdz.
Local Opaque evaluate Yh guestAst.
Import QcpR Qc1 Qdx Qc4 QFZ Qd1h Qd6r Qdz QbF QdPR QdPb QdKk QdKe Qdv5 Qdv6 QdPd QdPe Qdv8 QdP7 QdPa.
Local Opaque evaluate Yh guestAst.
Definition block_rows(raw stable:word 64)(s:S):=exists hp d n c d2 n2 c2,Yo s hp/\w2n hp<=w2n Yz/\
Yfg s raw d n c/\0<c/\n<=c/\w2n raw+24<=w2n d/\w2n d+8*c<=w2n hp/\((n=0 \/aligned 3 d) /\w2n raw+8*c<=w2n d+128/\ (exists exponent:N,c=2^exponent)) /\good_rows(row_below hp)s d n/\
Yfg s stable d2 n2 c2/\w2n stable+24<=w2n d2/\w2n d2+8*c2<=w2n hp/\YV d(8*c)d2(8*c2).
Lemma count_same(a b0:N):(n2w a:word 64)=n2w b0 ->8*a<=w2n Yz ->8*b0<=w2n Yz ->a=b0.
Proof. exact(cap_same a b0). Qed.
Lemma row_below_up(hp top w:word 64):w2n hp<=w2n top ->row_below hp w ->row_below top w.
Proof. unfold row_below;lia. Qed.
Lemma block_rows_framed raw stable(s t:S)hp top:Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->
(forall a,w2n raw<=w2n a \/w2n stable<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->block_rows raw stable s ->block_rows raw stable t.
Proof.
intros H T Span Keep(h0&d&n&c&d2&n2&c2&H0&_& (A1&A2&A3) &Pos&Fit&Hd&Ed&Al&Good& (B1&B2&B3) &Hd2&Ed2&Apart).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h0.
pose proof(w2n_lt hp)as Small.
exists top,d,n,c,d2,n2,c2.
assert(K:forall(l:word 64)o,w2n raw<=w2n l \/w2n stable<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L E;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yq;lia).
apply Keep;rewrite Eo;[destruct L;[left|right];lia|lia]. }
split;[exact T|split;[exact(proj2 Span)|split;[|split;[exact Pos|split;[exact Fit|split;[exact Hd|split;[lia|split;[exact Al|split;[|split;[|split;[exact Hd2|split;[lia|exact Apart]]]]]]]]]]]].
- unfold Yfg,Yj in*;rewrite !K by(first[left;exact(N.le_refl _)|lia]);auto.
- intros i I;destruct(Good i I)as(w&Hw&Bw);exists w;split;[|exact(row_below_up hp top w(proj1 Span)Bw)].
unfold Yj in*;rewrite K by(first[left;lia|lia]);exact Hw.
- unfold Yfg,Yj in*;rewrite !K by(first[right;exact(N.le_refl _)|lia]);auto.
Qed.
Lemma block_rows_log(s:S)bo raw stable:Yj s bo 40=Word raw ->w2n YG<=w2n raw ->block_rows raw stable s ->exists data m cap,m<=8388608/\Ykzj s bo raw data m cap.
Proof.
intros Slot Low(hp&d&n&c&d2&n2&c2&H&Lim&Words&Pos&Fit&Hd&Ed& (_&Space& (e&Pow)) &Good&_).
exists d,n,c;split.
{ change(w2n Yz)with 2952790016 in Lim;change(w2n YG)with 2701132496 in Low.
assert(Small:e<=23).
{ destruct(N.le_gt_cases e 23);[assumption|].
assert(16777216<=c)by(rewrite Pow;change(2^24<=2^e);apply N.pow_le_mono_r;lia).
lia. }
assert(c<=8388608)by(rewrite Pow;change(2^e<=2^23);apply N.pow_le_mono_r;lia).
lia. }
exists hp;split;[exact H|split;[exact Slot|split;[exact Low|split]]].
- exact(conj Words(conj Pos(conj Fit(conj Hd(conj Ed Lim))))).
- exact Good.
Qed.
 
Theorem rows_through_step input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YlL start bo pl bs cell ->reached QG.entry_call start YaV first ->YbR first bo arr pl rows n bs cell ->Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->YBk start bo arr pl rows n bs cell raw stable rcs en ->YjI8 en fin rv lower site ls mid val caller z u mark ->Yl0f start lower en caller u fin bo arr pl rows n bs cell raw stable rcs ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->Yl0k start low ->message_rows start low ->YkiO start low ->Yl0n start(low+13) ->
(forall caller,reached QG.entry_call start Yeu caller ->YkiG caller(fun _=>True)) ->block_rows raw stable en ->block_rows raw stable fin.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Lists Ends Kept Rows0 None0 Returned Callers RowsE.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&_&Name&Visit&_).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx&rdata&rn&rcap&sdata&sn&scap&log1&buf&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&rdata1&rn1&rcap1&sdata1&sn1&scap1&cut&top&Pt& (RCap&SCap) &VecE&World& (LogBo&Heads0&BoArr&ArrTx&KeyBo&HRaw&Front) &Vtx&Run&Frame&Tc&New&PtF&Lim&Rise&DataF).
destruct New as(topU&PU&_&_& ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=YiH raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(HdRS:w2n raw+24<=w2n rdata/\w2n rdata+8*rcap<=w2n tx/\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(? &_&_&_& (_&_&_& ? &_) &_);auto. }
destruct HdRS as(HdR&EdR&EdS).
 
pose proof(Yn _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YAW _ _ _(YP _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State(YjpZ _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))as(tx3&log3&buf3&dir3&floor3&msg3&fence3&first3&stop3&j3&rd3&sd3&rc3&sc3&Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_&_&Own3&_&_&Warm3) &_&_&_&_&_&Arch3&_&_&Pt3&_&_&_&Lg3&_&_&_&_&_&_&_&_&_&_&_&Room3&Size3).
assert(tx3=tx)by(unfold Yo in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_&_&_&_& (Jc&_) &_).
assert(log3=log1).
{ rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YP _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "journal")Ydm Yai=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
 
destruct RowsE as(he&d&nn&cc&d2&n2&c2&He&LimE&WR&PosR&FitR&HdR0&EdR0&AlR&GoodE&WS&HdS0&EdS0&ApartE).
assert(he=tx)by(unfold Yo in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE&_& (_&SlE40) & (_&SlE72) & (VWr&_&FRn&_& (EdR1&_)) & (VWs&_&_&_& (EdS1&_))).
destruct(words_same en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(-> & ->).
destruct(words_same en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(-> & ->).
assert(nn=rn).
{ destruct WR as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(count_same nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn&_) &_) &_).
pose proof CatEn as(_& (idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_) &_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(YP _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "bo")Yny Yai=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))as(SameM&jn&Ix&RowRaw&BoRcs).
pose proof ReadyC as(_&hC&LimC& (HcC&_) &_&RcsC).
pose proof Own3 as(ho&_&_&_&Ho&_&_&_&TxF3&FM3&MF3&FH3&_).
assert(ho=hC)by(unfold Yo in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(GoodC:good_rows(row_below hC)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up tx hC w _ Bw);lia].
unfold Yj in*;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YB;rewrite Yq by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact Ix]. }
assert(NoT:Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)).
{ unfold Yj;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yj caller packet 24<>Word(n2w 0) ->Yl0P caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:YjZu(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q& [] &_)]. }
assert(RowsU:rows_state(row_below hC)u raw stable).
{ refine(rows_after_message input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs
log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC
D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR GoodC(Callers caller Cont)NoT Tab). }
destruct RowsU as((hU&dU&nU&cU&HU&_&LU&WU&PU0&FU&HdU&EdU&AlU&GoodU) &ApartU).
assert(hU=topU)by(unfold Yo in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(words_same u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(-> & ->).
pose proof(Yj6D caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YB;rewrite Yq by lia;lia. }
exists top,rdata1,nU,rcap1,sdata1,sn1,scap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact PU0|split;[exact FU|split;[exact HdU|split;[lia|split;[exact AlU|split;[|split;[|split;[exact SHd|split;[lia|]]]]]]]]]]]].
- destruct WU as(Q1&Q2&Q3);unfold Yfg,Yj in*.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto.
- intros i I;destruct(GoodU i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up hC top w _ Bw);lia].
unfold Yj in*;rewrite(KF rdata1(8*rcap1)(8*i))by(first[right;left;split;reflexivity|lia]);exact Hw.
- unfold Yfg,Yj in*;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto.
- exact(ApartU rdata1 rn1 rcap1 sdata1 sn1 scap1(conj R1(conj R2 R3))(conj S1(conj S2 S3))ltac:(lia)ltac:(lia)).
Qed.
End Qdv9.
Module QdvA.
Import Qb8x Q4n QHn Q1x Qac QCs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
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
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 QdP5 QdP6.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Import Qag0 QQx QaO6 QafJ QI3 Qbi QaT Qjv Qvp QrW Qet QdFB Qch QaS.
Import QdP7 QdP8 QQX QanR QjO QbU QOt Qax Qc1 Qeu Qc4 Qdx QcG.
 
Import QdP9.
Definition Ylvd(start:S)(lower:N):=forall b last,reached QG.entry_call start YaV b ->reached YaV b Yfu last ->lower<=clock last ->exists bo arr pl rows n bs c raw stable rcs nib data m cap,YkzP start bo arr pl rows n bs c raw stable rcs/\
Ya last(strlit "pl")pl/\
FLOOKUP(globals last)YaH=Some(ValWord nib) /\FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\
w2n nib+64<=w2n c/\w2n nib+64<=w2n pl/\
Yk98 start last bo arr pl rows n bs c/\
YBk start bo arr pl rows n bs c raw stable rcs last/\
Y9m last bo arr/\m<=8388608/\Ykzj last bo raw data m cap.
Theorem Ylve input ctxt s0 k high b last e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->YkzQ start(high+1) ->YgJ start ->
(forall b,reached QG.entry_call start YaV b ->YlF YaV b(YiX start)Yduf) ->
(forall entry,reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry ->YdRq start entry) ->Ykzo start ->Ylvd start(high+1) ->reached QG.entry_call start YaV b ->reached YaV b Yfu last ->lreach Yfu last YBd e ->high+1<=clock e ->exists bo raw data m cap he,reached QG.entry_call start YBd e/\Yo e he/\w2n he<=w2n Yz/\
FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\m<=8388608/\Ykzj e bo raw data m cap.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(YaE _ _ _ _(Yac _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Small&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)as(z&Rz&Wz&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
assert(Hz:exists hz,Yo z hz).
{ destruct(YkzW _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? &h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(Ykzz input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae& (he&He&_&Le) &Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yz).
{ refine(Yph bloom_binding Yfu last e YBd(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Yac _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1&H1&Lo&_);unfold Yo in He;rewrite He in H1;injection H1 as<-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_& (_& (idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj& (B&_) &_) &_) &_) &_) &_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
exists bo,raw,data,m,cap,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yal _ _(proj1 block_output_name_checked)Yfu last YBd e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yac _ _ _ _ Way)));exact BoL. }
assert(Big:w2n Yz+4096<dimword 64)by(vm_compute;reflexivity).
destruct(YkzW _ _ _ _ _ _ _ _ _ _ _ last Loop)as(d1&n1&k1&e1&m1&q1&B1).
destruct(YkzW _ _ _ _ _ _ _ _ _ _ _ z Lz)as(d2&n2&k2&e2&m2&q2&B2).
assert(Same:d1=data/\k1=cap).
{ pose proof B1 as(h&_&_&_& ((A0&_&A16) &_&_&P2&P3) &_).
rewrite V0 in A0;rewrite V16 in A16;split;[congruence|].
assert(X:n2w cap=(n2w k1:word 64))by congruence.
apply(f_equal w2n)in X;rewrite !w2n_n2w,!N.mod_small in X by lia;now symmetry. }
destruct Same as(-> & ->).
assert(Keep:forall b len a,Yt9 last bo b len ->YB b len a ->memory e a=memory last a).
{ intros b0 len a J W;refine(eq_trans(Area b0 len a _ W)(Kz b0 len a J W)).
exact(proj1(YkzX _ _ _ _ _ _ _ _ _ _ _ last z Loop Step b0 len)J). }
assert(Raws:Yt9 last bo raw 24)by exact(proj2(Ysn last _ _ _ _ _ _ _ _ _ raw 24 B1)(or_introl(conj eq_refl eq_refl))).
assert(Datas:Yt9 last bo data(8*cap))by exact(proj2(Ysn last _ _ _ _ _ _ _ _ _ data(8*cap)B1)(or_intror(or_introl(conj eq_refl eq_refl)))).
assert(RawHi:w2n raw+24<=w2n Yz)by lia.
split;[exact Small|].
refine(Ykzk last e bo raw data m cap hl he Hl He(conj Lo Le)_ _ _ Rows).
- destruct B1 as(_&_& (_&E1) &_);destruct B2 as(_&_& (_&E2) &_).
refine(eq_trans _(eq_trans E2(eq_sym E1))).
assert(BoH:w2n bo+88<=w2n Yz)by(pose proof(proj1(YkzZ start bo arr pl rows n bs c raw stable rcs last hl Loop Hl raw 24 Raws));lia).
apply Rec;rewrite Yq by lia;lia.
- intros q Q;apply(Keep raw 24 _ Raws);unfold YB;rewrite Yq by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia.
- intros i I;apply(Keep data(8*cap)_ Datas);unfold YB;rewrite Yq by lia;lia.
Qed.
 
End QdvA.
Module QdvB.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT Qdg QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qav Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz QaM Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP QaC Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QbN QgO QbE QgM QfZ Qck Qfk QL5 Qc8 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QED QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qao Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 QAm Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 Qaa QNq QaI QNe QN Qaq QG Qae QxJ QdD Qcz QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q82 Q7k Qd3U Qd3V.
Import QgF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qnv QuC Qd5p QRD QQn Qcrh Qod QTf QHh Qzw QLK QRI QST QIz Qur QpT QFE Qc0 Qdz QRx QrH Qic Qcb Qchn Qcu8 QPE Qv1 QCN Qu3 QGm QSE QZO QLH Qcrk Qd6o Qd6r Qd6v Qd6w.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6x.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QdDP QdDQ QcvM QcvJ Qd6x QdAg QdC2 QyI QdF Qh6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdAR QdAh QdJ QdPS QdPR Qd6x QdAi Qd9t.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QdDP QdDQ QcvM QcvJ Qd6x QdAg QdC2 QyI QdF Qh6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qd6x.
Local Opaque evaluate Yh guestAst.
Import QdBD QdEu QcvM QcvJ QdF4 Qq2 Qc8 Qch Qek QHj IRBackCapBuilderShift Qke QdP7 Qdv8 QdPa Qdv9 QdvA QdPd QdPe QdPb QdKk QdKe QdKm QdKQ QdPh QdPi QdPk QdP0 QdP8 QdPQ QCf Qel.
Local Opaque evaluate Yh guestAst.
 
Lemma cuts_up(start:S)lo hi:lo<=hi ->YD QG.entry_call start lo ->YC QG.entry_call start lo ->YD QG.entry_call start hi/\YC QG.entry_call start hi.
Proof.
intros Le U P;replace hi with(lo+(hi-lo))by lia;generalize(hi-lo)as d;clear Le.
induction d as[|d IH]using N.peano_ind;[rewrite N.add_0_r;exact(conj U P)|].
destruct IH as(U1&P1);replace(lo+N.succ d)with(lo+d+1)by lia;exact(Ycp _ _ _ U1 P1).
Qed.
Lemma fresh_rows bo arr raw stable(t:S):Yl12 bo arr raw stable t ->block_rows raw stable t.
Proof.
intros(rdata&sdata& (hp&H&_&_& (WR&_&_&HdR& (EdR&Lim)) & (WS&_&_&HdS& (EdS&_))) &Ra&As).
exists hp,rdata,0,16,sdata,0,16.
split;[exact H|split;[exact Lim|split;[exact WR|split;[lia|split;[lia|split;[exact HdR|split;[exact EdR|split;[split;[left;reflexivity|split;[lia|exists 4;reflexivity]]|split;[|split;[exact WS|split;[exact HdS|split;[exact EdS|]]]]]]]]]]]].
- intros i I;exfalso;lia.
- left;lia.
Qed.
 
Definition rows_ready(start:S)(low:N):=
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) /\
Yl0k start low/\message_rows start low/\YkiO start low/\Yl0n start(low+13) /\
(forall caller,reached QG.entry_call start Yeu caller ->YkiG caller(fun _=>True)).
Theorem rows_carried input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->Yhp start(high+1) ->YfQ start(high+1) ->Y43 start(high+1) ->YjK2 start(high+1) ->rows_ready start high ->YkzP start bo arr pl rows n bs c raw stable rcs ->Yl0z start(high+1)bo arr pl rows n bs c raw stable rcs(block_rows raw stable).
Proof.
intros D start U P Seeds Prior Txs Scans Writes(Ends&Kept&Rows0&None0&Returned&Callers) (Places&first&Rb&Cat&Praw&Pstable&Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YJY start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top _ H T Span _ _ _ Keep _ Vs Rs.
destruct(Yk9w start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s Vs)as(_&_&_&_&BsLow&_).
destruct Vs as(_& ((rdata&rn&rcap&sdata&sn&scap&_&_& (_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_)) &_)).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
refine(block_rows_framed raw stable s t hp top H T Span _ Rs).
intros a La Ea;apply Keep;[destruct La;lia|exact Ea|right;destruct La;lia].
- intros h t Rh Run Rt Tt _.
exact(fresh_rows bo arr raw stable t(Yl18 input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)).
- intros u v rv Ru Run Tv(Cu&Lu)Ys(Cv&_).
destruct(YjI9 start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&la&Path&ToAfter&After&Same).
refine(rows_through_step input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark
D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path _ Ends Kept Rows0 None0 Returned Callers Ys).
refine(transaction_lists input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark la
D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjpZ _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjpZ _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
Theorem rows_ready_holds input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YLn start ->low+16<=clock start ->YD QG.entry_call start(low+1) ->YC QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->rows_ready start low.
Proof.
set(lower:=low)in*;intros D start Meter Runs High U P Ends.
assert(Bound:lower<=clock start)by lia.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbY start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(Yy1 input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjme input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Yjaj start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(YjKQ input ctxt s0 k(lower+1)D U P Seeds(Yjt9 start _(YjtA input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjK4 input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk0Y input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
split;[exact Ends|split;[|split;[|split;[|split]]]].
- exact(Yl0l input ctxt s0 k lower D Meter U P Vectors Clears).
- exact(Yl0h input ctxt s0 k D Meter Runs lower Bound U P).
- exact(YkiQ input ctxt s0 k D Meter Runs lower Bound U P).
- replace(lower+13)with(lower+7+6)by lia.
destruct(cuts_up start(lower+1)(lower+7+1)ltac:(lia)U P)as(U8&P8).
destruct(cuts_up start(lower+1)(lower+7+1+1)ltac:(lia)U P)as(U9&P9).
destruct(proj2 Meter(lower+7)U8 P8)as((_&Facts7) &_);destruct(Facts7 ltac:(lia))as((Seeds7& (_&_&Rest7&_) &_) &Setters7&Auth7&_).
destruct(Runs(lower+7+1)ltac:(lia)U9 P9)as(Txs7&_).
exact(Yl0o input ctxt s0 k(lower+7)D U8 P8(Yix _ _ Setters7)Seeds7 Rest7(YjZf start(lower+7+1)Meter)
(proj1 Meter _ U9 P9) (Ynb start(lower+7)(lower+7+1)ltac:(lia)Auth7)Txs7).
- refine(YkiV input ctxt s0 k lower D _ U P(Ykha input ctxt s0 k D Meter Runs lower Bound U P)(YkiQ input ctxt s0 k D Meter Runs lower Bound U P)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Theorem exit_facts_at input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YLn start ->low+17<=clock start ->YD QG.entry_call start(low+1) ->YC QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->Ylvd start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter low U P)as((_&Facts) &_);destruct(Facts ltac:(lia))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs low ltac:(lia)U P)as(Txs&Count).
pose proof(Yk0Y input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(rows_ready_holds input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(Yl1E input ctxt s0 k(low+1)(fun _ _ _ _ _ _ _ raw stable _=>block_rows raw stable)D U P Seeds Rest Txs Scans Writes(fun bo arr pl rows n bs c raw stable rcs At=>rows_carried input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready At)b last Rb Rl Tl)as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&At&Pl&N1&N2&N3&N4&Reads&Loop&Apart&Rows).
assert(Log:exists data m cap,m<=8388608/\Ykzj last bo raw data m cap).
{ pose proof(proj1 At)as Places;destruct Places as(b0&_&_&_&_&Sp&Cb&_&_&BoLo).
pose proof Loop as((rdata&rn&rcap&sdata&sn&scap&_&_&Rdy) &_).
pose proof(YjJm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rdy)as(_&_& (_&Slot) &_).
destruct Rdy as(_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
exact(block_rows_log last bo raw stable Slot ltac:(lia)Rows). }
destruct Log as(data&m&cap&Log).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart Log))))))))).
Qed.
 
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem covered_exit_facts_hold:covered_starts(fun _ _ s0 k=>Yjg 17 s0 k ->Ylvd(set_clock k s0)(1+1)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Yfy))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)by(intros p s r t A Q;exact(YkhT 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res&t&Run&_&Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(exit_facts_at input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End QdvB.
Module QdvC.
Import QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY9 Qdw Qb2 Qgz Qex Qdp Qac Q3e Qk2 QaNl Qsh Qb7 Qaz Qf0 QaZH Qd7 QaYc Qon QaZK QaD.
Definition journal_output_regions key log bo arr b n:=YKw key bo arr b n \/ (b=log/\n=YJ).
Import Qlg Qan.
Theorem journal_floor input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall st,reached QG.entry_call start YaV st ->YaJ 2717909712(globals st).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ycz5 input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvS YkW YoZ b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
assert(L:YKJ first hdr bo)by(change(YKJ(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:Yof first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Yof(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(YmG input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YE bs)in*.
assert(Initial:YcA first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(YczC input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(YaE _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(YfH start st b(proj1 M)Seen Visit)as ->.
change(YaJ 2717909712(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;change(w2n log+16777216<=w2n bo)in Past;lia.
Qed.
End QdvC.
Module QdvD.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.
Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import QdP9 QdLG Qq9 Qb2 QaB QbW Qbi QaT Qax Qc1 Qeu Qc4 Qdx QcG Qab Qaa QG QN QT QJ Qaf QQ QaS Qai QbE QiA QOt Qbj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdvC Qdw QcHL Qg0 QaM.
Definition Ylvf(p:prog 64):=match p with While _(DecCall _ _ f _(Seq panLang.Skip _))=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Definition Ylvg f:=YccL f&&negb(bool_decide(f=strlit "execute_block")).
Example hit_checks:forallb(cut_entry YIB Ylvf anywhere)(functions guestAst)=true/\
Yfc YIB Ylvf anywhere QG.entry_call=true/\Yfc YIB Ylvf anywhere Yek=false/\
forallb(YaG Ylvf QcG.writer_family)(functions guestAst)=true/\
YC0 YaV=true/\
forallb(YaG Ylvf Ylvg)(functions guestAst)=true/\excludes_site Ylvf Ylvg Yj8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylvh input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yek s ->YaJ 2717909712(globals s).
Proof.
intros D start M U P At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfo _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc4 YIB _ _ _ _ C R Mark)as Z;rewrite Yl02 in Z;destruct Z as[<-|[]].
pose proof(YP _ _ C _ _ R)as Cb.
refine(Yph Ylvf YaV b s Yek 2717909712 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaU _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(Yj8,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;destruct(YZY b _ YkW Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
refine(journal_floor input ctxt s0 k _ 0 D _(N.le_0_l _)U P b R).
eapply Yn;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End QdvD.
Module QdvE.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4 Qa1 QcS QdKL QdKM Qfg QeO QaS QqO Qau.
Open Scope N_scope.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QkE Qad.
Import Qb2 QaB QdvD QaS QdKL Qdv2.
Definition Ylvi b:=(4+b)*8399.
Theorem priced_live_loop input ctxt s0 k C b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Yb3 C QG.entry_call start YdB b ->Yb3 C QG.entry_call start Yek(4+Ylvi b).
Proof.
intros D start Ms Base U P Price s At M Hs r t j0 E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard YdB(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=j0)as(X&Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdB(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEu YdB eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard YdB))with 4 in X.
destruct(Ylvh input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8398).
{ unfold heap_rank,row_bytes;rewrite(Ykgi s hp Ph);change(w2n Yz)with 2952790016.
transitivity((2952790016-2717909712)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold Ylvi;nia|exact Heap].
Qed.
End QdvE.
Module QdvF.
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
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yh root_lookup.
 
Import QeO.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition finish_paid root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=b+C*room s.
Lemma paid_dec root(start:state 64 F)key sh e q n:finish_paid root start q n ->finish_paid root start(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ya7 in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as P.
change(room(set_var key v s))with(room s)in P.
lia.
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:Yb3 C root start p a ->finish_paid root start q b ->finish_paid root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;change(1+j<=1+(a+b)+C*room s);lia.
- destruct(YaL YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
pose proof(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b)+C*room s);lia.
Qed.
End Rate.
End QdvF.
Module QdvG.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QdtS QdLE.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yi guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else ordinary c p|_=>ordinary c p end.
Section Tail.
Variable last_price:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>Some last_price|Datatypes.S j,Seq(While _ _)q=>Yji 1(YoM(Some b)(pool c a b d j q))
|Datatypes.S j,Seq l q=>Yji 1(YoM(item c a d l)(pool c a b d j q))
|Datatypes.S j,Dec _ _ _ q=>Yji(YI p)(pool c a b d j q)
|_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb2 QG.entry_call start Yy4 bloom_call_price.
Hypothesis Calls:YanS QG.entry_call start c.
Hypothesis Sys:Yb3 C QG.entry_call start YsO a.
Hypothesis Req:Yb3 C QG.entry_call start request_program d.
Hypothesis Tx:Yb3 C QG.entry_call start Yek b.
Definition enough p v:=forall n,v=Some n ->Yb3 C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply Yyu;[exact Fl|exact(YlsC start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yh request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yh system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YsO,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->QdvF.finish_paid C QG.entry_call start p n.
Hypothesis Done:QdvF.finish_paid C QG.entry_call start Qdnr.YGh last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(Yji 1(YoM x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(QdvF.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(QdvF.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yek q)(pool c a b d(Datatypes.S j) (Seq Yek q)).
Proof. intro Q;refine(seq_ok Yek q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal Qdnr.YGh(pool c a b d O Qdnr.YGh).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as<-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaV(pool c a b d 15%nat YaV).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
exact end_done.
Qed.
End Block.
End Tail.
End QdvG.
Module QdvH.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QBz Qdnj Qdnk Qdnl Qdno QeM QbR Qaa QJ Qad Qdt7 QahR Qau Qdt8 Qdt9.
Theorem ridge_return_budget {F} root(start:state 64 F)b last limit(origin:state 64 F):(forall s,reached root start ridge s->blocks s<=limit) ->Ylrc QG.entry_call origin b ->(forall s,reached root start ridge s->Y8 s/\YdZv origin s/\ reached QG.entry_call origin ridge s)->Yb2 root start Yiu last ->let g:=fst Yamo in let c:=YI(While g Yiu)in
Yb2 root start(While g Yiu) (last+c+(c+b)*(1+limit)).
Proof.
intros Cap Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YI g Yiu(fun st k=>mapped st/\ reached root start(While g Yiu)st/\ k=rank st)b last);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yiu(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YEu Yiu eq_refl _ _ B).
- destruct(Limit st At)as[Arena[Live Global]];split;[intros j;exact(Cheap st u v j Global Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(Ylrb origin st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
pose proof(Cap _ Reached);unfold rank,balance;lia.
Qed.
End QdvH.
Module QdvI.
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
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QaJC QF1 QEj QdtB QahR Qau Qdnl Qdnk Qdt9 QdvH.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(Y0z update digest)(Yi guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yi;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yji YoM YzA option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b last:forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->Ylrc QG.entry_call origin b ->
(forall s,reached root start ridge s->Y8 s/\YdZv origin s/\ reached QG.entry_call origin ridge s)->Yb2 root start Yiu last ->reached_loops root start(ridge_extra b last)(Yi guestFn_build_mpt_indexed).
Proof.
intros origin Cap Cheap Lim Row;unfold Yi;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last limit origin Cap Cheap Lim Row).
Qed.
Local Opaque Yiu Y0z ridge_extra Yamr guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->Ylrc QG.entry_call origin cheap ->
(forall s,reached root start ridge s->Y8 s/\YdZv origin s/\ reached QG.entry_call origin ridge s)->Yb2 root start(Yi guestFn_mpt_set)update ->Yb2 root start(Yi guestFn_mpt_root)digest ->Yb2 root start(Yi guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros origin Cap Cheap Lim U R;pose proof(Yc9b _ _ _ _ U R)as Env.
apply(YVu root start(ridge_extra cheap(340+update))(Y0z update digest)Env);
[apply(ridge_loop _ _ _ _ origin Cap);[exact Cheap|exact Lim|];exact(YN6 root start _ _ Env Yiu _(YTu _) (Yc9e update digest))|exact(ridge_reflects update digest cheap)].
Qed.
End VariableRoom.
End QdvI.
Module QdvJ.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl Qdnh QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
 
Import Qav Qc8 Qch Qe4 Qdnk Qdsi Qdsj Qdnl Qdsk Qdsm Qdsn QaRx Qdso Qdsp Qdsq Qdsu Qdst Qab QWk Qkg Qaa Qdsv QdtD Qdt6 QdtA QdvI Qdnr QeO Qfg Qdnj QbW QdtI.
 
Definition Ylvj:=Eval vm_compute in row_fee nibble_price.
Print Ylvj.
Definition Ylvk limit:=ridge_work limit set_price root_price Ylvj.
Definition Ylvl {F}(start:state 64 F):=forall s,reached QG.entry_call start YGh s ->mapped s ->has_heap s ->Yb2 YGh s(Yi guestFn_build_mpt_indexed) (Ylvk((Qfg.room s+6)/8)).
Theorem Ylvm:covered_starts(fun _ _ s0 k=>Ylvl(set_clock k s0)).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS(Yav _ _ YcZ live_inputs)) (Yav _ _ Ylru(Yav _ _ sharp_set sharp_root)))).
intros input ctxt s0 k((D&Facts&Live)&Setter&U&R)s At Map H.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(Un&P).
refine(QdvI.ridge_trie_budget _ _ _ set_price root_price Ylvj(set_clock k s0) (fun t=>tail_blocks s t Map H)_ _ _ _).
- exact(Ylrd _ _ M B(Ylra _ _ _ _ _ D Setter)).
- intros st Site;pose proof(Yn _ _ _ _ _ _ At Site)as Full.
exact(conj(Ylht _ _ 0 M B Un P(N.le_0_l _)Full)(conj(Live st Full)Full)).
- intros st r t j Site;exact(U st r t j(Yn _ _ _ _ _ _ At Site)).
- intros st r t j Site;exact(R st r t j(Yn _ _ _ _ _ _ At Site)).
Qed.
End QdvJ.
Module QdvK.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QaB.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkG "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)YiU=[(YaV,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known YiU.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:Yb2 QG.entry_call start YaV n ->region_quote(from_beacon n)silent block_known YiU=Some k ->Yb2 QG.entry_call start YiU k.
Proof.
intros R Q;refine(Y31(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ YiU k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ye1 QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YTQ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Definition new_bloom_price:N:=YI Yy4+180000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YDP p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Yb2 root start Yy4 new_bloom_price ->YanS root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y31 cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanH)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ye1 root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc4 YDP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeY YDP QG.entry_call))in In;rewrite Yl01 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdvK.
Module QdvL.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QaB.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkG "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)YiU=[(YaV,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known YiU.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:Yb2 QG.entry_call start YaV n ->region_quote(from_beacon n)silent block_known YiU=Some k ->Yb2 QG.entry_call start YiU k.
Proof.
intros R Q;refine(Y31(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ YiU k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ye1 QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YTQ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Definition new_bloom_price:N:=YI Yy4+2150000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YDP p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Yb2 root start Yy4 new_bloom_price ->YanS root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y31 cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanH)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ye1 root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc4 YDP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeY YDP QG.entry_call))in In;rewrite Yl01 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdvL.
Module QdvM.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaSA QsR QFV QaZ Qay Qa0 Qds QaSB Qd8A.
Definition Ylvn {F}(s:state 64 F):=exists i,Ya s(strlit "i")i/\ forall n,Ya s(strlit "len")n ->w2n i<=w2n n.
Lemma Ylvo {F}(s:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "len")n ->eval s Ycct=Some(ValWord(if w2n n<? w2n(i+n2w 64)%w then n2w 0 else n2w 1)).
Proof.
intros I N;unfold Ycct;cbn[eval loc];rewrite(Ybe _ _ _ _ I),N.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n;destruct(_<? _);reflexivity.
Qed.
Lemma Ylvp {F}(s t:state 64 F):Ya s(strlit "i")(n2w 0) ->evaluate(Yccu,s)=(None,t) ->exists i,Ya t(strlit "i")i/\ forall n,Ya t(strlit "len")n ->w2n i<=w2n n<w2n i+64.
Proof.
intros Z Run.
assert(V:Ylvn s)by(exists(n2w 0);split;[exact Z|intros;apply N.le_0_l]).
assert(Step:forall(x y:state 64 F)w,Ylvn x ->eval x Ycct=Some(ValWord w) ->w<>n2w 0 ->evaluate(YVN,dec_clock x)=(None,y) ->Ylvn y).
{ intros x y w(i&I&Le)G NZ Row.
destruct(Ya3 _ _ _ _ Row)as(v&Call&Inc).
pose proof(YhL _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")i)by(unfold Ya;rewrite L;exact I).
destruct(YcY _ _ _ _ Inc)as(z&Add& ->).
rewrite(Ybe _ _ _ _ Iv)in Add;injection Add as<-.
exists(i+n2w 64)%w;split;[reflexivity|]. intros n N.
unfold Ya in N;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE,L in N.
change(Ya x(strlit "len")n)in N.
rewrite(Ylvo _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[injection G as<-;contradiction|lia].
}
destruct(Qd8A.while_exit Ylvn Ycct YVN eq_refl(fun x H=>H)Step s t V Run)as((i&I&Le)&G).
- exists i;split;[exact I|]. intros n N;split;[auto|].
rewrite(Ylvo _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[|discriminate G].
rewrite<-(n2w_w2n i),word_add_n2w,w2n_n2w in H.
eapply N.lt_le_trans;[exact H|apply N.mod_le;discriminate].
Qed.
End QdvM.
Module QdvN.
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
Import QPj QyP QdTI QdJl Qa6h Qa6q QdWW QdTM.
 
Import QdWX QdWo Qwl QwK QdJo QdX8 Ql4 QSV QaN Qa6A Qbp Qa6Z QDi Qdrt QGI QjJ Qlq QdX3.
Import Qsz QnX.
Definition Ylvq:state2:=List.fold_left(take[]) [Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)]] (sharp_table|+ (strlit "sha256_finish",417),[]).
Definition Ylvr:=match YaOY with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition Ylvs:renv:=[(strlit "rem",(0,63))].
Definition Ylvt:=QdX3.all_price trial_text Ylvq 100 Ylvr Ylvs.
Lemma Ylvu F:good F Ylvq.
Proof.
unfold Ylvq;apply(plan_good F[] (List.Forall_nil _));split;[|constructor].
apply YIV;[exact(YkVG F)|].
intros ps p sh D;exact(Qdrt.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition Ylvv:N:=31726.
Theorem Ylvw {F}(s:state 64 F):mapped s ->knows s Ylvs ->forall r t k,evaluate(Ylvr,s)=(r,t) ->r<>Some TimeOut ->source_work YI Ylvr s=Some k ->k<=Ylvv.
Proof.
intros M K r t k E Nt W.
assert(Q:match Ylvt with Some o=>rc o=?Ylvv|None=>false end=true)by(vm_compute;reflexivity).
unfold Ylvt,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F _ _(proj1(Ylvu F)) (proj2(Ylvu F)))
(QdX3.all_loops_ok F trial_text 100 _ _(trial_text_ok F) (proj1(Ylvu F)) (proj2(Ylvu F)))M K H r t k E Nt W)).
Qed.
End QdvN.
Module QdvO.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QP6 QdU Qa1w Qmu QcT Qv8 QoP QcS QyA Qsz QdvM QdvN Qgt QjJ QdJL Qdrt QaSB.
Local Opaque evaluate Yh source_work.
Definition Ylvx:exp 64:=Op asm.Sub[Var Local(strlit "len");Var Local(strlit "i")].
Lemma Ylvy {F}(s t:state 64 F)v:Ya s(strlit "i")(n2w 0) ->evaluate(Yccu,s)=(None,t) ->eval t Ylvx=Some v ->knows(set_var(strlit "rem")v t)Ylvs.
Proof.
intros Z Run E.
destruct(Ylvp _ _ Z Run)as(i&I&Q).
unfold Ylvx in E;cbn[eval extra.OPT_MMAP]in E;rewrite I in E.
destruct(FLOOKUP(locals t)(strlit "len"))as[[[n]| |]|]eqn:N;try discriminate E.
specialize(Q n N);injection E as<-.
intros x a u A U;cbn[Ylvs rassoc]in A.
destruct(Yey x(strlit "rem"))as[->|];[|discriminate A].
injection A as<-;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U.
change(Some(ValWord(n-i)%w)=Some u)in U;injection U as<-.
change(0<=w2n(n-i)%w<=63);rewrite YkWR by lia;lia.
Qed.
Definition Ylvz:=YaOa 52 sha_loop_work(4+Ylvv).
Theorem Ylw0 F:@Yci F YI Y4r Ylvz.
Proof.
intros s r t k M E G W.
revert r t k E G W.
change(QcT.YbM s(Seq YaOX(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq Yccu YaOY))) (YaOa 52 sha_loop_work(4+Ylvv))).
refine(YsL s _ _ 52 _(fun r t k=>Ye8 _ YaOO YaOX 52(f_equal fst checked_sha_sides)s r t k M)_).
intros u Run;pose proof(YQ _ _ _ _ Run M)as Mu.
intros r t k E ok W;refine(Yq4 _ _ _ _ _ _ _ _ _ _ E ok W).
intros v[= <-]vt vr vk;revert vr vt vk;set(entry:=set_var(strlit "i") (ValWord(n2w 0))u).
refine(YsL entry Yccu YaOY sha_loop_work(4+Ylvv) (fun r t k=>sha_loop_fine F entry r t k Mu)_).
intros z Loop;pose proof(YQ _ _ _ _ Loop Mu)as Mz.
change(QcT.YbM z(Dec(strlit "rem")One Ylvx Ylvr) (4+Ylvv)).
intros r' t' k' E' G' W';refine(Yq4 _ _ _ _ _ _ _ _ _ _ E' G' W').
intros x X tx rx j;exact(Ylvw(set_var(strlit "rem")x z)Mz(Ylvy entry z x eq_refl Loop X)rx tx j).
Qed.
End QdvO.
Module QdvP.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import Qdrs QDi QnG QdIw Qa0 QFV.
 
Import Qdrt QdvO.
Definition sha_price:N:=Eval vm_compute in Ylvz.
Definition requests_table:specs:=[(strlit "heap_mark",Ygf 2);(strlit "heap_release",Ygf 5);(strlit "alloc",Ygf 84);(strlit "sha256",Ygf sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkPs);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(YxX F _ _ _ _ _ sha_decl(Ylw0 F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y7G _ _ In)as Top;unfold Yje in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YkPR p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Yci F YI(Yi guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(YsU F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Yfm(slice_state z y o c m b))
| |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>apply(Yfm(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y7G _ _ In)as Top;unfold Yje in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.
Eval vm_compute in(Qdrt.requests_hash_price,requests_hash_price).
End QdvP.
Module QdvQ.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QaB.
Import Qaa QdvL.
Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some QdvP.requests_hash_price else QdLc.block_known f.
Lemma block_known_sound F:@Ydt F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QdLc.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as<-;rewrite QdJ2.requests_decl in D;injection D as _<- _;exact(QdvP.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))YanH then Some(0,[f])else option_map Y2r(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))YanH then Some(cost f)else block_known f.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Yb2 root start Yy4 new_bloom_price ->YanS root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y31 cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanH)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ye1 root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc4 YDP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeY YDP QG.entry_call))in In;rewrite Yl01 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdvQ.
Module QdvR.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QaB.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkG "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)YiU=[(YaV,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known YiU.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:Yb2 QG.entry_call start YaV n ->region_quote(from_beacon n)silent block_known YiU=Some k ->Yb2 QG.entry_call start YiU k.
Proof.
intros R Q;refine(Y31(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ YiU k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ye1 QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YTQ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->Yb2 root start Yy4 bloom_call_price ->YanS root start cost ->forall p n,region_quote bloom_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y31 bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanH)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ye1 root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YDP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc4 YDP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeY YDP QG.entry_call))in In;rewrite Yl01 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdvR.
Module QdvS.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru Qdnr QdtS Qaa QeO Qfg Qdnh Qdnq QdvJ.
Definition Ylw1:=strlit "build_mpt_indexed".
Definition Ylw2(c:mlstring->N)(n m:N) (x:mlstring):N:=if bool_decide(x=Ylw1)then n else if bool_decide(x=strlit "compute_state_root")then m else c x.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Bloom:Yb2 root start Yy4 bloom_call_price.
Hypothesis Calls:YanS root start c.
Hypothesis Tails:QdvJ.Ylvl start.
Hypothesis Z:forall s,reached root start YGh s->mapped s->has_heap s->Yb2 YGh s(Yi guestFn_compute_state_root)(QdoE.Ylk1 s).
Lemma Ylw3 s:reached root start YGh s ->forall p n,Yb2 root start p n ->Yb2 YGh s p n.
Proof. intros At p n B u r t k Site;exact(B u r t k(Yn _ _ _ _ _ _ At Site)). Qed.
Definition YaIf(s:state 64 HostMemory.HostMemory):=Ylw2 c(Ylvk((room s+6)/8)) (QdoE.Ylk1 s).
Lemma local_calls s:reached root start YGh s ->mapped s ->has_heap s ->YanS YGh s(YaIf s).
Proof.
intros Site Map Heap f ps p sh In Decl;unfold YaIf,Ylw2.
destruct(bool_decide(f=Ylw1))eqn:H.
- apply bool_decide_spec in H;subst f.
assert(D:FLOOKUP Yh Ylw1=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _.
exact(Tails s Site Map Heap).
- destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
+apply bool_decide_spec in J;subst f.
assert(D:FLOOKUP Yh(strlit "compute_state_root")=Some([(strlit "out",One)],(Yi guestFn_compute_state_root,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _;exact(Z s Site Map Heap).
+exact(Ylw3 s Site _ _(Calls f ps p sh In Decl)).
Qed.
End EndPrice.
End QdvS.
Module QdvT.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QBz Qdnj Qdnk Qdnl Qdno QeM QbR Qaa QJ Qad Qdf QU QdP QRN Qdnq.
Definition Ylw4 {F}(s:state 64 F)limit:=forall n,Ya s(strlit "n")n ->w2n n<=limit.
Theorem Ylw5 {F} root(start:state 64 F)limit b:(forall s,reached root start ridge s->Ylw4 s limit)->Yb2 root start Yiu b ->let g:=fst Yamo in let c:=YI(While g Yiu)in
Yb2 root start(While g Yiu) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+(limit-Ya0G st(strlit "i"))).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Ynt YI g Yiu(fun st k=>mapped st/\ reached root start(While g Yiu)st/\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yiu(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEu Yiu eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
change(eval st(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord v))in G.
destruct(lower_true _ _ _ _ G nz)as(i&n&I&Nn&Less).
pose proof(Limit st At n Nn)as Hi.
pose proof(YhO(strlit "i")Yiu 1 eq_refl(dec_clock st)i I)as Next.
rewrite B in Next.
unfold rank;rewrite(Ya0I _ _ _ I),(Ya0I _ _ _ Next).
unfold word_add;rewrite !w2n_n2w.
pose proof(w2n_lt n)as Fit.
change(dimword 64)with 18446744073709551616 in*.
rewrite(N.mod_small 1)by lia;rewrite N.mod_small by lia;lia. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;lia.
Qed.
End QdvT.
Module QdvU.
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
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QBz QjZ Qyr QaJC QF1 QEj Qdnp Qdnl Qdnk Qdnq QdvT.
Section VariableRoom.
Variable limit:N.
Lemma Ylw6 {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->Ylw4 s limit)->Yb2 root start Yiu b ->reached_loops root start(ridge_extra limit b)(Yi guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yi;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(Ylw5 root start limit b Lim Row).
Qed.
Theorem Ylw7 {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->Ylw4 s limit)->Yb2 root start(Yi guestFn_mpt_set)update ->Yb2 root start(Yi guestFn_mpt_root)digest ->Yb2 root start(Yi guestFn_build_mpt_indexed)(ridge_work limit update digest).
Proof.
intros Lim U R;pose proof(Yc9b _ _ _ _ U R)as Env.
apply(YVu root start(ridge_extra limit(340+update))(Y0z update digest)Env);
[apply Ylw6;[exact Lim|];exact(YN6 root start _ _ Env Yiu _(YTu _) (Yc9e update digest))|exact(ridge_reflects limit update digest)].
Qed.
End VariableRoom.
End QdvU.
Module QdvV.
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
Import QbU Qao QN QT QJ Qaf Qax Q4z QjO SiteTracker QaF.
Import QQX Qd0 QdvT QdvU Qdnl QU QQ Qdnq.
Open Scope N_scope.
Import Qdnr.
Definition Ylw8(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[_;Var Local k;_]=>bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(k=strlit "ntx")
|_=>false end.
Definition Ylw9(f:mlstring):=negb(existsb(fun g=>bool_decide(f=g))
[strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]).
Example counted_scope:forallb(YaG Ylw8 Ylw9)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Ylw9)(functions guestAst)=true/\excludes_site(fun _=>false)Ylw9 YGh=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YlwA {F}(s:state 64 F):=forall w,Ya s(strlit "ntx")w ->w2n w<=8279.
Lemma counted_path {F}(s t:state 64 F)q:code s=Yh ->YlwA s ->reached YGh s q t ->Ylw8 q=true ->YlwA t.
Proof.
intros C Bound Site Mark n Word.
destruct counted_scope as(M&A&B).
pose proof(YM3 _ _ _ _ _ _ M A B C Site Mark)as L.
pose proof(YiR(strlit "ntx")YGh s q t eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
End QdvV.
Module QdvW.
Import Qb8x Q4n QHn Q1x Qac QCs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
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
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 QdP5 QdP6.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Import Qag0 QQx QaO6 QafJ QI3 Qbi QaT Qjv Qvp QrW Qet QdFB Qch QaS.
Import QdP7 QdP8 QQX QanR QjO QbU QOt Qax Qc1 Qeu Qc4 Qdx QcG.
Import QdP9.
Definition YlwB:list(exp 64):=[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)]);panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)]);loc "rqh"].
Definition Y61:prog 64:=discard "compute_requests_hash" YlwB.
Definition YlwC(p:prog 64):=match p with panLang.Call(Some(None,None))f(panLang.Load _ _::_)=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Lemma YlwD:YeY YlwC QG.entry_call=[Y61].
Proof. vm_compute;reflexivity. Qed.
Example call_after_tail:forallb(cut_entry tail_mark YlwC anywhere)(functions guestAst)=true/\
Yfc tail_mark YlwC anywhere QG.entry_call=true/\Yfc tail_mark YlwC anywhere Y61=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_marks:forallb(YaG allocation_mark tail_member)(functions guestAst)=true/\
forallb(YaG YlwC tail_member)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example call_after_allocation:forallb(cut_entry allocation_mark YlwC within)(functions guestAst)=true/\
Yfc allocation_mark YlwC within Yfu=true/\Yfc allocation_mark YlwC within Y61=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlwE(start s:S):mapped start ->reached QG.entry_call start Y61 s ->exists b last e,reached QG.entry_call start YaV b/\reached YaV b Yfu last/\
lreach Yfu last YBd e/\lreach YBd e Y61 s.
Proof.
intros M At;pose proof(proj1 M)as C.
destruct call_after_tail as(T1&I1&O1).
destruct(Yfo _ _ _ T1 _ _ _ _ C I1 O1 At)as(q1&last&Mark1&R1&S1).
pose proof(Yc4 tail_mark _ _ _ _ C R1 Mark1)as Z1;rewrite tail_sites in Z1;destruct Z1 as[<-|[]].
destruct tail_after_beacon as(T2&I2&O2).
destruct(Yfo _ _ _ T2 _ _ _ _ C I2 O2 R1)as(q2&b&Mark2&R2&S2).
pose proof(Yc4 YIB _ _ _ _ C R2 Mark2)as Z2;rewrite Yl02 in Z2;destruct Z2 as[<-|[]].
pose proof(YP _ _ C _ _ R1)as Cl.
destruct call_after_allocation as(T3&I3&O3).
destruct(Yfo _ _ _ T3 _ _ _ _ Cl I3 O3 S1)as(q3&e&Mark3&R3&S3).
pose proof(Yc4 allocation_mark _ _ _ _ C(Yn _ _ _ _ _ _ R1 R3)Mark3)as Z3;rewrite Yl03 in Z3;destruct Z3 as[<-|[]].
destruct tail_scope as(Closed&Root&Inner);destruct tail_marks as(Alloc&Bloom).
exists b,last,e;split;[exact R2|split;[exact S2|split]].
- exact(YM3 allocation_mark tail_member _ _ _ _ Alloc Closed Root Cl R3 Mark3).
- exact(YM3 YlwC tail_member _ _ _ _ Bloom Closed Inner(YP _ _ Cl _ _ R3)S3 ltac:(vm_compute;reflexivity)).
Qed.
End QdvW.
Module QdvX.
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
 
Import QdWX QdWo Qwl QwK QdJo QdX8 Ql4 QSV QaN Qa6A Qbp Qa6Z QDi Qdrt QGI QjJ Qlq QdX3.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition eight:renv:=[(strlit "n",(0,8))].
Definition req_body:=Yi guestFn_compute_requests_hash.
Definition req_cost:=QdX3.all_price trial_text(request_map,[])100 req_body eight.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Ydt F(YaW request_map).
Proof.
apply YIV;[exact(YkVG F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qdrt.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem YlwF {F}(s:state 64 F):mapped s ->knows s eight ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->source_work YI req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _))
(QdX3.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
Print req_limit.
End QdvX.
Module QdvY.
Import Qb8x Q4n QHn Q1x Qac QCs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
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
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 QdP5 QdP6.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Import Qag0 QQx QaO6 QafJ QI3 Qbi QaT Qjv Qvp QrW Qet QdFB Qch QaS.
Import QdP7 QdP8 QQX QanR QjO QbU QOt Qax Qc1 Qeu Qc4 Qdx QcG.
Import QarI QOf.
Import Qaf Qcg QbE Qbz QkA QDn QgC Qxc Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QoN Qlp QcIG Qct.
Import QZp QXI Qr5 Qael Qaeu Qao QU Qac Qaep Qaex Qaey QBS Qaf0 Qaf2.
Import Qaet QafK QafO.
Import QahU Qrr QGO Qi0 QnJ QAP QaJU.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2.
Import Qw7 Qrk QAF QMR Qju Qagy QahP QahO Qagn QafJ Qmx Qaeh Qaei Qaf1.
Import Qv5 Qek Qel QHj Qe4 Qim Qke IRBackCapBuilderShift QaM QuC Qaa SiteTracker QahS QagC QagD QdP9.
Import Qcq8 Qcpx Qcpw Qcd QdKV QdPA QdPH QdPM QdPN QaE Qat.
Local Opaque evaluate Yh guestAst source_work.
Import QdvX QdvW QdPO QjJ.
Definition hash_price:=QdvX.req_limit.
Lemma YlwG:FLOOKUP Yh(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(QdvX.req_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition at_call(s:S)(p:prog 64)(u:S):=(p=Y61/\u=s) \/exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")YlwB p ls rt/\u=set_locals ls(dec_clock s).
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "compute_requests_hash")then Some hash_price else None.
Definition YlwH:N:=YI Y61+hash_price.
Lemma call_quote:QbM.normal_quote_using(fun _ _=>None)hash_only Y61=Some YlwH.
Proof. vm_compute;reflexivity. Qed.
Lemma YlwI(s:S):
(forall p ls rt,QJ.entry_call s(strlit "compute_requests_hash")YlwB p ls rt ->QcT.YbM(set_locals ls(dec_clock s))p hash_price) ->mapped s ->QcT.YbM s Y61 YlwH.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)YlwC _(fun _ _=>None)hash_only _ Y61 YlwH _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold Y61,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof YlwG as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold hash_only in Q;destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Eq;[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
apply bool_decide_spec in Eq;subst f;rewrite YlwG in D;discriminate D.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Theorem hash_entry(s:S)bo idx:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yj s bo 64=panSem.Word idx ->w2n idx<=8 ->QcT.YbM s Y61 YlwH.
Proof.
intros M Bo Cell Small;apply YlwI;[|exact M].
intros p ls rt(vs&Vals&Look&_).
assert(Ad:eval s(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])=Some(ValWord(bo+n2w 64)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bo;reflexivity. }
cbn[YlwB extra.OPT_MMAP]in Vals.
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)])))as[x|]eqn:A;[|discriminate Vals].
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])))as[y|]eqn:Ld;[|discriminate Vals].
destruct(eval s(loc "rqh"))as[o|]eqn:O;[|discriminate Vals].
rewrite(loaded_value s _ _ _ y Ad Cell Ld)in Vals;injection Vals as<-.
unfold lookup_code in Look;rewrite(proj1 M),YlwG in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch goal with|- QcT.YbM ?en _ _=>refine(QdvX.YlwF en M _)end.
intros name a u;cbn[eight rassoc];destruct(Qgt.Yey name(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord idx:panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n idx/\ w2n idx<=8);lia.
Qed.
End QdvY.
Module QdvZ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA QJ.
Lemma YlwJ {F} f args a(s:state 64 F) :mapped s ->
(forall body ls rt,entry_call s f args body ls rt ->YbM(set_locals ls(dec_clock s))body a) ->YbM s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+a).
Proof.
intros M call r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaL YI callee_body entry)as[j J];rewrite J in W;pose proof(call body ls ret Entry)as paid;pose proof(paid res u j R ok J)as body_bound;pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;injection W as<-;lia.
Qed.
End QdvZ.
Module Qdva.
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
Import QbU Qao QN QT QJ Qaf Qax Q4z QjO SiteTracker QaF.
Import QQX Qd0 QdvT QdvU Qdnl QU QQ Qdnq.
Open Scope N_scope.
Local Definition tree:=Yi guestFn_build_mpt_indexed.
Definition YlwK:=Eval vm_compute in grow_preparation 16(source_callees tree).
Definition YlwL:=Ydx YlwK.
Example tree_scope:forallb(YaG Ylhs YlwL)(functions guestAst)=true/\
forallb(YaG(fun _=>false)YlwL)(functions guestAst)=true/\excludes_site(fun _=>false)YlwL tree=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlwM {F}(en u:state 64 F)limit:code en=Yh ->Ylw4 en limit ->reached tree en ridge u ->Ylw4 u limit.
Proof.
intros C Bound Site n Word.
destruct tree_scope as(M&A&B).
pose proof(YM3 _ _ _ _ _ _ M A B C Site eq_refl)as L.
pose proof(YiR(strlit "n")tree en ridge u eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
Theorem YlwN {F}(en:state 64 F)limit update digest:mapped en ->Ylw4 en limit ->Yb2 tree en(Yi guestFn_mpt_set)update ->Yb2 tree en(Yi guestFn_mpt_root)digest ->Yb2 tree en tree(ridge_work limit update digest).
Proof.
intros M Bound;apply Ylw7;intros u;exact(YlwM en u limit(proj1 M)Bound).
Qed.
End Qdva.
Module Qdvb.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafy QQx QgL Qaf QN QT QJ QU Qeq Qay Qda QaRu Qae QaP QG QQ Qch Qc8 Qav Qam QaZ Qan Qaj Qai QPX Qao Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qafz.
Import Qaa QdvZ Qdva QdvT Qdnq Qat QcT.
Local Lemma YlwO {A B}(f:A->option B)x y z vs:OPT_MMAP f[x;y;z]=Some vs ->exists a b c,vs=[a;b;c] /\f y=Some b.
Proof.
cbn[OPT_MMAP];destruct(f x),(f y),(f z);try discriminate;intros[= <-];eauto 8.
Qed.
Definition YlwP(x z:exp 64):=panLang.Call(Some(None,None)) (strlit "build_mpt_indexed") [x;Var Local(strlit "ntx");z].
Theorem counted_call {F} root(start s:state 64 F)x z limit update digest:reached root start(YlwP x z)s ->mapped s ->
(forall w,Ya s(strlit "ntx")w ->w2n w<=limit) ->Yb2 root start(Yi guestFn_mpt_set)update ->Yb2 root start(Yi guestFn_mpt_root)digest ->YbM s(YlwP x z) (YI(YlwP x z)+ridge_work limit update digest).
Proof.
intros Site Map Small U R.
apply YlwJ;[exact Map|].
intros body ls rt Entry.
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))as At.
destruct Entry as(vs&A&Look&Clock).
destruct(YlwO _ _ _ _ _ A)as(a&b&c& -> &Ntx).
destruct(YdU9 s _ _ _ _ _ _ _ _(proj1 Map)QPX.builder_decl Look)as(-> & -> & ->).
lazymatch type of At with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Sz:Ylw4 en limit).
{ intros n Word;unfold en,Ya in Word;cbn[set_locals locals list.ZIP list.MAP List.map]in Word.
rewrite FLOOKUP_FUPDATE_LIST in Word;apply Small;unfold Ya;change(FLOOKUP(locals s)(strlit "ntx")=Some b)in Ntx;rewrite Ntx;exact Word. }
intros r t j;refine(YlwN en limit update digest Map Sz _ _ en r t j(reached_root _ _)Map).
- intros u o v k P;exact(U u o v k(Yn _ _ _ _ _ _ At P)).
- intros u o v k P;exact(R u o v k(Yn _ _ _ _ _ _ At P)).
Qed.
End Qdvb.
Module Qdvc.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QaB.
Import Qaa QdvK.
Import QdvQ QdvW QdvY Qdnr Qaf Qdvb QdvV Qdnh Qdnq.
Definition indexed_fee:=Eval vm_compute in ridge_work 8279 set_price root_price.
Lemma shape q:Ylw8 q=true ->exists x z,q=YlwP x z.
Proof.
unfold Ylw8;intro E.
repeat match type of E with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate E end.
apply andb_true_iff in E as[A B];apply bool_decide_spec in A,B;subst;eexists;eexists;reflexivity.
Qed.
Definition YlwQ(p:prog 64):option N:=if Ylw8 p then Some(YI p+indexed_fee)else if YDP p then Some QdvK.new_bloom_price else if YlwC p then Some YlwH else None.
Local Abbreviation root:=YGh.
Theorem priced_local(base:state 64 HostMemory.HostMemory) (start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YlwA start ->Yb2 root start(Yi guestFn_mpt_set)set_price ->Yb2 root start(Yi guestFn_mpt_root)root_price ->Yb2 root start Y61 YlwH ->Yb2 root start Yy4 new_bloom_price ->YanS root start cost ->forall p n,region_quote YlwQ silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros Origin M Count U R0 Hash Bloom Calls p0 n0 Quote.
refine(Y31 YlwQ silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanH)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ye1 root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold YlwQ in Q;destruct(Ylw8 q)eqn:Pick.
{ injection Q as<-;pose proof(counted_path start s q(YP _ _(proj1 M)_ _ Origin)Count At Pick)as Size.
destruct(shape q Pick)as(x&z& ->);exact(counted_call _ _ _ _ _ _ _ _ At Ms Size U R0 r t k E Ok W). }
destruct(YDP q)eqn:Mk.
2:{ destruct(YlwC q)eqn:Hq;[injection Q as<-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc4 YlwC _ _ _ _(proj1 M)Site Hq)as Is;change(List.In q(YeY YlwC QG.entry_call))in Is;rewrite YlwD in Is;destruct Is as[<-|[]].
exact(Hash s r t k At Ms E Ok W). }
injection Q as<-.
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc4 YDP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeY YDP QG.entry_call))in In;rewrite Yl01 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdvc.
Module Qdvd.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru Qdnr QdtS Qaa QeO Qfg Qdnh Qdnq QdvJ.
Import QdvS.
Section Symbolic.
Variable YlwR:N.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Hypothesis YlwS:forall cost,region_quote Qdvc.YlwQ silent(QdvQ.known_env cost)YGh=Some(open_value cost(YlwR,final_sites)).
Definition YlwT c:=open_value(Ylw2 c(Ylvk 0)QdoE.root_base) (YlwR,final_sites).
Definition allowance c:=YlwT c+(4+Ylvj).
Lemma YlwU c n m:open_value(Ylw2 c n m)(YlwR,final_sites)=YlwR+(c(strlit "build_block_access_list_rlp")+(c(strlit "validate_block_access_list_gas_limit")+(m+(n+0)))).
Proof. reflexivity. Qed.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Hash:Yb2 root start QdvW.Y61 QdvY.YlwH.
Hypothesis Bloom:Yb2 root start Yy4 QdvK.new_bloom_price.
Hypothesis Calls:YanS root start c.
Hypothesis U:Yb2 root start(Yi guestFn_mpt_set)set_price.
Hypothesis R:Yb2 root start(Yi guestFn_mpt_root)root_price.
Hypothesis Count:forall s,reached root start YGh s ->QdvV.YlwA s.
Hypothesis Tails:QdvJ.Ylvl start.
Hypothesis Z:forall s,reached root start YGh s->mapped s->has_heap s->Yb2 YGh s(Yi guestFn_compute_state_root)(QdoE.Ylk1 s).
Lemma YlwV C:4601000000000<=C ->QdvF.finish_paid C root start YGh(allowance c).
Proof.
intros Big s At Map H r t j E Nt W.
pose proof(Qdvc.priced_local start s(YaIf c s)At M(Count s At) (Ylw3 start s At _ _ U) (Ylw3 start s At _ _ R) (Ylw3 start s At _ _ Hash) (Ylw3 start s At _ _ Bloom)
(local_calls start c Calls Tails Z s At Map H)_ _(YlwS(YaIf c s))s r t j(reached_root _ _)Map E Nt W)as Cost.
refine(N.le_trans _ _ _ Cost _).
unfold allowance,YlwT,YaIf;rewrite !YlwU.
set(n:=(room s+6)/8).
assert(B:n*8<=room s+6)by(unfold n;rewrite N.mul_comm;apply N.mul_div_le;discriminate).
unfold Ylvk,QdvI.ridge_work,Ylvj,QdoE.Ylk1,QdoE.Ylk0;nia.
Qed.
End EndPrice.
End Symbolic.
End Qdvd.
Module Qdve.
Import Qb8x Q4n QHn Q1x Qac QCs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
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
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Strategy opaque[Yrq sys_allowed].
Ltac base_const:=lazymatch type of @YhT8 with context[base_addr _=n2w ?c]=>c end.
Local Definition sourceBase:N:=ltac:(let c:=base_const in exact c).
Local Abbreviation checked:=(Yi guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
 
Definition phase_start(start s0:S)bo arr pl rows n bs cell raw stable rcs:=w2n bs+80<=w2n(YE bs) /\w2n bs+80<=w2n bo/\
YBk start bo arr pl rows n bs cell raw stable rcs s0/\Y9m s0 bo arr.
Lemma phase_apart(start s0 s:S)bo arr pl rows n bs cell raw stable rcs:phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->Y0O start bo arr pl rows n bs cell raw stable rcs s0 s ->Y9m s bo arr.
Proof.
intros(_&_&L&A)St b len J.
exact(A b len(proj2(YkzX _ _ _ _ _ _ _ _ _ _ _ s0 s L St b len)J)).
Qed.
Section Kept.
Context(start:S)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
 
Definition band_state(s:S):=YoA start s bo arr pl rows n bs cell/\Y0O start bo arr pl rows n bs cell raw stable rcs s0 s.
Local Abbreviation R s:=(band_state s).
Lemma band_state_frame(s t:S):mapped s ->Yl t=Yl s ->R s ->R t.
Proof.
intros M E(A&St);destruct Geo as(KeyLo&BoLo&L&_).
destruct(Ykzc start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t M E A(proj1 St))as(B&St2).
exact(conj B(YkzY _ _ _ _ _ _ _ _ _ _ _ s0 s t L St St2)).
Qed.
Local Abbreviation level s:=(forall hp,Yo s hp ->aligned 3 hp).
Lemma alloc_band_state s t rv:mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->evaluate(Yi guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->R t.
Proof.
intros M Arg Al Run(Cat&St);destruct Geo as(KeyLo&BoLo&L&_).
pose proof Cat as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(h&key&log&hdr&tab&H&_&_&_&_&_&_&_& (_&_& (q&Q&Fit&Hi) &_) &_).
unfold Yo in H;rewrite H in Q;injection Q as<-.
destruct(YdU s t(n2w 8)rv(proj1 M)Arg Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
enough(X:YoA start t bo arr pl rows n bs cell/\Y0O start bo arr pl rows n bs cell raw stable rcs s t)by exact(conj(proj1 X)(YkzY _ _ _ _ _ _ _ _ _ _ _ s0 s t L St(proj2 X))).
refine(Ykzb start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t h(Yab h(n2w 8))M H _ _ _ D B _ _ Cat(proj1 St)).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- specialize(Grow Hi);lia.
- intros _;exact(Al h H).
- intros a _ _ _;exact(f_equal(fun m=>m a)Mem).
- intros name Member;rewrite G,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
Qed.
Lemma checked_ready_forward_band ready wrapper:mapped ready ->level ready ->follows_route YcwK YR0 ready YZw wrapper ->R ready ->R wrapper.
Proof.
intros M Al Route Cat;pose proof(proj1 M)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq YcxI YcxJ)ready YcxJ mid)in Step;inversion Step;subst.
match goal with H:evaluate(YcxI,_)=(None,_) |- _=>apply YcxK in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YR2)ready YR2 wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>change(evaluate(Yi guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;assert(Se:R en)by(exact(band_state_frame ready en M eq_refl Cat));pose proof(alloc_band_state en fin rv M eq_refl Al Run Se)as Last;eapply(band_state_frame fin _(YQ _ _ _ _ Run M));[reflexivity|exact Last]end.
Qed.
Definition ext_keeps_band s lower:=forall e fin rv,YR1 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->R fin/\level fin.
Theorem checked_prefix_band s sys lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->ext_keeps_band s lower ->reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->R sys.
Proof.
intros M B U P Ext At Visit Cut Cat.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhS5 s sys Ms Visit)as(wrapper&Way&Last).
pose proof(YhSI wrapper sys(YP _ _(proj1 Ms)_ _(YdJ _ _ _ _ _ Way))Last)as Exit.
pose proof(YaE _ _ _ _ Last)as Cw.
rewrite<-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::YcwK)
(Seq Qof.fresh_tx_call YcwJ)s YZw wrapper)in Way.
destruct Way as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YR0)mid YR0 z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(YdJ _ _ _ _ _ Rest)as W.
pose proof(YaE _ _ _ _ W);pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Ent;destruct E as(vs&Args&Look&Tick)end.
all:pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;assert(Direct:YR1 s en)by(unfold YR1;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done&Level);pose proof(YQ _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;lazymatch type of Rest with follows_route _ _ ?ready _ _=>assert(Rc:R ready)by(exact(band_state_frame fin ready Mf eq_refl Done));assert(Mr:mapped ready)by(exact Mf);pose proof(checked_ready_forward_band ready wrapper Mr Level Rest Rc)as Wc;exact(band_state_frame wrapper sys(path_mapped _ _ _ _ Mr(YdJ _ _ _ _ _ Rest))Exit Wc)end end.
Qed.
End Kept.
Theorem checked_return_band input ctxt d0 k entry t lower v bo arr pl rows n bs cell raw stable rcs s0 cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some d0 ->let start:=set_clock k d0 in
phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start checked entry ->evaluate(checked,entry)=(Some(panSem.Return v),t) ->lower<=clock t ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->ext_keeps_band start bo arr pl rows n bs cell raw stable rcs s0 entry lower ->
(forall en fin rv,reached checked entry unchecked en ->evaluate(unchecked,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Yvo en bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 en ->Yvo fin bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 fin) ->Yvo entry bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 entry ->Yvo t bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 t.
Proof.
intros D start Geo Root Run Cut U P Ext Return(idx&Small&Table)C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst d0 D)|exact(YR guestAst _ d0 D)]).
destruct(YhSD entry t v Run)as(w&last&Way&Body&Frame&Clock).
pose proof(YdJ _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root WayR))as Mw.
destruct(YhT5 w last v Mw Body)as(en&fin&rv&Local&Eval&EntryFrame&FinFrame&SameClock).
pose proof(Yn _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:band_state start bo arr pl rows n bs cell raw stable rcs s0 en).
{ exact(checked_prefix_band start bo arr pl rows n bs cell raw stable rcs s0 Geo entry en lower M(Yae _ _ _ D)U P Ext Root Reach ltac:(lia)C). }
pose proof(YhSF input ctxt d0 k entry w last v bo arr idx lower D Root Way Body ltac:(lia)U P Table)as Ordered.
rewrite<-forward_site_shape in Way.
pose proof(YhRy input ctxt d0 k entry w lower bo arr idx D Root Way ltac:(pose proof(evaluate_clock _ _ _ _ Body);lia)U P Ordered)as Tw.
assert(Te:Yvo en bo arr cap).
{ exists idx;split;[exact Small|].
exact(Ye8J w en bo arr idx(f_equal memory EntryFrame)(f_equal globals EntryFrame)
(f_equal memaddrs EntryFrame)(f_equal be EntryFrame)Tw). }
destruct(Return en fin rv Reach Eval ltac:(lia)Te Ce)as(Tf&Cf).
assert(Final:Yl t=Yl fin)by(now rewrite Frame).
split;[exact(counted_same bo arr fin t cap(f_equal memory Final)(f_equal globals Final)(f_equal memaddrs Final)(f_equal be Final)Tf)|].
exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo fin t(YQ _ _ _ _ Eval(path_mapped _ _ _ _ Mw Local))Final Cf).
Qed.
Definition only_memcpy(f:mlstring):=bool_decide(f=strlit "memcpy").
Lemma memcpy_heap:forallb(entry_ok(strlit "heap_ptr")only_memcpy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap:keeps_key(strlit "heap_ptr")only_memcpy QaZA.Ycyr=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma append_leaves_aligned(s t:S)ret:mapped s ->evaluate(Yi guestFn_requests_append,s)=(Some(panSem.Return ret),t) ->forall hp,Yo t hp ->aligned 3 hp.
Proof.
intros M Run hp Hp.
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[QaZA.Ycyp]QaZA.Ycyr,s)=(Some(panSem.Return ret),t))in Run.
destruct(Qaw.Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args.
destruct(eval s QaZA.Ycyp)as[size|]eqn:Sz;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
assert(Word:exists w,size=ValWord w).
{ revert Sz;unfold QaZA.Ycyp;clear;intro Sz;cbn[eval extra.OPT_MMAP]in Sz;repeat match type of Sz with context[match ?x with _=>_ end]=>destruct x;try discriminate Sz end;injection Sz as<-;eexists;reflexivity. }
destruct Word as(w& ->).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z w val(proj1 M)eq_refl Call)as(p&_&_&_&_&_&Gb)end.
set(b:=set_var(strlit "blob")val(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call M)).
pose proof(Yar(strlit "heap_ptr")only_memcpy memcpy_heap(QaZA.Ycyr,b)(proj1 Mb)payload_heap _ _ Payload)as Kh.
cbn[snd]in Kh;unfold Yo in Hp.
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Kh in Hp;change(globals b)with(globals z)in Hp;rewrite Gb,FLOOKUP_UPDATE in Hp.
injection Hp as<-;exact(Qjn.Ylx _ _).
Qed.
 
Lemma guarded_append_aligned(s t:S)bo arr cap g args:mapped s ->cap<8 ->Yvo s bo arr cap ->(forall hp,Yo s hp ->aligned 3 hp) ->evaluate(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip,s)=(None,t) ->forall hp,Yo t hp ->aligned 3 hp.
Proof.
intros Ms _ _ Al Run hp Hp.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(Al hp Hp)].
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yi guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
exact(append_leaves_aligned(set_locals ls(dec_clock s))z rv Ms Body hp Hp).
Qed.
Section Walk.
Context(start:state 64 HostMemory.HostMemory)(lower:N)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Hypothesis BlockLow:w2n(YE bs)<=w2n bo.
Hypothesis PlBo:w2n pl+64<=w2n bo.
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
Local Abbreviation K s:=(band_state start bo arr pl rows n bs cell raw stable rcs s0 s).
Local Abbreviation counted s cap:=(Yvo s bo arr cap).
Lemma k_frame(s t:state 64 HostMemory.HostMemory):mapped s ->Yl t=Yl s ->K s ->K t.
Proof. exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo s t). Qed.
Lemma count_frame(s t:state 64 HostMemory.HostMemory)cap:Yl t=Yl s ->counted s cap ->counted t cap.
Proof. intros E;exact(counted_same bo arr s t cap(f_equal memory E)(f_equal globals E)(f_equal memaddrs E)(f_equal be E)). Qed.
 
Lemma guarded_append_band(s t:state 64 HostMemory.HostMemory)cap g args:let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in
mapped s ->cap<8 ->counted s cap ->(forall hp,Yo s hp ->aligned 3 hp) ->K s ->evaluate(If g call panLang.Skip,s)=(None,t) ->K t.
Proof.
intros call Ms Cap Count Al(A&St)Run.
pose proof(guarded_append_aligned s t bo arr cap g args Ms Cap Count Al Run)as AlT.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(conj A St)].
unfold call in Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yi guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(EnCount:counted en cap)by exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count).
assert(Bound:forall idx,YFw en bo arr idx ->w2n idx<8)by(intros idx J;pose proof(YhT2 en bo arr cap idx EnCount J);lia).
pose proof(k_frame s en Ms eq_refl(conj A St))as(Aen&Sen).
pose proof(Ykze start en z bo arr pl rows n bs cell raw stable rcs rv Ms PlBo BlockLow KeyLo Bound Al AlT Body(phase_apart start s0 en bo arr pl rows n bs cell raw stable rcs Geo Sen)Aen(proj1 Sen))as St2.
pose proof(Yj4G start en z bo arr pl rows n bs cell rv Ms PlBo BlockLow KeyLo Bound Al Body Aen)as Az.
refine(k_frame z(set_locals(locals s)z)(YQ _ _ _ _ Body Ms)eq_refl(conj Az _)).
exact(YkzY _ _ _ _ _ _ _ _ _ _ _ s0 en z(proj1(proj2(proj2 Geo)))Sen St2).
Qed.
Definition tail_ok cap(p:prog 64):=forall(s t:state 64 HostMemory.HostMemory)v,reached QG.entry_call start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s cap ->K s ->counted t 8/\ K t.
Lemma tail_guard cap g args q:cap<8 ->tail_ok(cap+1)q ->tail_ok cap(Seq(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaD(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q s t v eq_refl Run)as(u&First&Rest).
assert(AtG:reached QG.entry_call start(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(AtQ:reached QG.entry_call start q u)by(eapply reached_child;[exact At|apply seq_right_run;exact First]).
refine(Tail u t v AtQ Rest Cut(YhSJ s u bo arr cap g args Ms Small C First)
(guarded_append_band s u cap g args Ms Small C _ V First)).
exact(Yj4c start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)AtG).
Qed.
Hypothesis Checked:forall cap(s t:state 64 HostMemory.HostMemory)rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->K s ->counted t cap/\K t.
Lemma tail_checked cap k args q:cap<=4 ->tail_ok cap q ->tail_ok cap(DecCall k One(strlit "process_checked_system_transaction")args q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&rv&mid&last&Args&Look&AtC&Body&AtQ&Rest&Fr&Cl).
assert(Fn:FLOOKUP Yh(strlit "process_checked_system_transaction")=Some([(strlit "target",One)],(checked_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest)as Q;change(clock last<=clock mid)in Q;lia).
destruct(Checked cap _ mid rv Small AtC Body Tm(count_frame s(set_locals ls(dec_clock s))cap eq_refl C)(k_frame s(set_locals ls(dec_clock s))Ms eq_refl V))as(Cm&Vm).
pose proof(YQ _ _ _ _ Body Ms)as Mm.
pose proof(Tail _ last v AtQ Rest ltac:(lia)(count_frame mid(set_var k rv(set_locals(locals s)mid))cap eq_refl Cm)(k_frame mid(set_var k rv(set_locals(locals s)mid))Mm eq_refl Vm))as Vl.
exact(conj(count_frame last t 8 Fr(proj1 Vl)) (k_frame last t(YQ _ _ _ _ Rest Mm)Fr(proj2 Vl))).
Qed.
Lemma tail_return cap e:cap<=8 ->tail_ok cap(panLang.Return e).
Proof.
intros Lim s t v At Run Cut C V;split;[|exact(k_frame s t(path_mapped _ _ _ _ M At)(YjL _ _ _ _ Run)V)].
apply(count_frame s t 8(YjL _ _ _ _ Run));destruct C as(i&Hi&St);exists i;split;[lia|exact St].
Qed.
Lemma tail_requests:tail_ok 0 YxD.
Proof.
let p:=eval vm_compute in YxD in change YxD with p.
repeat first[apply tail_guard;[lia|]|apply tail_checked;[lia|]|apply tail_return;lia].
Qed.
Lemma request_body_keeps_band(s t:state 64 HostMemory.HostMemory)v:reached QG.entry_call start Yh9 s ->evaluate(Yh9,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s 0 ->K s ->counted t 8/\ K t.
Proof.
intros At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Run)as(x1&z1&_&A1&E1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(x2&z2&_&A2&E2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(x3&z3&_&A3&E3& ->).
lazymatch type of A3 with reached _ _ _ ?st=>set(s1:=st)in*end.
assert(Ms1:mapped s1)by exact Ms.
assert(V1:K s1)by exact(k_frame s s1 Ms eq_refl V).
assert(C1:counted s1 0)by exact(count_frame s s1 0 eq_refl C).
destruct(YeS _ _ _ _ _ _ _ _ _ _ A3 E3)as(vs&pc&ls&rt&value&fin&last&Args&Look&_&Body&AtQ&Rest&Fr&Cl).
change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(LsN:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 8))).
{ unfold lookup_code in Look;rewrite(proj1 Ms1),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _;reflexivity|discriminate Look]. }
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?e)=_=>destruct(YdU e fin(n2w 8)value(proj1 Ms1)LsN Body)as(hp&H&Grow&Hi& -> &Mem&G)end.
pose proof V1 as((((_& (idx&Journal) &_) &_) &_) &St1).
pose proof Journal as(old&key&lg&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yo s1 hp)in H;unfold Yo in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ AtQ Rest)as(y1&w1& [= <-] &B1&F1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B1 F1)as(y2&w2& [= <-] &B2&F2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B2 F2)as(y3&w3& [= <-] &B3&F3& ->).
lazymatch type of B3 with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M B3).
assert(Inv:Yd4X s1 en hp).
{ exists hp,(n2w 0),(n2w 0),(Yab hp(n2w 8)).
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
change(evaluate(Seq QaYf.request_loop YxD,en)=(Some(panSem.Return v),w3))in F3.
assert(Split:exists u,evaluate(QaYf.request_loop,en)=(None,u) /\evaluate(YxD,u)=(Some(panSem.Return v),w3)).
{ rewrite evaluate_eqn in F3;cbn[evaluate_body]in F3;rewrite fix_clock_evaluate in F3.
destruct(evaluate(QaYf.request_loop,en))as[[x|]u]eqn:Loop in F3.
- pose proof(YfT QaYf.request_loop ltac:(vm_compute;reflexivity)_ _ _ Loop)as Flow;injection F3 as -> <-;exact(False_rect _ Flow).
- exists u;exact(conj Loop F3). }
destruct Split as(u&Loop&Tail).
destruct(YhSs HostMemory.HostMemory s1 en u hp Men Inv Loop)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Loop)as(Dom&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Body)as(DomA&_&ByteA&_).
assert(AtU:reached QG.entry_call start YxD u)by(eapply reached_child;[exact B3|apply seq_right_run;exact Loop]).
assert(DomU:memaddrs u=memaddrs s1)by exact(eq_trans Dom DomA).
assert(ByteU:be u=be s1)by exact(eq_trans Byte ByteA).
assert(Cu:counted u 0).
{ destruct C1 as(j&Small&State);exists j;split;[exact Small|].
apply(Yd4Y s1 u bo arr j hp next H State Frame);[destruct Bounds;lia|exact DomU|exact ByteU]. }
destruct Frame as(Globals&Keep).
assert(Top:Yo u next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 hp)by(lazymatch type of A3 with reached _ _ ?site _=>exact(Yj4c start s1 site M Base ltac:(vm_compute;reflexivity)A3 hp H)end).
assert(Vu:K u).
{ pose proof Geo as(_&BoLo&L&_).
enough(X:YoA start u bo arr pl rows n bs cell/\Y0O start bo arr pl rows n bs cell raw stable rcs s1 u)by exact(conj(proj1 X)(YkzY _ _ _ _ _ _ _ _ _ _ _ s0 s1 u L St1(proj2 X))).
refine(Ykzb start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s1 u hp next Ms1 H Top _ _ DomU ByteU _ _(proj1 V1)(proj1 St1)).
- destruct Bounds;lia.
- intros _;exact Alv.
- intros a _ Below _;exact(Keep a Below).
- intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence. }
assert(Cw:lower<=clock w3)by(change(lower<=clock z3)in Cut;rewrite Cl in Cut;exact Cut).
pose proof(tail_requests u w3 v AtU Tail Cw Cu Vu)as Vw.
pose proof(YQ _ _ _ _ Tail(path_mapped _ _ _ _ M AtU))as Mw.
split;[refine(count_frame w3 _ 8 _(proj1 Vw))|refine(k_frame w3 _ Mw _(proj2 Vw))];exact Fr.
Qed.
End Walk.
Theorem request_vectors_kept input ctxt s0 k high b s t v bo arr pl rows n bs cell raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->YkzP start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaV b ->reached YaV b Yh9 s ->evaluate(Yh9,s)=(Some(panSem.Return v),t) ->high+1<=clock t ->Yj s bo 64=panSem.Word(n2w 0) ->YoA start s bo arr pl rows n bs cell ->YBk start bo arr pl rows n bs cell raw stable rcs s ->Y9m s bo arr ->Yvo t bo arr 8/\ YoA start t bo arr pl rows n bs cell/\Y0O start bo arr pl rows n bs cell raw stable rcs s t.
Proof.
intros D start U0 P0 Seeds VecAt Rb0 Path Run Cut Zero State Loop Apart.
pose proof(Yy1 input ctxt s0 k high D U0 P0 Seeds)as Systems.
pose proof(Ykzi input ctxt s0 k high D U0 P0 Seeds)as Vectors.
destruct VecAt as(Places&first&Rfirst&CatFirst&Praw&Pstable&Prcs).
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(YfH start b b1(proj1 M)Rb0 Rb)as<-.
pose proof(YfH start b first(proj1 M)Rb0 Rfirst)as<-.
assert(U:YD QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YC QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(YaE _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yqa input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Dim:w2n(YE bs)+64<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&K3&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(Yo7 input ctxt s0 k out Yh9 s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
split;[lia|exact PlB]. }
destruct Dim as(G1&G3).
assert(Geo:phase_start start s bo arr pl rows n bs cell raw stable rcs)by exact(conj KeyLo(conj BoLo(conj Loop Apart))).
assert(Ks:band_state start bo arr pl rows n bs cell raw stable rcs s s)by exact(conj State(YkzO _ _ _ _ _ _ _ _ _ _ _ _ Loop)).
destruct(fun Checked=>request_body_keeps_band start(high+1)bo arr pl rows n bs cell raw stable rcs s M Base KeyLo ltac:(lia)ltac:(lia)Geo Checked
s t v At Run Cut(YhTG s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks)as(Ct&St&Wt);[|exact(conj Ct(conj St Wt))].
intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(checked_return_band input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell raw stable rcs s cap D Geo AtC RunC CutC U P _ _ Ce Ke).
- intros x y w Direct Visit RunX CutX(Sx&Lx).
destruct(Y6D start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(YhT6 start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(YaE _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj4U start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
destruct(Ykzg input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target raw stable rcs
D Out Site U P SpPl Order Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX BoLo Sx(proj1 Lx))as(Sy&Ly&Vy).
split;[|exact Ly].
exact(conj Sy(YkzY _ _ _ _ _ _ _ _ _ _ _ s e y Loop Lx Vy)).
- intros q g w Vq Eq Tq Cq(Sq&Lq).
pose proof(Yn _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj4D input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo
Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
split;[|split;[exact Sg|]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YQx g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(Yefq q bo arr idx Out))).
+refine(YkzY _ _ _ _ _ _ _ _ _ _ _ s q g Loop Lq _).
refine(Vectors bo arr pl rows n bs cell raw stable rcs b q g w Places Rb CatFirst Praw Pstable Prcs _ Eq Tq Sq(proj1 Lq)).
destruct(Y6o q g w(YP _ _(proj1 M)_ _ Rq)Eq)as(target&Target).
destruct(YdbC input ctxt s0 k q high target D Rq Target
ltac:(pose proof(evaluate_clock _ _ _ _ Eq);lia)U0 P0)as(b2&B2&Path2&_).
pose proof(YfH start b b2(proj1 M)Rb B2)as<-;exact Path2.
Qed.
End Qdve.
Module Qdvf.
Import Qb8x Q4n QHn Q1x Qac QCs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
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
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 Qdve.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
 
Lemma tail_shape:Yfu=Seq YNq(Seq panLang.Skip(Seq Yi1(Seq panLang.Skip(Seq YAD YyI)))).
Proof. vm_compute;reflexivity. Qed.
Definition plain_leaf(a:prog 64):bool:=match a with Assign _ _ _|panLang.Skip|panLang.Call(Some(None,None))_ _=>true|_=>false end.
 
Lemma past_leaf(a b:prog 64)(s e:S):plain_leaf a=true ->lreach(Seq a b)s YBd e ->exists w,evaluate(a,s)=(None,w) /\lreach b w YBd e.
Proof.
intros Leaf R;destruct(Qeq.lreach_seq _ _ _ _ _ R)as[(E&_)|[L|X]];[vm_compute in E;discriminate E| |exact X].
exfalso;destruct(lreach_first _ _ _ _ L)as[(E&_)|(q&t&Edge&_)].
- revert Leaf;first[rewrite E|rewrite<-E];vm_compute;discriminate.
- destruct a;try discriminate Leaf;inversion Edge;subst;cbn[plain_leaf]in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x end;discriminate Leaf.
Qed.
Import Qc2b Qc2c.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->YkzQ start(high+1) ->YkzP start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaV b ->reached YaV b Yfu last ->Ya last(strlit "pl")pl ->FLOOKUP(globals last)YaH=Some(ValWord nib) ->FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->Yk98 start last bo arr pl rows n bs cell ->YBk start bo arr pl rows n bs cell raw stable rcs last ->Y9m last bo arr ->lreach Yfu last YBd e ->high+1<=clock e ->exists z,reached YaV b YyI z/\lreach YyI z YBd e/\
Yvo z bo arr 8/\YoA start z bo arr pl rows n bs cell/\Y0O start bo arr pl rows n bs cell raw stable rcs last z.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut.
pose proof VecAt as(Places&_).
pose proof Places as(b1&_&_&_&_&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(U:YD QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YC QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YNq _ _ _ ltac:(vm_compute;reflexivity)Way)as(s1&E1&W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W1)as(s2&E2&W2).
destruct(past_leaf Yi1 _ _ _ ltac:(vm_compute;reflexivity)W2)as(s3&E3&W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W3)as(s4&E4&W4).
destruct(past_leaf YAD _ _ _ ltac:(vm_compute;reflexivity)W4)as(z&E5&W5).
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as<-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as<-.
assert(T1:reached YaV b(Seq panLang.Skip(Seq Yi1(Seq panLang.Skip(Seq YAD YyI))))s1)by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaV b(Seq Yi1(Seq panLang.Skip(Seq YAD YyI)))s1)by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaV b(Seq panLang.Skip(Seq YAD YyI))s3)by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaV b(Seq YAD YyI)s3)by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T5:reached YaV b YyI z)by(eapply reached_child;[exact T4|apply seq_right_run;exact E5]).
assert(Cz:high+1<=clock z)by(pose proof(YaE _ _ _ _(Yac _ _ _ _ W5));lia).
pose proof(evaluate_clock _ _ _ _ E5)as C5.
assert(M1:mapped s1)by exact(YQ _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YQ _ _ _ _ E3 M1).
 
pose proof(Yk9D start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(YNq,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YNq with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as<-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1&G1).
assert(Keys1:forall key,List.In key(YaH::strlit "heap_ptr"::strlit "ws"::Yag true::YhC) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaH::strlit "heap_ptr"::strlit "ws"::Yag true::YhC))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(Yjnv _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:Y0O start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(Yk9A start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(proj2(Ykzb start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yo in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
 
assert(At3:reached QG.entry_call start Yi1 s1)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia. }
destruct(Yj4o start s1 bo arr pl rows n bs cell ArrLo(Yjnv _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_&Cat48&Cat56).
destruct(Yjp9 input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low
Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3&Z3&_).
assert(Count3:Yk98 start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
pose proof(YkzY _ _ _ _ _ _ _ _ _ _ _ last s1 s3 Loop Step1 Step3)as Upto3.
pose proof(Yjnv _ _ _ _ _ _ _ _ _ Q3)as State3.
 
assert(Pos:clock s3<>0)by exact(YkH _ _ _ _ E5).
pose proof E5 as Run5.
destruct(YbE _ _ _ _ _ Run5 Logic.I)as(vs&pc&ls&rt&v&y&Vals&Look&Body&_&Ez).
assert(Fn:exists ps rt0,FLOOKUP Yh(strlit "process_general_purpose_requests")=Some(ps,(Yh9,rt0)))by(vm_compute;do 2 eexists;reflexivity).
destruct Fn as(ps&rt0&Fn);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M3)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s3))in*.
assert(Path:reached YaV b Yh9 en).
{ eapply reached_child;[eapply reached_child;[exact T4|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look Pos)). }
destruct(Ykzc start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s3 en M3 eq_refl State3(proj1 Step3))as(StateE&StepE).
pose proof(YkzY _ _ _ _ _ _ _ _ _ _ _ last s3 en Loop Upto3 StepE)as UptoE.
assert(ApartE:Y9m en bo arr).
{ exact(phase_apart start last en bo arr pl rows n bs cell raw stable rcs(conj KeyLo(conj BoLo(conj Loop Apart)))UptoE). }
assert(Cy:high+1<=clock y)by(rewrite Ez in Cz;exact Cz).
destruct(request_vectors_kept input ctxt s0 k high b en y v bo arr pl rows n bs cell raw stable rcs D U0 P0 Seeds VecAt Rb Path Body Cy(proj2 Count3)StateE(proj1 StepE)ApartE)as(CountY&StateY&StepY).
pose proof(YkzY _ _ _ _ _ _ _ _ _ _ _ last en y Loop UptoE StepY)as UptoY.
assert(My:mapped y)by exact(YQ _ _ _ _ Body M3).
destruct(Ykzc start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo y z My ltac:(rewrite Ez;reflexivity)StateY(proj1 StepY))as(StateZ&StepZ).
exists z;split;[exact T5|split;[exact W5|split;[rewrite Ez;exact(Qc2c.counted_same bo arr y _ 8 eq_refl eq_refl eq_refl eq_refl CountY)|split;[exact StateZ|]]]].
exact(YkzY _ _ _ _ _ _ _ _ _ _ _ last y z Loop UptoY StepZ).
Qed.
End Qdvf.
Module Qdvg.
Import Qb8x Q4n QHn Q1x Qac QCs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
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
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 QdP5 Qdvf.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Import Qag0 QQx QaO6 QafJ QI3 Qbi QaT Qjv Qvp QrW Qet QdFB Qch QaS.
Import QdP7 QdP8 QQX QanR QjO QbU QOt Qax Qc1 Qeu Qc4 Qdx QcG.
 
Definition bloom_binding(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "bloom")|_=>false end.
Example bloom_binding_writers:forallb(YaG bloom_binding QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tail_floor:YC0 Yfu=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlwW input ctxt s0 k high b last e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->YkzQ start(high+1) ->YgJ start ->
(forall b,reached QG.entry_call start YaV b ->YlF YaV b(YiX start)Yduf) ->
(forall entry,reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry ->YdRq start entry) ->Ykzo start ->Ykzn start(high+1) ->reached QG.entry_call start YaV b ->reached YaV b Yfu last ->lreach Yfu last YBd e ->high+1<=clock e ->exists bo idx he,reached QG.entry_call start YBd e/\Yo e he/\w2n he<=w2n Yz/\
FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ w2n bo+88<=w2n he/\ w2n idx<=8/\ Yj e bo 64=panSem.Word idx/\
w2n YG<=w2n bo/\ Y2p start(bo+n2w 64)%w.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(YaE _ _ _ _(Yac _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)as(z&Rz&Wz&Small&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
assert(Hz:exists hz,Yo z hz).
{ destruct(YkzW _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? &h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(Ykzz input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae& (he&He&Hze&Le) &Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yz).
{ refine(Yph bloom_binding Yfu last e YBd(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Yac _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1&H1&Lo&_);unfold Yo in He;rewrite He in H1;injection H1 as<-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_& (_& (idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj& (B&_) &_) &_) &_) &_) &_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
destruct Small as(idx&Bound&hp&buf&bs1&tab&PhRay&_&_&FitBo& (_&_& (ptr&Hptr&Lptr&_) &Fields) &_).
unfold Yo in Hz;rewrite Hz in Hptr;injection Hptr as<-.
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&_&Cell).
exists bo,idx,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yal _ _(proj1 block_output_name_checked)Yfu last YBd e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yac _ _ _ _ Way)));exact BoL. }
split;[lia|split;[exact Bound|]].
split.
{ unfold Yj in*;rewrite Rec;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt arr);lia);lia. }
destruct(proj1 VecAt)as(b1&_&_&_&_&Sw&Low&_&_&BoLo).
assert(KeyNow:FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs)).
{ destruct Lz as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_&Cat&_) &_) &_);exact(proj1(proj1 Cat)). }
split;[lia|].
refine(Ykzy input ctxt s0 k z bs _ D(Yn _ _ _ _ _ _ Rb Rz)KeyNow _).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qdvg.
Module Qdvh.
Import Qb8x Q4n QHn Q1x Qac QCs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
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
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 QdP5 QdP6.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Import Qag0 QQx QaO6 QafJ QI3 Qbi QaT Qjv Qvp QrW Qet QdFB Qch QaS.
Import QdP7 QdP8 QQX QanR QjO QbU QOt Qax Qc1 Qeu Qc4 Qdx QcG.
Import Parameters.
Import QdP9 QdvW QagD Qag0 QdP8 QeO.
Lemma YlwX key size q(s e:S)hp:w2n(n2w size:word 64)=size ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->lreach(YdTp key size q)s Y61 e ->exists u,lreach(YdTp key size q)s q u/\lreach q u Y61 e/\mapped u/\Ya u(strlit key)hp/\
memory u=memory s/\Yo u(Yab hp(n2w size)) /\
w2n hp+size<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yz.
Proof.
intros Off M Hp Cap Path;pose proof(proj1 M)as C.
destruct(Qj0.YgU _ _ _ _ _ _ _ _ Path)as[(Bad&_)|(body&ls&rt&val&z&Entry&Run&Shape&Srt&Rest)];[discriminate Bad|].
assert(A:extra.OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
destruct(Yo3 s _ _ _ _ _ _ _ _ _ C Yew Entry A)as(-> & ->).
pose proof(YQ _ _ _ _ Run M)as Mz.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdU en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yo s ptr)in P;unfold Yo in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|exact Shape|exact Srt]]|].
split;[exact Rest|split;[exact Mz|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|split;[specialize(Space Cap);rewrite Off in Space;exact Space|exact Limit]]]]]].
unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YlwY:=match Qafq.withdrawal_root_allocation with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition wa:exp 64:=Var Global(strlit "wd_rlp_slices").
Definition wb:exp 64:=panLang.Load One(Op asm.Add[loc "pl";Const(n2w 56)]).
Definition trie:=YdTq[wa;wb;loc "wroot"].
Lemma YlwZ:Qafq.withdrawal_root_allocation=YdTp "wroot" 32(Seq trie(YdTp "rqh" 32(Seq Y61 YlwY))).
Proof. vm_compute;reflexivity. Qed.
Definition seek:=Qj0.hasc(strlit "compute_requests_hash").
Lemma Ylwa a b(s e:S):seek a=false ->lreach(Seq a b)s Y61 e ->exists w,evaluate(a,s)=(None,w) /\ lreach b w Y61 e.
Proof.
intros Off Path;destruct(Qeq.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|X]];[discriminate Eq| |exact X].
exfalso;unfold seek in Off;rewrite(Qj0.YeQM(strlit "compute_requests_hash")_ _ _ _ L ltac:(vm_compute;reflexivity))in Off;discriminate.
Qed.
Lemma Ylwb(s e:S):lreach(Seq Y61 YlwY)s Y61 e ->e=s.
Proof.
intro Path;destruct(Qeq.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|(w&_&R)]];[discriminate Eq| |].
- destruct(lreach_first _ _ _ _ L)as[(_&A)|(q&t&Edge&_)];[congruence|inversion Edge].
- pose proof(Qj0.YeQM(strlit "compute_requests_hash")_ _ _ _ R ltac:(vm_compute;reflexivity))as Bad;vm_compute in Bad;discriminate.
Qed.
Lemma Ylwc:floor_ok Yy4=true.
Proof. vm_compute;reflexivity. Qed.
Import QagD Qag0 QdP8 QeO QdP9 QdvW.
Theorem Ylwd input ctxt s0 k(s e:S)hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->
(forall entry,reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry ->YdRq start entry) ->reached QG.entry_call start YBd s ->lreach YBd s Y61 e ->Yo s hp ->w2n hp<=w2n Yz ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->Y2p start a ->memory e a=memory s a.
Proof.
intros D start Pairs Inputs At Path H Cap Low High Key.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in At,Path.
destruct(YlwX "bloom" 256 _ s e hp eq_refl Ms H Cap Path)as(u&U&Wu&Mu&Out&Mem&Hu&Du&Lu).
destruct(Ylwa Yy4 _ _ _ eq_refl Wu)as(z&Bloom&Wz).
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ U))as Au.
assert(B:reached QG.entry_call start Yy4 u)by(eapply reached_child;[exact Au|apply seq_left_run]).
set(F:=Ykzx(fun x=>x=a)(memory s)).
assert(Phys:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds F(memory z)).
{ refine(YdUl start u z(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))hp(Yab hp(n2w 256))F M Base B Out Hu Lu ltac:(lia)_ _ Bloom).
- intros x Cx;change(x=a)in Cx;subst x;lia.
- rewrite Mem;intros x _;reflexivity. }
assert(Az:reached QG.entry_call start Qafq.withdrawal_root_allocation z)by(eapply reached_child;[exact Au|apply seq_right_run;exact Bloom]).
pose proof(YQ _ _ _ _ Bloom Mu)as Mz.
assert(HU:has_heap u)by(exists 0,(Yab hp(n2w 256));split;[exact Hu|lia]).
destruct(YgT Yy4 u z None Ylwc Mu HU Bloom eq_refl)as(R&l&hz&Hz&_&Lz).
rewrite(YAd u _ Hu Lu),(YAd z _ Hz Lz)in R.
rewrite YlwZ in Az,Wz.
destruct(YlwX "wroot" 32 _ z e hz eq_refl Mz Hz Lz Wz)as(w&Pw&Ww&Mw&Ow&Memw&Hw&Dw&Lw).
destruct(Ylwa trie _ _ _ eq_refl Ww)as(t&Build&Wt).
pose proof(Yn _ _ _ _ _ _ Az(Yac _ _ _ _ Pw))as Aw.
assert(Ac:reached QG.entry_call start trie w)by(eapply reached_child;[exact Aw|apply seq_left_run]).
destruct(YdUB input ctxt s0 k w t wa wb(strlit "wroot")hz(Yab hz(n2w 32))F D Pairs Ac)as(Ht&Pt).
- intros ls Enter;apply Inputs;eapply reached_child;[exact Ac|apply called_run with(rt:=One);exact Enter].
- exact Ow.
- exact Hw.
- pose proof(w2n_lt(Yab hz(n2w 32)));lia.
- intros x Cx;change(x=a)in Cx;subst x;split;[exact Low|split;[lia|split;[exact Key|left;lia]]].
- rewrite Memw;exact HeldZ.
- exact Build.
- destruct(YlwX "rqh" 32 _ t e(Yab hz(n2w 32))eq_refl(YQ _ _ _ _ Build Mw)Pt Lw Wt)as(y&_&Wy&_&_&Memy&_).
rewrite(Ylwb _ _ Wy),Memy;exact(Ht a eq_refl).
Qed.
End Qdvh.
Module Qdvi.
Import Qb8x Q4n QHn Q1x Qac QCs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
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
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 QdP5 QdP6.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Import Qag0 QQx QaO6 QafJ QI3 Qbi QaT Qjv Qvp QrW Qet QdFB Qch QaS.
Import QdP7 QdP8 QQX QanR QjO QbU QOt Qax Qc1 Qeu Qc4 Qdx QcG.
Import QarI QOf.
Import Qaf Qcg QbE Qbz QkA QDn QgC Qxc Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QoN Qlp QcIG Qct.
Import QZp QXI Qr5 Qael Qaeu Qao QU Qac Qaep Qaex Qaey QBS Qaf0 Qaf2.
Import Qaet QafK QafO.
Import QahU Qrr QGO Qi0 QnJ QAP QaJU.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2.
Import Qw7 Qrk QAF QMR Qju Qagy QahP QahO Qagn QafJ Qmx Qaeh Qaei Qaf1.
Import Qv5 Qek Qel QHj Qe4 Qim Qke IRBackCapBuilderShift QaM QuC Qaa SiteTracker QahS QagC QagD QdP9.
Import Qcq8 Qcpx Qcpw Qcd QdKV QdPA QdPH QdPM QdPN QaE Qat.
Local Opaque evaluate Yh guestAst source_work.
Import QdPO QdvW QdvY Qdvg Qdvh QdPQ.
Theorem Ylwe d:2<=d ->covered_exit_facts_late d ->Yjx Y61 YlwH.
Proof.
intros Two Exits;refine(YkhS d _ _ _).
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YkOE(Yav _ _ Yfy Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:Yda1 start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0p input ctxt s0 k D Roots Next)as Records.
destruct(Yhtd input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSZ start).
{ apply(YdY9 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdZy input ctxt s0 k D Sites Entries)as Inputs.
destruct(YgD start M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(YlwE start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkhT d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaE _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(YlwW input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl0L input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl0O start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo&idx&he&Ae&He&Le&Bo&Bound&Small&Cell&Low&Key).
assert(Bs:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo)).
{ pose proof(path_mapped _ _ _ _ M Ae)as Me.
rewrite(proj2(Yal _ _(proj1 block_output_name_checked)YBd e Y61 s(proj1 Me)ltac:(vm_compute;reflexivity)(Yac _ _ _ _ Rest)));exact Bo. }
refine(hash_entry s bo idx Ms Bs _ Small r t j E Ok W).
unfold Yj in*;refine(eq_trans(Ylwd input ctxt s0 k e s he(bo+n2w 64)%w D Sites Inputs Ae Rest He Le _ _ Key)Cell);rewrite Yq by(pose proof(w2n_lt he);lia);lia.
Qed.
End Qdvi.
Module Qdvj.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 Qw9 QqL QJr QI6 Qmu QbM QaZ QeY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QzD.
Definition sharp_base:N:=YXy+6200.
Definition sharp_rate:N:=YXy+100.
Definition sharp_steps(n:N):N:=sharp_base+sharp_rate*N.min(n/136)YkTp.
Definition sharp_price(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n);_]=>sharp_steps(w2n n)|_=>sharp_steps 0 end.
Definition sharp_most:N:=sharp_base+sharp_rate*YkTp.
Lemma sharp_below n:sharp_steps n<=sharp_most.
Proof. unfold sharp_steps,sharp_most;pose proof(N.le_min_r(n/136)YkTp);nia. Qed.
Local Opaque YXy.
Definition sharp_env(i:word 64)st(p n:word 64) (o:panSem.v 64):env:=[(strlit "i",ValWord i);(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)].
Definition tail_env(r c:word 64)st(p n:word 64) (o:panSem.v 64):env:=[(strlit "rem",ValWord r);(strlit "i",ValWord c);(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)].
Ltac reduce_sharp:=lazy[panSem.ValWord ev evs word_of words_of op_word fresh YgP str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name sharp_env
List.app rev List.rev YkP4 YdzM sharp_table specs priced returns Ygf].
Lemma sharp_finish d r c st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn(kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=a+YXy+800 ->kx k) ->(forall v w' k,k<=a+YXy+800 ->kr v w' k) ->vc sharp_table(goes sharp_table d)YkQ1(tail_env r c st p n o)w a kx kb kn kr.
Proof.
intros Hx Hr;destruct o as[[o]|?|? ?];unfold tail_env,sharp_table,YkQ1,YkQ0,guestFn_keccak256;reduce.
all:gwalk;try solve[settle];pay Hx Hr.
Qed.
Definition sharp_step:N:=YXy+40.
Definition sharp_state(st:panSem.v 64) (p n:word 64) (o:panSem.v 64)a0(l:env) (_:world) (a:N):Prop:=exists m,m*136<=w2n n/\absorbed p m/\
l=[(strlit "i",ValWord(n2w(m*136)));(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)] /\a<=a0+sharp_step*m.
Lemma sharp_count(n:N)p m:m*136<=n ->absorbed p m ->m<=N.min(n/136)YkTp.
Proof. intros H A;apply N.min_glb;[exact(YkQ6 _ _ H)|exact(YkTq _ _ A)]. Qed.
Lemma sharp_loop d st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn kr:a<=1770 ->
(forall k,k<=sharp_steps(w2n n) ->kx k) ->
(forall m w k,m*136<=w2n n ->absorbed p m ->w2n n<m*136+136 ->k<=1780+sharp_step*m ->kn(sharp_env(n2w(m*136))st p n o)w k) ->goes sharp_table(Datatypes.S d) (While absorb_guard YkQ7) (sharp_env(n2w 0)st p n o)w a kx kb kn kr.
Proof.
intros Start Hx Hn.
apply(Yfm(sharp_state st p n o 1770)).
{ exists 0;split;[apply N.le_0_l|split;[left;reflexivity|split;[reflexivity|lia]]]. }
intros l u b(m&Le&Ab& -> &Pay);unfold absorb_guard,YkQ7,YkPz,guestFn_keccak256,sharp_table;reduce.
pose proof(YkTq _ _ Ab)as Few;unfold YkTp in Few.
assert(Room:w2n(n2w(m*136)+n2w 136:word 64)%w=m*136+136)by(rewrite word_add_n2w;apply small_word;unfold wrap;lia).
pose proof(sharp_count _ _ _ Le Ab)as Count.
assert(Paid:b+YXy+4000<=sharp_steps(w2n n))by(unfold sharp_steps,sharp_base,sharp_rate,sharp_step in*;nia).
split;[apply Hx;unfold after;lia|split;intro G].
- apply Yvx in G;cbn[word_cmp]in G;rewrite Yq6,Room in G.
assert(More:(m+1)*136<=w2n n)by(destruct(N.ltb_spec(w2n n) (m*136+136));[discriminate G|lia]).
gwalk;try(apply Hx;unfold after in*;lia).
match goal with H:YkTk _ _|- _=>rename H into Rd end;unfold YkTk in Rd;cbn[ValWord]in Rd.
exists(m+1);split;[exact More|split;[exact(YkTr _ _ Ab Rd)|split;[rewrite word_add_n2w;replace(m*136+136)with((m+1)*136)by lia;reflexivity|unfold after,sharp_step in*;lia]]].
- apply YAJ in G;cbn[word_cmp]in G;rewrite Yq6,Room in G.
assert(Last:w2n n<m*136+136)by(destruct(N.ltb_spec(w2n n) (m*136+136));[assumption|discriminate G]).
refine(Hn m u _ Le Ab Last _);unfold after;lia.
Qed.
Lemma sharp_remainder d m st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn(kr:panSem.v 64 ->world ->N ->Prop):m*136<=w2n n ->absorbed p m ->w2n n<m*136+136 ->a<=1780+sharp_step*m ->
(forall k,k<=sharp_steps(w2n n) ->kx k) ->(forall v w' k,k<=sharp_steps(w2n n) ->(w2n n<136 ->inside p(w2n n)) ->kr v w' k) ->vc sharp_table(goes sharp_table d)YkQ0(sharp_env(n2w(m*136))st p n o)w a kx kb kn kr.
Proof.
intros Le Ab Last Pay Hx Hr;pose proof(remaining n m Le Last)as Rem;pose proof(sharp_count _ _ _ Le Ab)as Count.
set(r:=(n-n2w(m*136))%w)in*.
assert(Paid:a+YXy+4400<=sharp_steps(w2n n))by(unfold sharp_steps,sharp_base,sharp_rate,sharp_step in*;nia).
assert(Copy:forall x y,copy_price[x;y;ValWord r]<=2250).
{ intros x y;unfold copy_price,YkPi,scan_steps;cbn[List.rev List.app ValWord];pose proof(N.div_mod(w2n r)8 ltac:(discriminate));pose proof(N.mod_lt(w2n r)8 ltac:(discriminate));lia. }
rewrite(proj2 YkQ2).
cbn[vc]. cbv zeta. costs;split;[apply Hx;unfold after;lia|].
hold sharp_table d YkQ1;reduce_sharp.
fold r.
gwalk.
all:try solve[settle].
all:try(apply Hx;YWH;unfold after in*;lia).
all:try match goal with H:_<=copy_price _|- _=>pose proof(N.le_trans _ _ _ H(Copy _ _))as Cp;clear H end.
all:try(apply Hx;YWH;unfold after in*;lia).
- unfold fits,YkPi;cbn[List.rev List.app ValWord];unfold wrap;lia.
- match goal with H:YkPj _ _|- _=>rename H into In end;unfold YkPj in In;cbn[ValWord]in In.
apply YkQ8;refine(sharp_finish d r(n2w(m*136))st p n o _ _ kx kb kn kr _ _);[intros kz Hk;apply Hx|intros vz wz kz Hk;apply Hr;[|intro Short]].
1,2:YWH;unfold after in*;lia.
assert(m=0)as ->by lia;rewrite Rem in In;change(n2w(0*136):word 64)with(n2w 0:word 64)in In;rewrite(proj1 WORD_ADD_0),N.sub_0_r in In;exact In.
Qed.
Lemma keccak_goes(p n:word 64)o w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=sharp_steps(w2n n) ->kx k) ->(forall v w' k,k<=sharp_steps(w2n n) ->(w2n n<136 ->inside p(w2n n)) ->kr v w' k) ->goes sharp_table 30(Yi guestFn_keccak256) [(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;assert(Base:sharp_base<=sharp_steps(w2n n))by(unfold sharp_steps;lia).
rewrite(proj1 YkQ2);apply YkPP;[reflexivity|].
cbn[vc];cbv zeta;costs;split;[apply Hx;unfold after,sharp_base in*;lia|].
hold sharp_table 29%nat YkQ0;reduce_sharp;gwalk;try solve[settle];try(apply Hx;YWH;unfold after,sharp_base in*;lia).
refine(sharp_loop 28 _ p n o _ _ kx _ _ kr _ Hx _);[YWH;unfold after in*;lia|].
intros m u kz Le Ab Last Pay;apply YkQ8;exact(sharp_remainder _ m _ p n o u kz kx _ _ kr Le Ab Last Pay Hx(fun v w' k' H In=>Hr v w' k' H In)).
Qed.
Theorem keccak_spec F:@spec_ok F(strlit "keccak256") (priced sharp_price YkPv).
Proof.
apply(body_ok F sharp_table 30 _ _ _ _ _(YkTs F)Ya67 eq_refl).
intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(keccak_goes p n(ValWord o)w kx kr Hx Hr).
Qed.
End Qdvj.
Module Qdvk.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
 
Import Qdvj.
Definition sharp_bloom_table:specs:=[(strlit "heap_mark",Ygf 2);(strlit "heap_release",Ygf 5);(strlit "alloc",Ygf 84);(strlit "keccak256",priced sharp_price YkPv)].
Lemma sharp_bloom_table_ok F:@specs_ok F sharp_bloom_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkPs);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply keccak_spec|apply specs_nil].
Qed.
Definition sharp_entry_price:N:=sharp_base+1000.
Definition bit_state h m b p n a0(l:env) (_:world) (a:N):Prop:=exists j,j<=3/\
l=[(strlit "idx",ValWord(n2w(2*j)));(strlit "h",ValWord h);(strlit "mark",ValWord m);(strlit "bloom",ValWord b);(strlit "entry",ValWord p);(strlit "n",ValWord n)] /\a<=a0+200*j.
Lemma sharp_short n:n<136 ->sharp_steps n=sharp_base.
Proof. intro H;unfold sharp_steps;rewrite(N.div_small n 136 H),N.min_0_l;lia. Qed.
Local Opaque sharp_steps.
Theorem sharp_entry_spec F:@spec_ok F(strlit "add_to_bloom") (guarded YkQq(fun _=>sharp_entry_price)entry_in).
Proof.
apply(body_ok F sharp_bloom_table 30 _ _ _ _ _(sharp_bloom_table_ok F)YkPr eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[b]|?|? ?] [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold YkQq in Few;unfold guestFn_add_to_bloom,sharp_bloom_table;open_step.
walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
all:pose proof(sharp_short _ Few)as St.
all:repeat match goal with H:_<=sharp_price _|-_=>cbn[sharp_price]in H;rewrite St in H end.
all:try(apply Hx;unfold after,sharp_entry_price in*;lia).
match goal with H:YkPv _ _|-_=>cbn[YkPv]in H;specialize(H Few);rename H into In end.
match goal with|- goes _ _ _[(_,_);(_,ValWord ?h);(_,ValWord ?m);_;_;_]_ _ _ _ _ _=>apply(Yfm(bit_state h m b p n(sharp_base+250))) | |- goes _ _ _[(_,_);(_,panSem.Val(Word ?h));(_,panSem.Val(Word ?m));_;_;_]_ _ _ _ _ _=>apply(Yfm(bit_state h m b p n(sharp_base+250)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u a(j&Le& -> &Pay);reduce;split;[apply Hx;unfold after,sharp_entry_price in*;lia|split;intro G].
- assert(Lt:j<3).
{ destruct(N.eq_dec j 3)as[->|D];[exfalso;apply Yvx in G;vm_compute in G;discriminate G|lia]. }
walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
exists(j+1);split;[lia|split;[rewrite word_add_n2w;replace(2*j+2)with(2*(j+1))by lia;reflexivity|unfold after in*;lia]].
- walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
apply Hr;[unfold after,sharp_entry_price in*;lia|exact In].
Qed.
Definition sharp_log_table:specs:=[(strlit "memzero",guarded fits YkPn(fun _ _=>True));(strlit "add_to_bloom",guarded YkQq(fun _=>sharp_entry_price)entry_in)].
Lemma sharp_log_table_ok F:@specs_ok F sharp_log_table.
Proof. apply specs_cons;[apply YkPo|apply specs_cons;[apply sharp_entry_spec|apply specs_nil]]. Qed.
End Qdvk.
Module Qdvl.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
Import QdJ6 QX6 Qlk QagB QdKR Qdvk.
Eval vm_compute in sharp_entry_price.
Lemma topic_round_budget F:@Yci F YI Y8W 22000.
Proof.
refine(YsU F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Y8W in change Y8W with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
End Qdvl.
Module Qdvm.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
Import QdJ6 QX6 Qlk QagB QdKR QdKV Qgt QlK QJr QdPC QdPD Qa0 Qcq8 Qds QaO Qay QdP QaN QDv.
Definition ptr {F}(s:state 64 F)row:=Qby.Yaa(memory s)row 8.
Lemma topic_read_progress {F}(s t:state 64 F)out row j:mapped s ->Ya s(strlit "log")row ->Ya s(strlit "out")out ->Ya s(strlit "j")(n2w j) ->inside(ptr s row)(32*j) ->evaluate(Y8W,s)=(None,t) ->inside(ptr s row)(32*(j+1)).
Proof.
intros M L O J Bound Run.
destruct(Ya3 _ _ _ _ Run)as(mid&Call&_).
apply Yl0C;[exact Bound|].
apply(Yl09 s mid out Yl0A M Call O).
destruct(eval s Yl0A)as[v|]eqn:E;[rewrite(Yl0B s row j v L J E);reflexivity|].
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&_).
change(OPT_MMAP(eval s)[Var Local(strlit "out");Yl0A;Const(n2w 32)]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "out"))=Some(ValWord out))in O;rewrite O,E in Args;discriminate Args.
Qed.
Import QdPB Qdvl.
Lemma block_topic_walk {F}(s:state 64 F)hp out st pad front row:YRT s hp out st pad front ->Ya s(strlit "log")row ->Ya s(strlit "j")(n2w 0) ->Ysl front out(row+n2w 8)%w ->QcT.YbM s Ykhw 21400000000000.
Proof.
intros Setup L J Safe r t k Run Good W.
set(I:=fun(x:state 64 F)d=>YRT x hp out st pad front/\Ya x(strlit "log")row/\
exists j,Ya x(strlit "j")(n2w j) /\inside(ptr x row)(32*j) /\j+d=972030000).
assert(Base:I s 972030000)by(exact(conj Setup(conj L(ex_intro _ 0(conj J(conj(or_introl eq_refl)eq_refl)))))).
eapply N.le_trans;[refine(Ynt YI(Cmp asm.Less(Var Local(strlit "j"))(Var Local(strlit "nt")))Y8W I 22000 _ _ _ _ _ Base Run Good k W)|vm_compute;discriminate].
intros x d flag res y(Sx&Lx&j&Jx&Range&Rem)G Nz Tick B Ok.
assert(Max:j<972030000)by(destruct Range as[Zero|(Lo&Z)];[lia|unfold YPB in Lo;unfold YcR in Z;lia]).
split;[intros h;exact(topic_round_budget F(dec_clock x)res y h(proj1 Sx)B Ok)|].
destruct res as[v|];[pose proof(YfT Y8W eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(Yl07(dec_clock x)y hp out st pad front Sx B)as(Sy&Keep).
pose proof(topic_read_progress(dec_clock x)y out row j(proj1 Sx)Lx(proj1(proj2 Sx))Jx Range B)as Next.
exists(d-1);split;[lia|split;[exact Sy|split]].
- unfold Ya;rewrite(Ybi(strlit "log")Y8W eq_refl _ _ _ B Logic.I);exact Lx.
- exists(j+1);split.
+pose proof(YhO(strlit "j")Y8W 1 eq_refl(dec_clock x)(n2w j)Jx)as Inc.
rewrite B,word_add_n2w in Inc;exact Inc.
+split;[unfold ptr,Qby.Yaa;rewrite Keep by exact Safe;exact Next|lia].
Qed.
End Qdvm.
